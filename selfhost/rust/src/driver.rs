// The verification of a program by the compiler in Quod, built to Rust: what selfquod.py does for
// `check`, line by line (Session, counterexample, Run, verify, summary), with z3 behind one function
// of text (Z3::eval). Natively z3 is a process; in a page, z3.wasm through an import.
use std::cell::RefCell;
use super::quod::quod_rt::{Seq, Map, Set};
use std::rc::Rc;
use super::{concrete, modules, parser, smt, style, typecheck, typed};
use super::option::{Option__map__string__string as OptMap, Option__smt__Diag as OptDiag};
use super::quod::quod_rt::Int;
fn int(v: i64) -> Int { Int::from(v) }

#[cfg(not(target_arch = "wasm32"))]
thread_local! { static CLOCK: RefCell<Option<std::time::Instant>> = RefCell::new(None); }
/// QUOD_PROFILE: the time since the last mark, with a label (native only).
pub fn mark(label: &str) {
    #[cfg(not(target_arch = "wasm32"))]
    if std::env::var("QUOD_PROFILE").is_ok() {
        CLOCK.with(|c| {
            let now = std::time::Instant::now();
            if let Some(t) = *c.borrow() { eprintln!("{:>8.3}s  {}", (now - t).as_secs_f64(), label); }
            *c.borrow_mut() = Some(now);
        });
    }
}

pub fn chars(s: &str) -> Seq<char> { s.chars().collect() }
fn seq_of<T: Clone>(xs: &[T]) -> Seq<T> { xs.iter().cloned().collect() }
pub fn text(v: &[char]) -> String { v.iter().collect() }

/// z3 as text: the commands sent to session `id`, and what z3 printed for them.
pub trait Z3 {
    fn eval(&mut self, id: usize, commands: &str) -> String;
    /// A new context for the session `id` (z3.wasm: one a resource limit stopped stays canceled).
    fn fresh(&mut self, _id: usize) {}
}

pub type Shared = Rc<RefCell<dyn Z3>>;

// ---------- Session ----------

/// z3 as Smt.fs drives it: the frames of the context, to retry a check on a fresh solver.
pub struct Session {
    z3: Shared,
    id: usize,
    pending: String,
    output: String,
    timeout: i64,
    frames: Seq<Seq<String>>,
    dirty: bool,
    again: bool,
    pub timed_out: bool,
}

impl Session {
    pub fn new(z3: Shared, id: usize, timeout: i64) -> Session {
        Session { z3, id, pending: String::new(), output: String::new(), timeout, frames: vec![Seq::new()].into(), dirty: false, again: false, timed_out: false }
    }
    fn raw(&mut self, c: &str) { self.pending.push_str(c); self.pending.push('\n'); }
    fn limits(ms: i64) -> Seq<String> {
        vec![format!("(set-option :rlimit {})", ms * 4000), format!("(set-option :timeout {})", std::cmp::min(2147483647, ms * 16))].into()
    }
    pub fn init(&mut self) {
        let mut cs: Seq<String> = ["(set-option :print-success false)", "(set-option :produce-models true)", "(set-option :smt.mbqi false)"]
            .iter().map(|s| s.to_string()).collect();
        cs.extend(Session::limits(self.timeout));
        cs.push("(set-logic ALL)".to_string());
        for c in cs { self.send(&c); }
    }
    fn restore(&mut self) {
        if self.dirty {
            self.raw("(reset)");
            let frames = self.frames.clone();
            for (k, frame) in frames.iter().enumerate() {
                if k > 0 { self.raw("(push 1)"); }
                for c in frame { self.raw(c); }
            }
            self.dirty = false;
        }
    }
    pub fn send(&mut self, c: &str) {
        self.restore();
        self.frames.last_mut().unwrap().push(c.to_string());
        self.raw(c);
    }
    pub fn push(&mut self) { self.restore(); self.frames.push(Seq::new()); self.raw("(push 1)"); }
    pub fn pop(&mut self) {
        self.restore();
        if self.frames.len() > 1 { self.frames.pop(); self.raw("(pop 1)"); }
    }
    /// One S-expression or atom from z3's output (lines, until the parentheses close).
    fn answer(&mut self) -> String {
        if !self.pending.is_empty() {
            let cmds = std::mem::take(&mut self.pending);
            let out = self.z3.borrow_mut().eval(self.id, &cmds);
            self.output.push_str(&out);
        }
        let mut text = String::new();
        let mut depth: i64 = 0;
        loop {
            let line = match self.output.find('\n') {
                Some(k) => { let l = self.output[..k + 1].to_string(); self.output.drain(..k + 1); l }
                None => {
                    if self.output.is_empty() { panic!("z3 stopped") }
                    std::mem::take(&mut self.output)
                }
            };
            text.push_str(&line);
            depth += line.matches('(').count() as i64 - line.matches(')').count() as i64;
            if depth <= 0 && !text.trim().is_empty() { return text.trim().to_string(); }
        }
    }
    fn result(&mut self) -> String {
        let a = self.answer();
        let r = if a == "sat" || a == "unsat" { a }
        else if a == "unknown" {
            self.raw("(get-info :reason-unknown)");
            let why = self.answer();
            "unknown ".to_string() + if why.contains("timeout") || why.contains("canceled") || why.contains("resource limit") { "timeout" } else { &why }
        } else if cfg!(target_arch = "wasm32") && a.starts_with("(error") && a.contains("canceled") && !self.again {
            // z3.wasm has no timer: once a resource limit stops it, its context cancels the next
            // commands, even after a (reset). Start again in a new context and ask once more.
            self.output.clear();
            self.z3.borrow_mut().fresh(self.id);
            self.dirty = true;
            self.again = true;
            let r = self.check();
            self.again = false;
            return r;
        } else { panic!("unexpected answer from z3: {}", a) };
        self.timed_out = r == "unknown timeout";
        r
    }
    pub fn check(&mut self) -> String { self.restore(); self.raw("(check-sat)"); self.result() }
    /// The limit of the next checks, in milliseconds (what is left of the budget, then the usual one again)
    pub fn set_limit(&mut self, ms: i64) {
        self.timeout = ms;
        for c in Session::limits(ms) { self.raw(&c); }
    }
    pub fn check_both(&mut self) -> String {
        let first = self.check();
        if !first.starts_with("unknown") || first == "unknown timeout" { return first; }
        self.raw("(reset)");
        let frames = self.frames.clone();
        for frame in &frames { for c in frame { self.raw(c); } }
        for c in Session::limits(self.timeout) { self.raw(&c); }
        self.raw("(check-sat)");
        self.dirty = true;
        self.result()
    }
    pub fn get_value(&mut self, terms: &[Seq<char>]) -> String {
        let ts: Seq<String> = terms.iter().map(|t| text(t)).collect();
        self.raw(&format!("(get-value ({}))", ts.join(" ")));
        self.answer()
    }
}

fn counterexample(z3: &mut Session, data: &Map<Seq<char>, typed::Data>, q: &smt::Query) -> Seq<smt::Pair> {
    if z3.timed_out { return Seq::new(); }
    let mut known: Map<Seq<char>, Seq<char>> = Map::new();
    for _ in 0..100 {
        let r = smt::counterexample(data, &q.params, &known);
        if r.done { return r.pairs; }
        let answer = chars(&z3.get_value(&r.asks));
        match smt::learned(&known, &r.asks, &answer) { OptMap::Some { f0 } => known = f0, OptMap::None => return Seq::new() }
    }
    Seq::new()
}

// ---------- Run ----------

/// The commands of smt.quod sent as they come, the checks answered.
pub struct Run {
    pub z3: Session,
    arith: Option<Session>,
    shared: Shared,
    data: Map<Seq<char>, typed::Data>,
    fns: Map<Seq<char>, typed::TFn>,
    timeout: i64,
    li: usize,
    qi: usize,
    pub proved: i64,
    pub diags: Seq<smt::Diag>,
    f: Option<typed::TFn>,
    pub determined: i64,
    pub with_contract: i64,
    /// the time budget of the whole check, in milliseconds (0: none), and the obligations past it
    budget: i64,
    clock: std::time::Instant,
    skipped_here: i64,
    pub not_attempted: i64,
    /// stopped from outside (quod mcp): as if the budget were used up
    pub cancel: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,
}

impl Run {
    pub fn new(shared: Shared, data: Map<Seq<char>, typed::Data>, fns: Map<Seq<char>, typed::TFn>, timeout: i64) -> Run {
        let mut z3 = Session::new(shared.clone(), 0, timeout);
        z3.init();
        Run { z3, arith: None, shared, data, fns, timeout, li: 0, qi: 0, proved: 0, diags: Seq::new(), f: None, determined: 0, with_contract: 0,
            budget: 0, clock: std::time::Instant::now(), skipped_here: 0, not_attempted: 0, cancel: None }
    }

    /// Vcgen.Isolated: the obligation on a second z3, without the axioms.
    fn isolated(&mut self, q: &smt::Query, only_complete: bool) -> Option<(String, Seq<smt::Pair>, Seq<smt::Pair>)> {
        let iso = &q.iso;
        if iso.lines.is_empty() || (only_complete && !iso.complete) { return None; }
        if self.arith.is_none() {
            let mut a = Session::new(self.shared.clone(), 1, self.timeout);
            a.init();
            self.arith = Some(a);
        }
        let a = self.arith.as_mut().unwrap();
        a.push();
        for l in &iso.lines { a.send(&text(l)); }
        let ans = a.check();
        let mut out = None;
        if ans == "unsat" { out = Some(("unsat".to_string(), Seq::new(), Seq::new())); }
        else if ans.starts_with("unknown") && iso.complete { out = Some((ans, Seq::new(), Seq::new())); }
        else if ans == "sat" && iso.complete {
            let vals = if !iso.params.is_empty() { a.get_value(&smt::sym_terms(&iso.params, &int(0))) } else { "()".to_string() };
            let cex = smt::iso_cex(&iso.params, &chars(&vals));
            let state = if !iso.state.is_empty() { smt::local_values(&iso.state, &chars(&a.get_value(&smt::local_terms(&iso.state, &int(0))))) } else { Seq::new() };
            out = Some(("sat".to_string(), cex, state));
        }
        a.pop();
        out
    }

    /// Milliseconds left in the budget (None: no budget)
    fn remaining(&self) -> Option<i64> {
        if self.budget <= 0 { None } else { Some(self.budget - self.clock.elapsed().as_millis() as i64) }
    }
    pub fn over_budget(&self) -> bool {
        matches!(self.remaining(), Some(r) if r <= 0)
            || self.cancel.as_ref().map_or(false, |c| c.load(std::sync::atomic::Ordering::Relaxed))
    }

    /// Vcgen.ReportSkipped: one diagnostic for the obligations of f past the budget
    pub fn report_skipped(&mut self, f: &typed::TFn) {
        if self.skipped_here > 0 {
            self.diags.push(smt::Diag { start: f.start.clone(), stop: f.stop.clone(), fn_name: f.name.clone(), label: chars("time budget"),
                status: chars("not-attempted"), cex: Seq::new(), reason: chars("budget"), evidence: Seq::new(),
                message: chars(&format!("{} proof obligation(s) not attempted: the time budget of the check ({} s) was used up before them. \
Check this function in a file of its own, or raise the budget (the budget argument of quod_check through MCP, --budget on the command line)",
                    self.skipped_here, self.budget / 1000)) });
            self.skipped_here = 0;
        }
    }

    /// Vcgen.Completeness past the budget: not checked, a warning
    pub fn completeness_skipped(&mut self, f: &typed::TFn) {
        self.diags.push(smt::Diag { start: f.start.clone(), stop: f.stop.clone(), fn_name: f.name.clone(),
            label: chars(COMPLETENESS[0]), status: chars("not-attempted"), cex: Seq::new(), reason: chars("budget"), evidence: Seq::new(),
            message: chars("completeness not checked: the time budget of the check was used up (raise it with the budget argument of quod_check through MCP, --budget on the command line)") });
    }

    pub fn drain(&mut self, v: &smt::V) {
        while self.li < v.lines.len() {
            let line = text(&v.lines[self.li]);
            self.li += 1;
            if line == "(push 1)" { self.z3.push(); }
            else if line == "(pop 1)" { self.z3.pop(); }
            else if line == "(check-sat)" && text(&v.queries[self.qi].kind) == "loose" {
                self.qi += 1;
                let a = self.z3.check();
                let d = smt::loose_verdict(&self.data, self.f.as_ref().unwrap(), a == "unsat");
                if let OptDiag::Some { f0 } = d { self.diags.push(f0); }
            }
            else if line == "; run" {
                let q = v.queries[self.qi].clone();
                self.qi += 1;
                self.verdict(&q, "", &[], "", &[]);
            }
            else if line == "(check-sat)" {
                let q = v.queries[self.qi].clone();
                self.qi += 1;
                let kind = text(&q.kind);
                // past the budget, a goal is not sent to the solver
                if kind == "goal" && self.over_budget() { self.skipped_here += 1; self.not_attempted += 1; continue; }
                let iso = if kind == "goal" { self.isolated(&q, true) } else { None };
                let mut cut = false;
                let mut state: Option<Seq<smt::Pair>> = None;
                let a: String;
                let mut cex: Seq<smt::Pair> = Seq::new();
                if let Some((a1, c1, s1)) = iso { a = a1; cex = c1; state = Some(s1); }
                else {
                    // the time limit cut to what is left of the budget
                    let t = self.timeout;
                    if let Some(left) = self.remaining() { if kind == "goal" && left < t { cut = true; self.z3.set_limit(std::cmp::max(1, left)); } }
                    let mut a1 = if kind == "requires" { self.z3.check() } else { self.z3.check_both() };
                    if cut { self.z3.set_limit(t); }
                    if kind == "goal" && a1.starts_with("unknown") && a1 != "unknown timeout" {
                        if let Some((a2, c2, s2)) = self.isolated(&q, false) { a1 = a2; cex = c2; state = Some(s2); }
                    }
                    a = a1;
                    if state.is_none() {
                        cex = if kind == "goal" && a != "unsat" { counterexample(&mut self.z3, &self.data, &q) } else { Seq::new() };
                    }
                }
                if cut && a.starts_with("unknown") { self.skipped_here += 1; self.not_attempted += 1; continue; }
                if kind == "goal" && a == "unsat" { self.proved += 1; }
                let rep = if a == "sat" && kind == "goal" && self.f.is_some() {
                    let names: Seq<Seq<char>> = cex.iter().map(|p| p.name.clone()).collect();
                    let values: Seq<Seq<char>> = cex.iter().map(|p| p.value.clone()).collect();
                    text(&concrete::replay(&self.data, &self.fns, self.f.as_ref().unwrap(), &q.label, &q.start, &q.stop, &names, &values))
                } else { String::new() };
                let state = match state {
                    Some(s) => s,
                    None => if rep == "no" && !q.state.is_empty() {
                        smt::local_values(&q.state, &chars(&self.z3.get_value(&smt::local_terms(&q.state, &int(0)))))
                    } else { Seq::new() },
                };
                self.verdict(&q, &a, &cex, &rep, &state);
            }
            else { self.z3.send(&line); }
        }
    }

    fn verdict(&mut self, q: &smt::Query, a: &str, cex: &[smt::Pair], rep: &str, state: &[smt::Pair]) {
        if let OptDiag::Some { f0 } = smt::verdict(q, &chars(a), &seq_of(cex), &chars(rep), &seq_of(state), &int(self.timeout)) { self.diags.push(f0); }
    }

    /// Run f (concrete.quod), finding inputs with the solver when few satisfy its requires.
    pub fn runs(&mut self, ps: &smt::Ps, f: &typed::TFn, consts: &Seq<Int>, source: &Seq<char>) -> smt::Ps {
        self.f = Some(f.clone());
        let mut st = concrete::first_runs(&self.data, &self.fns, consts, f);
        let mut n = ps.v.n.clone();
        if st.runs.to_i64() < 20 {
            let mut step = concrete::search_start(&concrete::ctx_of(&self.data, &self.fns, consts, f), &st, &n, &int(self.timeout));
            loop {
                for l in &step.lines {
                    let l = text(l);
                    if l == "(push 1)" { self.z3.push(); } else if l == "(pop 1)" { self.z3.pop(); } else { self.z3.send(&l); }
                }
                if step.done { break; }
                let a = if step.check { self.z3.check() } else { "unsat".to_string() };
                let vals = if a != "unsat" && !step.asks.is_empty() { self.z3.get_value(&step.asks) } else { String::new() };
                step = concrete::search_answer(&step.search, &chars(&a), &chars(&vals));
            }
            n = step.search.n.clone();
            st = concrete::run_all(&self.data, &self.fns, consts, f, &st, &step.search.found, &int(0));
        }
        let no_cex = concrete::no_counterexample(&st, &concrete::untaken(f, &st, source));
        smt::with_runs(ps, &st.hits, &no_cex, &n)
    }

    /// The values of ps in the model, as shown; None unless all read.
    fn model(&mut self, ps: &Seq<smt::Sym>) -> Option<Seq<Seq<char>>> {
        let mut known: Map<Seq<char>, Seq<char>> = Map::new();
        for _ in 0..100 {
            let rd = smt::counterexample(&self.data, ps, &known);
            if rd.done {
                return if rd.pairs.len() == ps.len() { Some(rd.pairs.iter().map(|x| x.value.clone()).collect()) } else { None };
            }
            let answer = chars(&self.z3.get_value(&rd.asks));
            match smt::learned(&known, &rd.asks, &answer) { OptMap::Some { f0 } => known = f0, OptMap::None => return None }
        }
        None
    }

    fn confirmed(&mut self, f: &typed::TFn, ps: &Seq<smt::Sym>, accepted_only: bool) -> Seq<Seq<char>> {
        match self.model(ps) { None => Seq::new(), Some(shown) => concrete::confirm(&self.data, &self.fns, f, &shown, accepted_only) }
    }

    fn witness_pairs(f: &typed::TFn, texts: &[Seq<char>]) -> Seq<smt::Pair> {
        let mut names: Seq<Seq<char>> = f.params.iter().map(|p| p.name.clone()).collect();
        names.push(chars("result_a"));
        names.push(chars("result_b"));
        names.into_iter().zip(texts.iter()).map(|(n, t)| smt::Pair { name: n.clone(), value: t.clone() }).collect()
    }

    /// Vcgen.Completeness: does the contract determine the result? Returns v and whether it does.
    pub fn completeness(&mut self, cx: &smt::Ctx, v: &smt::V, f: &typed::TFn) -> (smt::V, bool) {
        let t = self.timeout;
        self.f = Some(f.clone());
        let c = smt::completeness(cx, v, f, &int(t));
        self.drain(&c.v);
        let a = self.z3.check();
        let mut w: Seq<Seq<char>> = Seq::new();
        if a != "unsat" {
            w = self.confirmed(f, &c.ps, false);
            if w.is_empty() {
                for l in smt::mbqi(true, &int(t)) { self.z3.send(&text(&l)); }
                if self.z3.check() != "unsat" { w = self.confirmed(f, &c.ps, false); }
                for l in smt::mbqi(false, &int(t)) { self.z3.send(&text(&l)); }
                if w.is_empty() { w = concrete::comp_search(&self.data, &self.fns, f, false); }
            }
        }
        if let OptDiag::Some { f0 } = smt::comp_verdict(f, &chars(&a), &Run::witness_pairs(f, &w), &int(t)) { self.diags.push(f0); }
        self.z3.pop();
        if let super::option::Option__typed__TLoose::Some { .. } = f.relax {
            let mut w2 = concrete::comp_search(&self.data, &self.fns, f, true);
            if w2.is_empty() {
                self.z3.push();
                self.z3.send(&format!("(assert (not {}))", text(&c.same)));
                for l in smt::mbqi(true, &int(t)) { self.z3.send(&text(&l)); }
                if self.z3.check() != "unsat" { w2 = self.confirmed(f, &c.ps, true); }
                for l in smt::mbqi(false, &int(t)) { self.z3.send(&text(&l)); }
                self.z3.pop();
            }
            if let OptDiag::Some { f0 } = smt::loose_witness(f, &Run::witness_pairs(f, &w2)) { self.diags.push(f0); }
        }
        self.z3.pop();
        self.li = c.v.lines.len();
        self.qi = c.v.queries.len();
        (c.v, a == "unsat")
    }

    /// Vcgen.PinnedInputs (--require-contracts).
    pub fn pinned(&mut self, cx: &smt::Ctx, v: &smt::V, f: &typed::TFn) -> smt::V {
        let p = smt::pinned(cx, v, f, &int(self.timeout));
        self.drain(&p.v);
        if p.rest.is_empty() { return p.v; }
        if self.z3.check() != "unsat" {
            for pin in &p.pins {
                self.z3.push(); self.z3.send(&format!("(assert {})", text(&pin.differ))); let a = self.z3.check(); self.z3.pop();
                let degenerate = if pin.is_seq && a == "unsat" {
                    self.z3.push(); self.z3.send(&format!("(assert {})", text(&pin.small))); let small = self.z3.check(); self.z3.pop();
                    small != "unsat"
                } else { a == "unsat" };
                if degenerate { self.diags.push(smt::pin_diag(f, pin)); }
            }
            for arg in &p.args {
                for l in &arg.lines {
                    let l = text(l);
                    if l == "(push 1)" { self.z3.push(); } else { self.z3.send(&l); }
                }
                let a = self.z3.check(); self.z3.pop();
                if a == "unsat" { self.diags.push(smt::arg_diag(f, arg)); }
            }
        }
        for l in &p.rest {
            let l = text(l);
            if l == "(pop 1)" { self.z3.pop(); } else { self.z3.send(&l); }
        }
        p.v
    }
}

// ---------- the sources, load, verify, the report ----------

/// The program: its root file, and where its imports are looked for (as selfquod.py: the root's
/// directory first, then the standard library).
pub struct Sources {
    pub root_path: String,
    pub root_text: String,
    pub local: std::collections::BTreeMap<String, (String, String)>,   // module -> (path, text)
    pub library: std::collections::BTreeMap<String, String>,           // module -> text
}

pub struct Diagnostic {
    pub file: String, pub fn_name: String, pub line: i64, pub col: i64,
    pub kind: String, pub status: String, pub severity: String, pub property: String,
    pub pairs: Seq<(String, String)>, pub witness: bool, pub evidence: String, pub reason: String, pub message: String,
    /// where the function ends (notes and proofs); `form`: 0 an error of loading or typing, 1 a note, 2 a proof (what `--json` shows)
    pub end_line: i64, pub end_col: i64, pub form: u8,
}

pub struct Report { pub loaded: bool, pub proved: i64, pub determined: i64, pub with_contract: i64, pub lemmas: i64, pub diags: Vec<Diagnostic>,
    /// the typed program, when it loads (what `build` generates code from)
    pub program: Option<typed::TProgram>,
    /// obligations not sent to the solver (time budget used up); proved ones taken from the proof cache
    pub not_attempted: i64, pub from_cache: i64,
    /// the check could not be made (an unknown --function): the message
    pub failure: Option<String> }

fn linecol(src: &[char], k: &Int) -> (i64, i64) { linecol_at(src, k.to_i64()) }
fn linecol_at(src: &[char], k: i64) -> (i64, i64) {
    let k = std::cmp::max(0, std::cmp::min(k, src.len() as i64)) as usize;
    let line = src[..k].iter().filter(|c| **c == '\n').count() as i64 + 1;
    let last = src[..k].iter().rposition(|c| *c == '\n').map(|p| p as i64).unwrap_or(-1);
    (line, k as i64 - (last + 1) + 1)
}

const COMPLETENESS: [&str; 2] = ["the contract determines a unique result", "the 'loose' relation restricts the results"];
const REVIEW: &str = "used by the contracts of ";
const STYLES: [(&str, &str); 7] = [("properties", " by properties"), ("model", " by a model"), ("restated", " restating the body"),
    ("none", " missing (no ensures)"), ("lemma-as-function", " lemma written as a function"),
    ("pinned-input", " input fixed by its requires"), ("returns-argument", " already guaranteed by its requires")];

struct Texts { by_mod: Map<String, (String, Seq<char>)>, root: (String, Seq<char>), library: Set<String> }

impl Texts {
    fn of_fn(&self, fn_name: &str) -> &(String, Seq<char>) {
        match fn_name.find('.') { Some(k) => self.by_mod.get(&fn_name[..k]).unwrap_or(&self.root), None => &self.root }
    }
    fn place(&self, fn_name: &str, start: &Int) -> (String, i64, i64) {
        let (file, t) = self.of_fn(fn_name);
        let (l, c) = linecol(t, start);
        (file.clone(), l, c)
    }
    fn end(&self, fn_name: &str, stop: &Int) -> (i64, i64) { linecol(&self.of_fn(fn_name).1, stop) }
    fn standard(&self, name: &str) -> bool {
        match name.find('.') { Some(k) => self.library.contains(&name[..k]), None => false }
    }
}

fn note(texts: &Texts, n: &style::Note) -> Diagnostic {
    let (file, line, col) = texts.place(&text(&n.fn_name), &n.start);
    let (end_line, end_col) = texts.end(&text(&n.fn_name), &n.stop);
    Diagnostic { file, fn_name: text(&n.fn_name), line, col, kind: text(&n.kind), status: text(&n.status), severity: text(&n.severity),
        property: text(&n.property), pairs: Seq::new(), witness: false, evidence: String::new(), reason: String::new(), message: text(&n.message),
        end_line, end_col, form: 1 }
}

fn severity(d: &smt::Diag) -> &'static str {
    let status = text(&d.status);
    let label = text(&d.label);
    if status == "witness" { return "info"; }
    if status == "loose-accepts-all" { return "warning"; }
    if COMPLETENESS.contains(&label.as_str()) && (status == "inconclusive" || status == "not-attempted") { return "warning"; }
    "error"
}

pub fn plain_error(file: &str, src: &[char], start: &Int, kind: &str, message: String, fn_name: String) -> Diagnostic {
    let (line, col) = linecol(src, start);
    // where it ends: the parser and the type checker give where an error starts only; the F# span is the token
    // there for a name or a character (an expression longer than its first token ends sooner here)
    let k = std::cmp::max(0, std::cmp::min(start.to_i64(), src.len() as i64)) as usize;
    let word = src[k..].iter().take_while(|c| c.is_alphanumeric() || **c == '_').count();
    // a string or a character not closed: up to the end of its line, where the lexer stopped
    let stop = if message.contains("is not closed on its line") { k + src[k..].iter().take_while(|c| **c != '\n').count() }
        else { k + std::cmp::max(word, 1) };
    let (end_line, end_col) = linecol_at(src, stop as i64);
    Diagnostic { file: file.to_string(), fn_name, line, col, kind: kind.to_string(), status: String::new(), severity: "error".to_string(),
        property: String::new(), pairs: Seq::new(), witness: false, evidence: String::new(), reason: String::new(), message,
        end_line, end_col, form: 0 }
}

/// selfquod.py's verify: parse, load the imports, type-check, prove; the report.
/// What the command line adds to selfquod.py's check (Pipeline.Settings): the time budget of the whole
/// check in seconds (0: none), the one function to prove (--function), the folder of the proof cache.
#[derive(Default)]
pub struct Settings { pub budget: i64, pub only: Option<String>, pub cache: Option<String>, pub version: String,
    /// build without proving (--skip-proofs): loaded and type-checked only
    pub skip_proofs: bool,
    /// told `done total what` before and after each function checked (quod mcp: MCP progress)
    pub progress: Option<std::rc::Rc<dyn Fn(f64, i64, &str)>>,
    /// set from another thread to stop (quod mcp: notifications/cancelled); what is left is not attempted
    pub cancel: Option<std::sync::Arc<std::sync::atomic::AtomicBool>> }

pub fn verify(src: &Sources, z3: Shared, timeout: i64, require_contracts: bool) -> Report {
    verify_with(src, z3, timeout, require_contracts, &Settings::default())
}

pub fn verify_with(src: &Sources, z3: Shared, timeout: i64, require_contracts: bool, settings: &Settings) -> Report {
    let failed = |ds: Vec<Diagnostic>| Report { loaded: false, proved: 0, determined: 0, with_contract: 0, lemmas: 0, diags: ds, program: None,
        not_attempted: 0, from_cache: 0, failure: None };
    let root_text = chars(&src.root_text);
    mark("start");
    let root = match parser::parse(&root_text) {
        parser::Outcome::Done { f0 } => f0,
        parser::Outcome::Rejected { f0, f1 } => return failed(vec![plain_error(&src.root_path, &root_text, &f1, "parse", text(&f0), String::new())]),
    };
    // gather: the modules the program imports, from its directory or the standard library
    let mut mods: Map<Seq<char>, modules::Source> = Map::new();
    let mut by_mod: Map<String, (String, Seq<char>)> = Map::new();
    let mut queue: Seq<String> = root.imports.iter().map(|i| text(&i.name)).collect();
    let mut seen: Set<String> = Set::new();
    let mut k = 0;
    while k < queue.len() {
        let n = queue[k].clone(); k += 1;
        if !seen.insert(n.clone()) { continue; }
        let (local, path, t) = match (src.local.get(&n), src.library.get(&n)) {
            (Some((p, t)), _) => (true, p.clone(), t.clone()),
            (None, Some(t)) => (false, format!("stdlib/{}.quod", n), t.clone()),
            _ => continue,
        };
        let tc = chars(&t);
        by_mod.insert(n.clone(), (path.clone(), tc.clone()));
        let s = match parser::parse(&tc) {
            parser::Outcome::Done { f0 } => {
                queue.extend(f0.imports.iter().map(|i| text(&i.name)));
                modules::Source { path: chars(&path), local, library: !local, parsed: true, program: f0, error: Seq::new(), at: super::quod::quod_rt::Int::from(0) }
            }
            parser::Outcome::Rejected { f0, f1 } => modules::Source { path: chars(&path), local, library: !local, parsed: false,
                program: super::tree::Program { imports: Seq::new(), types: Seq::new(), fns: Seq::new() }, error: f0, at: f1 },
        };
        mods.insert(chars(&n), s);
    }
    let stem = { let b = src.root_path.rsplit(|c| c == '/' || c == '\\').next().unwrap_or(""); b.strip_suffix(".quod").unwrap_or(b).to_string() };
    mark("parse + gather");
    let ld = modules::load(&chars(&src.root_path), &chars(&stem), &root, &mods);
    let texts = Texts { by_mod, root: (src.root_path.clone(), root_text.clone()), library: src.library.keys().cloned().collect() };
    // an error of loading or typing: placed in its file (by path, then by module, else the root)
    let at = |file_or_mod: &str, start: &Int, msg: String, kind: &str, fn_name: String| -> Diagnostic {
        let (file, t) = texts.by_mod.values().find(|(p, _)| p == file_or_mod)
            .or_else(|| texts.by_mod.get(file_or_mod))
            .unwrap_or(&texts.root);
        plain_error(file, t, start, kind, msg, fn_name)
    };
    if !ld.ok {
        return failed(ld.errors.iter().map(|e| at(&text(&e.file), &e.start, text(&e.message), if e.syntax { "syntax" } else { "module" }, text(&e.fn_name))).collect());
    }
    mark("load");
    let c = typecheck::check_program(&ld.program);
    mark("type-check");
    if !c.errs.is_empty() {
        return failed(c.errs.iter().map(|e| {
            let owner = text(&e.owner);
            let m = match owner.find('.') { Some(k) => owner[..k].to_string(), None => String::new() };
            at(&m, &e.start, text(&e.message), "type", text(&e.fn_name))
        }).collect());
    }
    let prog = c.program;
    let whole = prog.clone();
    let fns_list = prog.fns.clone();
    let refused = style::before_proofs(&fns_list);
    if !refused.is_empty() { return failed(refused.iter().map(|n| note(&texts, n)).collect()); }
    if settings.skip_proofs {
        STANDARD.with(|s| *s.borrow_mut() = texts.library.clone());
        return Report { loaded: true, proved: 0, determined: 0, with_contract: 0, lemmas: 0, diags: Vec::new(), program: Some(whole),
            not_attempted: 0, from_cache: 0, failure: None };
    }
    let data: Map<Seq<char>, typed::Data> = prog.types.iter().map(|d| (d.name.clone(), d.clone())).collect();
    let fns: Map<Seq<char>, typed::TFn> = fns_list.iter().map(|f| (f.name.clone(), f.clone())).collect();
    mark("before_proofs");
    let consts = concrete::program_constants(&fns_list);
    let source_of = |f: &typed::TFn| -> Seq<char> { texts.of_fn(&text(&f.name)).1.clone() };
    // --function: one function proved, the others taken as proved
    if let Some(only) = &settings.only {
        if !fns_list.iter().any(|f| text(&f.name) == *only) {
            let mut rep = failed(Vec::new());
            rep.failure = Some(format!("--function: the program has no function '{}' (a function of an imported module is named with its module: lib.f)", only));
            return rep;
        }
    }
    let omitted: Set<String> = match &settings.only {
        Some(only) => fns_list.iter().map(|f| text(&f.name)).filter(|n| n != only).collect(),
        None => Set::new(),
    };
    // the proof cache: the functions written in an imported module (not the copies of its generics), by module;
    // a module whose entry is in the cache (same text, same imports, same version) is not proved again
    let written: Set<String> = ld.program.fns.iter().filter(|f| f.generics.is_empty()).map(|f| text(&f.name)).collect();
    let mut by_module: Vec<(String, Vec<String>)> = Vec::new();
    for f in &fns_list {
        let n = text(&f.name);
        if !written.contains(&n) { continue; }
        let m = match n.find('.') { Some(k) => n[..k].to_string(), None => continue };
        if !texts.by_mod.contains_key(&m) { continue; }
        match by_module.iter_mut().find(|(x, _)| *x == m) { Some(e) => e.1.push(n), None => by_module.push((m, vec![n])) }
    }
    let imports_of = |m: &str| -> Vec<String> {
        mods.get(&chars(m)).map(|s| s.program.imports.iter().map(|i| text(&i.name)).collect()).unwrap_or_default()
    };
    // the key of a module, as Modules.load makes it: its name, its file as the F# quod names it (beside the
    // program, or stdlib/), its text as written, and the keys of the modules it imports; so that the native
    // quod and the F# one share a cache
    let root_dir = {
        let p = &src.root_path;
        let d = match p.rfind(|c| c == '/' || c == '\\') { Some(k) => p[..k].to_string(), None => String::new() };
        if cfg!(windows) { d.replace('/', "\\") } else { d }
    };
    let sep = if cfg!(windows) { "\\" } else { "/" };
    let mut keys: std::collections::BTreeMap<String, String> = std::collections::BTreeMap::new();
    fn key_of(m: &str, keys: &mut std::collections::BTreeMap<String, String>, stack: &mut Vec<String>,
              info: &dyn Fn(&str) -> Option<(String, String, Vec<String>)>) -> Option<String> {
        if let Some(k) = keys.get(m) { return Some(k.clone()); }
        if stack.iter().any(|x| x == m) { return None; }
        let (target, raw, imports) = info(m)?;
        stack.push(m.to_string());
        let mut below: Vec<String> = imports;
        below.sort(); below.dedup();
        let below: Vec<String> = below.iter().map(|i| format!("{}={}", i, key_of(i, keys, stack, info).unwrap_or("?".to_string()))).collect();
        stack.pop();
        let whole = [vec![m.to_string(), target, raw], below].concat().join("\u{0}");
        let k = sha256_hex(whole.as_bytes());
        keys.insert(m.to_string(), k.clone());
        Some(k)
    }
    let info = |m: &str| -> Option<(String, String, Vec<String>)> {
        let s = mods.get(&chars(m))?;
        let wanted = format!("{}.quod", m);
        let (target, raw) = if s.local {
            let path = texts.by_mod.get(m)?.0.clone();
            // File.ReadAllText: as written, without a byte order mark
            let raw = std::fs::read_to_string(&path).map(|t| t.trim_start_matches('\u{feff}').to_string()).unwrap_or_else(|_| text(&texts.by_mod.get(m).unwrap().1));
            (if root_dir.is_empty() { wanted } else if root_dir.ends_with(sep) { format!("{}{}", root_dir, wanted) } else { format!("{}{}{}", root_dir, sep, wanted) }, raw)
        } else { (format!("stdlib/{}", wanted), text(&texts.by_mod.get(m)?.1)) };
        Some((target, raw, imports_of(m)))
    };
    let mut entry_of: std::collections::BTreeMap<String, String> = std::collections::BTreeMap::new();
    for (m, _) in &by_module {
        if let Some(k) = key_of(m, &mut keys, &mut Vec::new(), &info) {
            let whole = format!("{}\u{0}{}\u{0}{}", settings.version, if require_contracts { "True" } else { "False" }, k);
            entry_of.insert(m.clone(), sha256_hex(whole.as_bytes())[..32].to_string());
        }
    }
    let entry = |dir: &str, m: &str| -> String {
        format!("{}/{}.{}.proved", dir, m, entry_of.get(m).cloned().unwrap_or_default())
    };
    let mut from_cache: Vec<(String, i64)> = Vec::new();
    if let (Some(dir), None) = (&settings.cache, &settings.only) {
        for (m, _) in &by_module {
            if let Ok(t) = std::fs::read_to_string(entry(dir, m)) {
                if let Ok(n) = t.trim().parse::<i64>() { from_cache.push((m.clone(), n)); }
            }
        }
    }
    let cached: Set<String> = by_module.iter().filter(|(m, _)| from_cache.iter().any(|(x, _)| x == m)).flat_map(|(_, fs)| fs.iter().cloned()).collect();
    let skip = |f: &typed::TFn| { let n = text(&f.name); cached.contains(&n) || omitted.contains(&n) };
    let mut proved_by: Map<String, i64> = Map::new();
    // run_program
    let mut r = Run::new(z3, data.clone(), fns, timeout);
    r.budget = settings.budget * 1000;
    r.cancel = settings.cancel.clone();
    let b = smt::begin(&data, &fns_list);
    mark("smt.begin");
    let cx = b.cx;
    let mut v = b.v;
    r.drain(&v);
    for f in &fns_list {
        if smt::terminating(f) && !skip(f) {
            let before = r.proved;
            let ps = smt::head(&cx, &v, f); r.drain(&ps.v);
            mark(&format!("head {}", text(&f.name)));
            let ran = if r.over_budget() { ps.clone() } else { r.runs(&ps, f, &consts, &source_of(f)) };
            mark(&format!("runs {}", text(&f.name)));
            v = smt::termination_from(&cx, &ran, f); r.drain(&v);
            r.report_skipped(f);
            *proved_by.entry(text(&f.name)).or_insert(0) += r.proved - before;
            mark(&format!("termination {}", text(&f.name)));
        }
    }
    r.f = None;
    v = smt::recursive_defs(&cx, &v, &fns_list, &int(0)); r.drain(&v);
    mark("recursive_defs");
    let total = fns_list.iter().filter(|f| !skip(f)).count() as i64
        + fns_list.iter().filter(|f| !f.post.is_empty() && !f.is_lemma && !omitted.contains(&text(&f.name)) && !skip(f)).count() as i64;
    let mut step = 0i64;
    let tell = |d: f64, what: String| if let Some(p) = &settings.progress { p(d, total, &what); };
    for f in &fns_list {
        if skip(f) { continue; }
        tell(step as f64 + 0.5, format!("checking the obligations of {}", text(&f.name)));
        let before = r.proved;
        let ps = smt::head(&cx, &v, f); r.drain(&ps.v);
        mark(&format!("head {}", text(&f.name)));
        let ran = if r.over_budget() { ps.clone() } else { r.runs(&ps, f, &consts, &source_of(f)) };
        mark(&format!("runs {}", text(&f.name)));
        v = smt::function_from(&cx, &ran, f, &int(timeout)); r.drain(&v);
        r.report_skipped(f);
        *proved_by.entry(text(&f.name)).or_insert(0) += r.proved - before;
        mark(&format!("function {}", text(&f.name)));
        step += 1;
        tell(step as f64, format!("checked the obligations of {}", text(&f.name)));
    }
    for f in &fns_list {
        if !f.post.is_empty() && !f.is_lemma && !omitted.contains(&text(&f.name)) {
            let det = if cached.contains(&text(&f.name)) { true }
                else if r.over_budget() { r.completeness_skipped(f); false }
                else {
                    let before = r.proved;
                    tell(step as f64 + 0.5, format!("checking the completeness of {}", text(&f.name)));
                    let (v2, det) = r.completeness(&cx, &v, f);
                    step += 1;
                    tell(step as f64, format!("checked the completeness of {}", text(&f.name)));
                    mark(&format!("completeness {}", text(&f.name)));
                    v = v2;
                    *proved_by.entry(text(&f.name)).or_insert(0) += r.proved - before;
                    det
                };
            let name = text(&f.name);
            let m = name.split('.').next().unwrap_or("").to_string();
            if !["console", "files", "clock", "rand", "net", "strings", "option"].contains(&m.as_str()) || !name.contains('.') {
                r.with_contract += 1;
                r.determined += det as i64;
            }
        }
    }
    if require_contracts {
        for f in &fns_list { if !f.is_lemma && !skip(f) && !r.over_budget() { v = r.pinned(&cx, &v, f); } }
    }
    let from_cache_total: i64 = from_cache.iter().map(|(_, n)| n).sum();
    // a module is remembered when all its functions were proved, with nothing to say about any of them;
    // the cache is only a speed-up: a file that cannot be written is left out
    if let (Some(dir), None, 0) = (&settings.cache, &settings.only, r.not_attempted) {
        let spoken: Set<String> = r.diags.iter().map(|d| text(&d.fn_name)).collect();
        for (m, fs) in &by_module {
            if from_cache.iter().any(|(x, _)| x == m) || fs.iter().any(|f| spoken.contains(f)) { continue; }
            let _ = std::fs::create_dir_all(dir);
            if let Ok(rd) = std::fs::read_dir(dir) {
                for e in rd.filter_map(|e| e.ok()) {
                    let n = e.file_name().to_string_lossy().into_owned();
                    if n.starts_with(&format!("{}.", m)) && n.ends_with(".proved") { let _ = std::fs::remove_file(e.path()); }
                }
            }
            let n: i64 = fs.iter().map(|f| proved_by.get(f).cloned().unwrap_or(0)).sum();
            let _ = std::fs::write(entry(dir, m), format!("{}\n", n));
        }
    }
    // the diagnostics, as selfquod.py lists them
    let mut ds: Vec<Diagnostic> = Vec::new();
    for d in &r.diags {
        let status = text(&d.status);
        let label = text(&d.label);
        let kd = if status == "pinned-input" || status == "returns-argument" { "contract" } else if status == "witness" { "loose" }
            else if COMPLETENESS.contains(&label.as_str()) { "completeness" } else { "proof" };
        let (file, line, col) = texts.place(&text(&d.fn_name), &d.start);
        let (end_line, end_col) = texts.end(&text(&d.fn_name), &d.stop);
        ds.push(Diagnostic { file, fn_name: text(&d.fn_name), line, col, kind: kd.to_string(), status, severity: severity(d).to_string(),
            property: label, pairs: d.cex.iter().map(|p| (text(&p.name), text(&p.value))).collect(), witness: kd == "completeness",
            evidence: text(&d.evidence), reason: text(&d.reason), message: text(&d.message), end_line, end_col, form: 2 });
    }
    // one function proved is not a program proved: said in the report, as a warning
    if let Some(only) = &settings.only {
        let f = fns_list.iter().find(|f| text(&f.name) == *only).unwrap();
        let (file, line, col) = texts.place(only, &f.start);
        let (end_line, end_col) = texts.end(only, &f.stop);
        ds.push(Diagnostic { file, fn_name: only.clone(), line, col, kind: "proof".to_string(), status: "partial".to_string(),
            severity: "warning".to_string(), property: String::new(), pairs: Seq::new(), witness: false, evidence: String::new(), reason: String::new(),
            message: format!("only '{}' was proved (--function): the {} other function(s) were not, and their contracts were taken as true", only, omitted.len()),
            end_line, end_col, form: 1 });
    }
    // with --function, what is said of the contracts is said of that function only
    let of_only = |n: &style::Note| -> bool {
        match &settings.only {
            None => true,
            Some(only) => text(&n.fn_name) == *only || (text(&n.kind) == "review" && text(&n.property).strip_prefix(REVIEW)
                .map(|l| l.split(", ").any(|u| u == only)).unwrap_or(false)),
        }
    };
    ds.extend(style::diagnostics(&data, &fns_list).iter().filter(|n| of_only(n)).map(|n| note(&texts, n)));
    if require_contracts { ds.extend(style::required(&fns_list).iter().map(|n| note(&texts, n))); }
    ds.extend(style::review(&data, &fns_list).iter().filter(|n| of_only(n)).map(|n| note(&texts, n)));
    mark("style");
    let lemmas = fns_list.iter().filter(|f| f.is_lemma && !omitted.contains(&text(&f.name))).count() as i64;
    let mut rep = Report { loaded: true, proved: r.proved + from_cache_total, determined: r.determined, with_contract: r.with_contract, lemmas, diags: ds,
        program: Some(whole), not_attempted: r.not_attempted, from_cache: from_cache_total, failure: None };
    // what the summary needs to know of the standard library travels in the report
    STANDARD.with(|s| *s.borrow_mut() = texts.library.clone());
    rep
}

thread_local! { static STANDARD: RefCell<Set<String>> = RefCell::new(Set::new()); }

fn standard(name: &str) -> bool {
    match name.find('.') { Some(k) => STANDARD.with(|s| s.borrow().contains(&name[..k])), None => false }
}

/// Diagnostics.toBuildText: the format MSBuild reads, one line with a code (QUOD0001...)
pub fn build_text_of_diag(j: &Diagnostic) -> String {
    let code = match j.kind.as_str() {
        "syntax" | "parse" => "QUOD0001", "type" => "QUOD0002", "proof" => "QUOD0003", "completeness" => "QUOD0004",
        "contract" => "QUOD0005", "loose" => "QUOD0006", _ => "QUOD0007",
    };
    let t = text_of_diag(j).replace('\r', "").replace("\n    ", "; ").replace('\n', " ");
    let head = format!("{}({},{}): {}: ", j.file, j.line, j.col, j.severity);
    format!("{}({},{}): {} {}: {}", j.file, j.line, j.col, j.severity, code, &t[head.len()..])
}

pub fn text_of_diag(j: &Diagnostic) -> String {
    let mut s = format!("{}({},{}): {}: ", j.file, j.line, j.col, j.severity);
    if !j.fn_name.is_empty() { s += &format!("in {}: ", j.fn_name); }
    s += &j.message;
    if !j.pairs.is_empty() {
        s += if j.witness { "\n    witness: " } else { "\n    counterexample: " };
        s += &j.pairs.iter().map(|(n, v)| format!("{} = {}", n, v)).collect::<Seq<_>>().join(", ");
    }
    if !j.reason.is_empty() && j.reason != "timeout" && j.reason != "budget" { s += &format!("\n    solver: {}", j.reason); }
    s
}

/// Pipeline.summary: the counts, then the styles of the contracts and what to review.
pub fn summary(r: &Report) -> String {
    let ds = &r.diags;
    let errors: Seq<&Diagnostic> = ds.iter().filter(|d| d.severity == "error").collect();
    let failed = errors.iter().filter(|d| d.kind == "proof" && d.status != "inconclusive" && d.status != "not-attempted").count();
    let unproved = errors.iter().filter(|d| d.kind == "proof" && d.status == "inconclusive").count();
    let under = errors.iter().filter(|d| d.kind == "completeness").count();
    let loose_all = ds.iter().filter(|d| d.status == "loose-accepts-all").count();
    let styles: Seq<String> = STYLES.iter().map(|(st, t)| (ds.iter().filter(|d| d.kind == "contract" && d.status == *st && !standard(&d.fn_name)).count(), t))
        .filter(|(n, _)| *n > 0).map(|(n, t)| format!("{}{}", n, t)).collect();
    let freedom = |fname: &str| -> String {
        match ds.iter().find(|d| d.kind == "loose" && d.status == "witness" && d.fn_name == fname) {
            None => fname.to_string(),
            Some(w) => {
                let get = |k: &str| w.pairs.iter().find(|(n, _)| n == k).map(|(_, v)| v.clone()).unwrap_or_default();
                let inputs: Seq<String> = w.pairs.iter().filter(|(k, _)| k != "result_a" && k != "result_b").map(|(k, v)| format!("{} = {}", k, v)).collect();
                format!("{} ({}{}{} or {})", fname, inputs.join(", "), if inputs.is_empty() { "" } else { ": " }, get("result_a"), get("result_b"))
            }
        }
    };
    let loose: Seq<String> = ds.iter().filter(|d| d.kind == "loose" && d.status == "declared").map(|d| freedom(&d.fn_name)).collect();
    let mut models: Seq<String> = Seq::new();
    for d in ds {
        if d.kind != "review" { continue; }
        let listed = d.property.get(REVIEW.len()..).unwrap_or("").to_string();
        let users: Seq<&str> = listed.split(", ").filter(|u| !standard(u)).collect();
        if standard(&d.fn_name) && users.is_empty() { continue; }
        models.push(format!("{} ({})", d.fn_name, if standard(&d.fn_name) { users.join(", ") } else { listed.clone() }));
    }
    let mut s = format!("{} proof obligation(s) proved", r.proved);
    if r.from_cache > 0 { s += &format!(" ({} of them by an earlier check, in imported modules that have not changed)", r.from_cache); }
    if failed > 0 { s += &format!(", {} failed", failed); }
    if unproved > 0 { s += &format!(", {} not proved (inconclusive: no counterexample either)", unproved); }
    if r.not_attempted > 0 { s += &format!(", {} not attempted (time budget used up)", r.not_attempted); }
    s += &format!("; {} of {} contract(s) determine their result", r.determined, r.with_contract);
    if under > 0 { s += &format!(", {} underspecified", under); }
    if loose_all > 0 { s += &format!(", {} with a 'loose' that accepts every result", loose_all); }
    if !styles.is_empty() { s += &format!("; contracts: {}", styles.join(", ")); }
    if r.lemmas > 0 { s += &format!("; {} lemma(s)", r.lemmas); }
    if let Some(d) = ds.iter().find(|d| d.status == "partial") { s += &format!("; only {} was proved (--function)", d.fn_name); }
    if !loose.is_empty() { s += &format!("; loose: {}", loose.join(", ")); }
    if !models.is_empty() { s += &format!("; to review with the contracts: {}", models.join(", ")); }
    s
}

/// What `selfquod.py check` prints (stderr, then stdout), as lines.
pub fn check_text(r: &Report) -> String {
    let mut out = String::new();
    for d in r.diags.iter().filter(|d| d.severity == "error" || !d.file.starts_with("stdlib/")) {
        if d.severity != "info" { out += &text_of_diag(d); out.push('\n'); }
    }
    if !r.loaded { out += "rejected: the program does not load or type-check\n"; return out; }
    let ok = !r.diags.iter().any(|d| d.severity == "error");
    out += &format!("{}: {}\n", if ok { "verified" } else { "rejected" }, summary(r));
    out
}

/// SHA-256 of the bytes, in upper-case hexadecimal (the key of a proof cache entry)
pub fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2];
    let mut h: [u32; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
    let mut m = data.to_vec();
    m.push(0x80);
    while m.len() % 64 != 56 { m.push(0); }
    m.extend_from_slice(&((data.len() as u64) * 8).to_be_bytes());
    for block in m.chunks(64) {
        let mut w = [0u32; 64];
        for t in 0..16 { w[t] = u32::from_be_bytes([block[4 * t], block[4 * t + 1], block[4 * t + 2], block[4 * t + 3]]); }
        for t in 16..64 {
            let s0 = w[t - 15].rotate_right(7) ^ w[t - 15].rotate_right(18) ^ (w[t - 15] >> 3);
            let s1 = w[t - 2].rotate_right(17) ^ w[t - 2].rotate_right(19) ^ (w[t - 2] >> 10);
            w[t] = w[t - 16].wrapping_add(s0).wrapping_add(w[t - 7]).wrapping_add(s1);
        }
        let mut v = h;
        for t in 0..64 {
            let s1 = v[4].rotate_right(6) ^ v[4].rotate_right(11) ^ v[4].rotate_right(25);
            let ch = (v[4] & v[5]) ^ (!v[4] & v[6]);
            let t1 = v[7].wrapping_add(s1).wrapping_add(ch).wrapping_add(K[t]).wrapping_add(w[t]);
            let s0 = v[0].rotate_right(2) ^ v[0].rotate_right(13) ^ v[0].rotate_right(22);
            let maj = (v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]);
            let t2 = s0.wrapping_add(maj);
            v = [t1.wrapping_add(t2), v[0], v[1], v[2], v[3].wrapping_add(t1), v[4], v[5], v[6]];
        }
        for k in 0..8 { h[k] = h[k].wrapping_add(v[k]); }
    }
    h.iter().map(|x| format!("{:08X}", x)).collect()
}
