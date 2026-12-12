// The verification of a program by the compiler in Quod, built to Rust: what selfquod.py does for
// `check`, line by line (Session, counterexample, Run, verify, summary), with z3 behind one function
// of text (Z3::eval). Natively z3 is a process; in a page, z3.wasm through an import.
use std::cell::RefCell;
use super::quod::quod_rt::{Seq, Map, Set};
use std::rc::Rc;
use super::{capabilities, concrete, modules, parser, seal, smt, style, typecheck, typed};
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

/// The clock of the budget: none in WebAssembly, where std::time::Instant panics.
#[cfg(not(target_arch = "wasm32"))]
fn start_clock() -> Option<std::time::Instant> { Some(std::time::Instant::now()) }
#[cfg(target_arch = "wasm32")]
fn start_clock() -> Option<std::time::Instant> { None }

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
    /// started with the budget; WebAssembly has no clock, so no budget there
    clock: Option<std::time::Instant>,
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
            budget: 0, clock: None, skipped_here: 0, not_attempted: 0, cancel: None }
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
        match self.clock { Some(c) if self.budget > 0 => Some(self.budget - c.elapsed().as_millis() as i64), _ => None }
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
    pub failure: Option<String>,
    /// what the summary says of the seal, when a lock applies (Pipeline.sealNote)
    pub seal_note: Option<String> }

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
    pub cancel: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,
    /// the lock of the sealed contracts (--lock); by default contracts.lock next to the program, if there is one
    pub lock: Option<String>,
    /// no z3 was found: said when the proofs start (Pipeline.check looks for it there)
    pub z3_missing: bool }

pub fn verify(src: &Sources, z3: Shared, timeout: i64, require_contracts: bool) -> Report {
    verify_with(src, z3, timeout, require_contracts, &Settings::default())
}

// ---------- the habits of a writer of Dafny (Parser.habits) ----------

fn is_word(c: char) -> bool { c.is_alphanumeric() || c == '_' }

/// \b at k: a word character on one side only
fn boundary(t: &[char], k: usize) -> bool {
    let before = k > 0 && is_word(t[k - 1]);
    let after = k < t.len() && is_word(t[k]);
    before != after
}

fn word_at(t: &[char], k: usize, w: &str) -> bool {
    let w: Vec<char> = w.chars().collect();
    k + w.len() <= t.len() && t[k..k + w.len()] == w[..]
}

fn spaces(t: &[char], mut k: usize) -> usize { while k < t.len() && t[k].is_whitespace() { k += 1; } k }
fn words(t: &[char], mut k: usize) -> usize { while k < t.len() && is_word(t[k]) { k += 1; } k }

/// `\bW\b` at k (W a word): its end
fn keyword(t: &[char], k: usize, w: &str) -> Option<usize> {
    let e = k + w.chars().count();
    if boundary(t, k) && word_at(t, k, w) && boundary(t, e) { Some(e) } else { None }
}

/// \s+ then \w+ from k: the end
fn spaced_word(t: &[char], k: usize) -> Option<usize> {
    let s = spaces(t, k);
    if s == k { return None; }
    let w = words(t, s);
    if w == s { None } else { Some(w) }
}

/// `(?<![|])\|(?![|\s])[^|\n]*[^|\s]\|(?![|])`: |s| for a length
fn bars(t: &[char], i: usize) -> Option<usize> {
    if t[i] != '|' || (i > 0 && t[i - 1] == '|') { return None; }
    if i + 1 >= t.len() || t[i + 1] == '|' || t[i + 1].is_whitespace() { return None; }
    let j = (i + 1..t.len()).find(|&j| t[j] == '|')?;
    if t[j - 1].is_whitespace() || (j + 1 < t.len() && t[j + 1] == '|') { return None; }
    Some(j + 1)
}

/// `:=`, unless it follows `var x` or `for x`
fn assign(t: &[char], i: usize) -> Option<usize> {
    if !word_at(t, i, ":=") { return None; }
    let mut k = i;
    while k > 0 && t[k - 1].is_whitespace() { k -= 1; }
    let we = k;
    while k > 0 && is_word(t[k - 1]) { k -= 1; }
    if k < we {
        let se = k;
        while k > 0 && t[k - 1].is_whitespace() { k -= 1; }
        if k < se && k >= 3 && (word_at(t, k - 3, "var") || word_at(t, k - 3, "for")) && boundary(t, k - 3) { return None; }
    }
    Some(i + 2)
}

/// `^\s*ensures\b.*\breturn\b`: from the start of the line to the last `return`
fn ensures_return(t: &[char]) -> Option<usize> {
    let s = spaces(t, 0);
    let e = keyword(t, s, "ensures")?;
    (e..t.len()).rev().find_map(|k| keyword(t, k, "return"))
}

/// `\b(forall|exists)\s+\w+(\s*:\s*\w+)?\s*::`
fn quantifier(t: &[char], i: usize) -> Option<usize> {
    for q in ["forall", "exists"] {
        if !(boundary(t, i) && word_at(t, i, q)) { continue; }
        let Some(v) = spaced_word(t, i + 6) else { continue };
        let typed = {
            let a = spaces(t, v);
            if a < t.len() && t[a] == ':' { let b = spaces(t, a + 1); let c = words(t, b); if c > b { Some(c) } else { None } } else { None }
        };
        for after in [typed, Some(v)].into_iter().flatten() {
            let d = spaces(t, after);
            if word_at(t, d, "::") { return Some(d + 2); }
        }
    }
    None
}

/// `\bvar\s+\w+`
fn var_decl(t: &[char], i: usize) -> Option<usize> { if boundary(t, i) && word_at(t, i, "var") { spaced_word(t, i + 3) } else { None } }

/// `\bfor\s+\w+\s*(:=|in\b)`
fn for_loop(t: &[char], i: usize) -> Option<usize> {
    if !(boundary(t, i) && word_at(t, i, "for")) { return None; }
    let d = spaces(t, spaced_word(t, i + 3)?);
    if word_at(t, d, ":=") { Some(d + 2) } else { keyword(t, d, "in") }
}

/// `^\s*(method|function|predicate)\s+\w+`
fn other_fn(t: &[char]) -> Option<usize> {
    let s = spaces(t, 0);
    ["method", "function", "predicate"].iter().find_map(|w| if word_at(t, s, w) { spaced_word(t, s + w.len()) } else { None })
}

/// `\blet\s+(mut\s+)?result\b`
fn let_result(t: &[char], i: usize) -> Option<usize> {
    if !(boundary(t, i) && word_at(t, i, "let")) { return None; }
    let a = spaces(t, i + 3);
    if a == i + 3 { return None; }
    if word_at(t, a, "mut") { let b = spaces(t, a + 3); if b > a + 3 { if let Some(e) = keyword(t, b, "result") { return Some(e); } } }
    keyword(t, a, "result")
}

/// `\breturns\s*\(`
fn returns(t: &[char], i: usize) -> Option<usize> {
    if !(boundary(t, i) && word_at(t, i, "returns")) { return None; }
    let a = spaces(t, i + 7);
    if a < t.len() && t[a] == '(' { Some(a + 1) } else { None }
}

/// The non-overlapping matches of a pattern in a line, left to right: (start, end)
fn matches(t: &[char], at: impl Fn(&[char], usize) -> Option<usize>) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < t.len() {
        match at(t, i) { Some(e) if e > i => { out.push((i, e)); i = e; } _ => i += 1 }
    }
    out
}

/// The column as .NET counts it (UTF-16 units), from 1
fn col16(t: &[char], k: usize) -> i64 { t[..k].iter().map(|c| c.len_utf16() as i64).sum::<i64>() + 1 }

fn habits(file: &str, src: &[char]) -> Vec<Diagnostic> {
    const VAR: &str = "Quod declares locals with 'let', and 'let mut' for one that changes: 'let mut m = xs[0];', not 'var m := xs[0];'";
    const FOR: &str = "Quod has no 'for' loop: write 'let mut i = lo; while i < hi invariant lo <= i && i <= hi decreases hi - i { ...; i = i + 1; }'";
    let checks: Vec<(Box<dyn Fn(&[char], usize) -> Option<usize>>, &str)> = vec![
        (Box::new(bars), "the length of a sequence is written len(s), not |s|"),
        (Box::new(assign), "Quod uses '=' for assignment and 'let' for declarations, not ':='"),
        (Box::new(|t: &[char], i: usize| if i == 0 { ensures_return(t) } else { None }), "in an ensures, the returned value is 'result'"),
        (Box::new(quantifier), "quantifiers are written 'forall i in lo..hi: P', not 'forall i :: P'"),
        (Box::new(var_decl), VAR),
        (Box::new(for_loop), FOR),
        (Box::new(|t: &[char], i: usize| if i == 0 { other_fn(t) } else { None }), "every function is declared with 'fn'"),
        (Box::new(let_result), "'result' names the returned value, in ensures only: give the local another name, e.g. 'res'"),
        (Box::new(returns), "the result type follows '->': 'fn f(x: int) -> int', and the ensures call it 'result'"),
    ];
    let mut found: Vec<Diagnostic> = Vec::new();
    let add = |found: &mut Vec<Diagnostic>, line: i64, col: i64, len: i64, message: &str| {
        found.push(Diagnostic { file: file.to_string(), fn_name: String::new(), line, col, kind: "syntax".to_string(), status: "error".to_string(),
            severity: "error".to_string(), property: String::new(), pairs: Seq::new(), witness: false, evidence: String::new(), reason: String::new(),
            message: message.to_string(), end_line: line, end_col: col + len, form: 0 });
    };
    let mut depth = 0i64;
    let mut while_open = false;
    let text_all: String = src.iter().collect();
    for (k, raw) in text_all.replace("\r\n", "\n").split('\n').enumerate() {
        // the inside of a string or a character literal is text, not code: blanked, columns kept
        let mut b: Vec<char> = raw.chars().collect();
        let mut quote = ' ';
        let mut i = 0;
        while i < b.len() {
            let ch = b[i];
            if quote != ' ' {
                if ch == '\\' && i + 1 < b.len() { b[i] = ' '; b[i + 1] = ' '; i += 1; }
                else if ch == quote { quote = ' '; }
                else { b[i] = ' '; }
            } else if ch == '"' || ch == '\'' { quote = ch; }
            i += 1;
        }
        let t: Vec<char> = match (0..b.len().saturating_sub(1)).find(|&j| b[j] == '/' && b[j + 1] == '/') { Some(j) => b[..j].to_vec(), None => b };
        let line = k as i64 + 1;
        for (at, message) in &checks {
            for (s, e) in matches(&t, at) { add(&mut found, line, col16(&t, s), col16(&t, e) - col16(&t, s), message); }
        }
        let s = spaces(&t, 0);
        if let Some(word) = ["requires", "ensures", "decreases", "invariant", "loose"].iter().find(|w| keyword(&t, s, w).is_some() && (s == 0 || true)) {
            let wl = word.chars().count() as i64;
            if depth > 0 && !(*word == "invariant" || *word == "decreases") {
                add(&mut found, line, col16(&t, s), wl, "contract clauses go between the signature and the body, each without ';': 'fn f(x: int) -> int requires P ensures Q { ... }'");
            } else if depth > 0 && !while_open {
                add(&mut found, line, col16(&t, s), wl, "loop invariants go between 'while c' and the '{' of the loop, without ';'");
            }
            let mut end = t.len();
            while end > 0 && t[end - 1].is_whitespace() { end -= 1; }
            if end > 0 && t[end - 1] == ';' { add(&mut found, line, col16(&t, end) - 1, 1, "no ';' after a contract clause: write the next clause, or the body '{', directly"); }
        }
        if (0..t.len()).any(|i| keyword(&t, i, "while").is_some() || keyword(&t, i, "for").is_some()) { while_open = true; }
        for ch in &t {
            if *ch == '{' { depth += 1; while_open = false; }
            else if *ch == '}' { depth = std::cmp::max(0, depth - 1); }
        }
    }
    found.sort_by_key(|d| (d.line, d.col));
    found
}

/// Parser.syntaxDiagnostics: the syntax error that stopped the parser, followed by the habits found elsewhere in the file
pub fn syntax_diagnostics(first: Diagnostic, src: &[char]) -> Vec<Diagnostic> {
    // a string or a character that is not closed breaks the line scan too: the rest would be messages about clauses that are fine
    if first.message.contains("is not closed on its line") { return vec![first]; }
    let rest: Vec<Diagnostic> = habits(&first.file, src).into_iter().filter(|h| !(h.line == first.line && first.message.contains(&h.message))).collect();
    std::iter::once(first).chain(rest).collect()
}

/// The program parsed, its modules gathered and loaded (names qualified by module): what the check and quod seal start from
struct Gathered { root: super::tree::Program, mods: Map<Seq<char>, modules::Source>, stem: String, ld: modules::Loaded, texts: Texts }

fn gathered(src: &Sources) -> Result<Gathered, Vec<Diagnostic>> {
    let root_text = chars(&src.root_text);
    mark("start");
    let root = match parser::parse(&root_text) {
        parser::Outcome::Done { f0 } => f0,
        parser::Outcome::Rejected { f0, f1 } => return Err(syntax_diagnostics(plain_error(&src.root_path, &root_text, &f1, "parse", text(&f0), String::new()), &root_text)),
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
        return Err(ld.errors.iter().flat_map(|e| {
            let d = at(&text(&e.file), &e.start, text(&e.message), if e.syntax { "syntax" } else { "module" }, text(&e.fn_name));
            if !e.syntax { return vec![d]; }
            let t = texts.by_mod.values().find(|(p, _)| *p == d.file).map(|(_, t)| t.clone()).unwrap_or_else(|| texts.root.1.clone());
            syntax_diagnostics(d, &t)
        }).collect());
    }
    mark("load");
    Ok(Gathered { root, mods, stem, ld, texts })
}

pub fn verify_with(src: &Sources, z3: Shared, timeout: i64, require_contracts: bool, settings: &Settings) -> Report {
    let failed = |ds: Vec<Diagnostic>| Report { loaded: false, proved: 0, determined: 0, with_contract: 0, lemmas: 0, diags: ds, program: None,
        not_attempted: 0, from_cache: 0, failure: None, seal_note: None };
    let Gathered { root, mods, stem, mut ld, texts } = match gathered(src) { Ok(g) => g, Err(ds) => return failed(ds) };
    // an error of typing: placed in its file (by path, then by module, else the root)
    let at = |file_or_mod: &str, start: &Int, msg: String, kind: &str, fn_name: String| -> Diagnostic {
        let (file, t) = texts.by_mod.values().find(|(p, _)| p == file_or_mod)
            .or_else(|| texts.by_mod.get(file_or_mod))
            .unwrap_or(&texts.root);
        plain_error(file, t, start, kind, msg, fn_name)
    };
    // the sealed contracts first: a contract that was changed is refused before anything is typed or proved
    let sealing = match lock_of(settings.lock.as_deref(), &src.root_path) {
        Some(lock) => {
            let lock_text = std::fs::read_to_string(&lock).map(|t| t.trim_start_matches('\u{feff}').to_string()).unwrap_or_default();
            let entries = seal::parse_lock(&chars(&lock_text));
            let lock_dir = std::path::Path::new(&lock).parent().map(|d| d.to_path_buf()).unwrap_or_default();
            let (files, root_rel) = lock_files(&texts, &lock_dir, &src.root_path);
            let ex = seal::examine(&chars(&lock), &entries, &ld.program, &files, &root_rel);
            if !ex.errors.is_empty() {
                return failed(ex.errors.iter().map(|b| {
                    let file = lock_dir.join(text(&b.file)).to_string_lossy().into_owned();
                    let name = text(&b.fn_name);
                    let (line, col, end_line, end_col) = if text(&b.status) == "sealed-removed" { (1, 1, 1, 1) } else {
                        let t = &texts.of_fn(&name).1;
                        let (l, c) = linecol(t, &b.start);
                        let (el, ec) = linecol(t, &b.stop);
                        (l, c, el, ec)
                    };
                    Diagnostic { file, fn_name: name, line, col, kind: "contract".to_string(), status: text(&b.status), severity: "error".to_string(),
                        property: String::new(), pairs: Seq::new(), witness: false, evidence: String::new(), reason: String::new(), message: text(&b.message),
                        end_line, end_col, form: 1 }
                }).collect());
            }
            // a proposal is checked with the program: its refinement lemmas are proved with the rest, then taken out
            let lemmas: Vec<super::tree::FnDecl> = ex.proposals.iter().flat_map(|p| p.lemmas.iter().cloned()).collect();
            if !lemmas.is_empty() { ld.program.fns = ld.program.fns.iter().cloned().chain(lemmas.iter().cloned()).collect(); }
            let sealed: Set<String> = seal::sealed_names(&entries, &ld.program, &files, &root_rel).iter().map(|n| text(n)).collect();
            Some(Sealing { lock, entries, files, root_rel, proposals: ex.proposals.iter().cloned().collect(), sealed,
                lemmas: lemmas.iter().map(|l| text(&l.name)).collect() })
        }
        None => None,
    };
    let settle = |ds: Vec<Diagnostic>| -> Vec<Diagnostic> { match &sealing { Some(s) => annotate(&s.sealed, settle(s, &texts, ds)), None => ds } };
    let not_proved = |ds: Vec<Diagnostic>| -> Vec<Diagnostic> { settle(ds).into_iter().filter(|d| d.status != "sealed-proposal").collect() };
    let without_lemmas = |p: typed::TProgram| -> typed::TProgram {
        match &sealing { Some(s) if !s.lemmas.is_empty() => typed::TProgram { fns: p.fns.iter().filter(|f| !s.lemmas.contains(&text(&f.name))).cloned().collect(), ..p }, _ => p }
    };
    let c = typecheck::check_program(&ld.program);
    mark("type-check");
    if !c.errs.is_empty() {
        return failed(not_proved(c.errs.iter().map(|e| {
            let owner = text(&e.owner);
            let m = match owner.find('.') { Some(k) => owner[..k].to_string(), None => String::new() };
            at(&m, &e.start, text(&e.message), "type", text(&e.fn_name))
        }).collect()));
    }
    let prog = c.program;
    let whole = without_lemmas(prog.clone());
    let fns_list = prog.fns.clone();
    // Pipeline: ContractStyle.beforeProofs, then Capabilities.check
    let mut refused = style::before_proofs(&fns_list);
    refused.extend(capabilities::check(&prog.types, &fns_list).iter().cloned());
    if !refused.is_empty() { return failed(not_proved(refused.iter().map(|n| note(&texts, n)).collect())); }
    let note_of = |ds: &Vec<Diagnostic>| -> Option<String> { sealing.as_ref().map(|s| seal_note(s, &root, &mods, &src.root_path, &stem, ds)) };
    if settings.skip_proofs {
        STANDARD.with(|s| *s.borrow_mut() = texts.library.clone());
        let diags = settle(Vec::new());
        let seal_note = note_of(&diags);
        return Report { loaded: true, proved: 0, determined: 0, with_contract: 0, lemmas: 0, diags, program: Some(whole),
            not_attempted: 0, from_cache: 0, failure: None, seal_note };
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
    // z3 is needed from here only: a program that does not load or type-check is told without it
    if settings.z3_missing {
        let mut rep = failed(Vec::new());
        rep.failure = Some("z3 not found; put it next to quod, set QUOD_Z3, or pass --z3 PATH".to_string());
        return rep;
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
    r.clock = start_clock();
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
            if !["console", "files", "clock", "rand", "net", "process", "strings", "option"].contains(&m.as_str()) || !name.contains('.') {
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
    // under --require-contracts, a missing contract is an error (style.raised)
    ds.extend(style::diagnostics(&data, &fns_list).iter().filter(|n| of_only(n))
        .map(|n| note(&texts, &if require_contracts { style::raised(n) } else { n.clone() })));
    if require_contracts { ds.extend(style::required(&fns_list).iter().map(|n| note(&texts, n))); }
    ds.extend(style::review(&data, &fns_list).iter().filter(|n| of_only(n)).map(|n| note(&texts, n)));
    mark("style");
    // the refinement lemmas of the proposals are the compiler's: not counted
    let lemmas = fns_list.iter().filter(|f| f.is_lemma && !omitted.contains(&text(&f.name))
        && !sealing.as_ref().map_or(false, |s| s.lemmas.contains(&text(&f.name)))).count() as i64;
    let ds = settle(ds);
    let seal_note = note_of(&ds);
    let mut rep = Report { loaded: true, proved: r.proved + from_cache_total, determined: r.determined, with_contract: r.with_contract, lemmas, diags: ds,
        program: Some(whole), not_attempted: r.not_attempted, from_cache: from_cache_total, failure: None, seal_note };
    // what the summary needs to know of the standard library travels in the report
    STANDARD.with(|s| *s.borrow_mut() = texts.library.clone());
    rep
}

// ---------- sealed contracts (Seal.fs, the parts that are of the host: paths, the lock file, the diagnostics) ----------

/// A lock that applies to a program, and what the check found in it
struct Sealing { lock: String, entries: Seq<seal::Entry>, files: Map<Seq<char>, Seq<char>>, root_rel: Seq<char>,
    proposals: Vec<seal::Proposal>, sealed: Set<String>, lemmas: Set<String> }

/// Seal.lockPathOf: the lock that was named, or contracts.lock next to the program if there is one
pub fn lock_of(explicit: Option<&str>, file: &str) -> Option<String> {
    match explicit {
        Some(p) => Some(std::path::absolute(p).unwrap_or_else(|_| p.into()).to_string_lossy().into_owned()),
        None => {
            let next = std::path::absolute(file).ok()?.parent()?.join("contracts.lock");
            if next.is_file() { Some(next.to_string_lossy().into_owned()) } else { None }
        }
    }
}

/// Path.GetRelativePath, with `/`: a file as the lock names it, relative to the folder of the lock
pub fn relative_to(base: &std::path::Path, file: &str) -> String {
    use std::path::Component;
    let full = std::path::absolute(file).unwrap_or_else(|_| file.into());
    let parts = |p: &std::path::Path| -> Vec<String> { p.components().filter(|c| !matches!(c, Component::CurDir)).map(|c| c.as_os_str().to_string_lossy().into_owned()).collect() };
    let (a, b) = (parts(base), parts(&full));
    let same = |x: &String, y: &String| if cfg!(windows) { x.eq_ignore_ascii_case(y) } else { x == y };
    let common = a.iter().zip(b.iter()).take_while(|(x, y)| same(x, y)).count();
    if common == 0 { return full.to_string_lossy().replace('\\', "/"); }
    let mut out: Vec<String> = std::iter::repeat("..".to_string()).take(a.len() - common).collect();
    out.extend(b[common..].iter().cloned());
    if out.is_empty() { ".".to_string() } else { out.join("/") }
}

/// The files of the program as the lock names them: those of its own modules, and the file that was checked
fn lock_files(texts: &Texts, lock_dir: &std::path::Path, root_path: &str) -> (Map<Seq<char>, Seq<char>>, Seq<char>) {
    (texts.by_mod.iter().filter(|(_, (p, _))| !p.starts_with("stdlib/")).map(|(m, (p, _))| (chars(m), chars(&relative_to(lock_dir, p)))).collect(),
     chars(&relative_to(lock_dir, root_path)))
}

/// What `quod seal` writes: the entries of the lock after it, those it had, and the names that name no function
pub struct Sealed { pub entries: Vec<seal::Entry>, pub existing: Vec<seal::Entry>, pub missing: Vec<String>, pub text: String }

/// Seal.seal on a program: the lock `lock` (it may not exist yet) with the functions named sealed (all those with an ensures
/// that are not private, if none is named), and those removed taken out; Err: the program does not load
pub fn seal_lock(src: &Sources, lock: &str, named: &[String], removed: &[String]) -> Result<Sealed, Vec<Diagnostic>> {
    let g = gathered(src)?;
    let lock_text = std::fs::read_to_string(lock).map(|t| t.trim_start_matches('\u{feff}').to_string()).unwrap_or_default();
    let existing = seal::parse_lock(&chars(&lock_text));
    let lock_dir = std::path::Path::new(lock).parent().map(|d| d.to_path_buf()).unwrap_or_default();
    let (files, root_rel) = lock_files(&g.texts, &lock_dir, &src.root_path);
    let r = seal::seal(&existing, &g.ld.program, &files, &root_rel, &named.iter().map(|n| chars(n)).collect(), &removed.iter().map(|n| chars(n)).collect());
    Ok(Sealed { text: text(&seal::render(&r.entries)), entries: r.entries.iter().cloned().collect(), existing: existing.iter().cloned().collect(),
        missing: r.missing.iter().map(|m| text(m)).collect() })
}

/// Seal.settle: what the refinement lemmas found becomes an error of the function that proposes, in words about
/// the contracts (their warnings are dropped), and a proposal whose lemmas are proved gets a warning
fn settle(s: &Sealing, texts: &Texts, ds: Vec<Diagnostic>) -> Vec<Diagnostic> {
    if s.proposals.is_empty() { return ds; }
    const REFINEMENT: &str = "refinement of the sealed contract";
    let owner = |d: &Diagnostic| s.proposals.iter().find(|p| !d.fn_name.is_empty() && (text(&p.requires_lemma) == d.fn_name || text(&p.ensures_lemma) == d.fn_name));
    let number = |d: &Diagnostic| -> Option<usize> {
        let k = d.property.find("ensures #")?;
        let digits: String = d.property[k + 9..].chars().take_while(|c| c.is_ascii_digit()).collect();
        digits.parse().ok()
    };
    let mut out = Vec::new();
    for d in ds {
        match owner(&d) {
            Some(p) if d.severity == "error" => {
                let is_ensures = text(&p.ensures_lemma) == d.fn_name;
                let shown = d.evidence == "run" || d.evidence == "solver";
                let what = match number(&d) {
                    Some(k) if is_ensures && k >= 1 && k <= p.sealed_ensures.len() =>
                        format!("sealed ensures #{} (`{}`) does not follow from the proposed contract{}", k, text(&p.sealed_ensures[k - 1]),
                            if shown { ": the proposed contract accepts the result below, which the sealed one refuses" } else { "" }),
                    Some(k) if !is_ensures =>
                        format!("the proposed requires #{} does not follow from the sealed requires: a proposal may not ask more of the callers{}", k,
                            if shown { " (the sealed requires accept the arguments below)" } else { "" }),
                    _ => d.message.clone(),
                };
                let verdict = if d.status == "inconclusive" { "is not proved to refine" } else { "does not refine" };
                let name = text(&p.fn_name);
                out.push(Diagnostic { fn_name: name.clone(), property: REFINEMENT.to_string(),
                    pairs: d.pairs.iter().map(|(n, v)| (if n == "result__" { "result".to_string() } else { n.clone() }, v.clone())).collect(),
                    message: format!("the proposed contract of '{}' {} the sealed one: {}. A sealed contract is only made stronger: keep what it guarantees and add to it, or put it back as sealed (lock: {})",
                        name, verdict, what, s.lock),
                    ..d });
            }
            Some(_) => {}
            None => out.push(d),
        }
    }
    let failed: Set<String> = out.iter().filter(|d| d.property == REFINEMENT).map(|d| d.fn_name.clone()).collect();
    for p in &s.proposals {
        let name = text(&p.fn_name);
        if failed.contains(&name) { continue; }
        let (file, line, col, end_line, end_col) = match p.lemmas.first() {
            Some(l) => { let (f, a, b) = texts.place(&name, &l.start); let (c, d) = texts.end(&name, &l.stop); (f, a, b, c, d) }
            None => (texts.of_fn(&name).0.clone(), 1, 1, 1, 1),
        };
        out.push(Diagnostic { file, fn_name: name.clone(), line, col, kind: "contract".to_string(), status: "sealed-proposal".to_string(),
            severity: "warning".to_string(), property: String::new(), pairs: Seq::new(), witness: false, evidence: String::new(), reason: String::new(),
            message: format!("proposal: the contract of '{}' differs from the sealed one ({}), and it is proved to refine it: every caller keeps what the sealed contract guaranteed. It is not sealed yet: the person who holds the seal reads it, with its completeness verdict, and accepts it with `quod seal --accept` (lock: {})",
                name, p.changes.iter().map(|c| text(c)).collect::<Vec<_>>().join("; "), s.lock),
            end_line, end_col, form: 1 });
    }
    out
}

/// Seal.annotate: a sealed contract that does not determine its result is told that a stronger one is a proposal
fn annotate(sealed: &Set<String>, ds: Vec<Diagnostic>) -> Vec<Diagnostic> {
    ds.into_iter().map(|d| {
        if d.kind == "completeness" && d.severity == "error" && sealed.contains(&d.fn_name) {
            let message = format!("{}. This contract is sealed: a stronger one is written in its place, keeping the sealed clauses and adding to them, and it is checked as a proposal that a person accepts (a `loose` is a change of the contract too: the person reads it the same way)", d.message);
            Diagnostic { message, ..d }
        } else { d }
    }).collect()
}

/// Pipeline.sealNote: how many sealed contracts are unchanged, the proposals that wait for a seal, and where the lock is
/// (the program loaded again, without the lemmas)
fn seal_note(s: &Sealing, root: &super::tree::Program, mods: &Map<Seq<char>, modules::Source>, root_path: &str, stem: &str, ds: &[Diagnostic]) -> String {
    let ld = modules::load(&chars(root_path), &chars(stem), root, mods);
    let st = seal::sealed_state(&s.entries, &ld.program, &s.files, &s.root_rel);
    let mut proposals: Vec<String> = Vec::new();
    for d in ds { if d.status == "sealed-proposal" && !d.fn_name.is_empty() && !proposals.contains(&d.fn_name) { proposals.push(d.fn_name.clone()); } }
    if st.total == Int::from(0) { return format!("no sealed contract for this program in {}", s.lock); }
    format!("{} sealed contract(s) unchanged{} (lock: {})", st.unchanged,
        if proposals.is_empty() { String::new() } else { format!(", {} proposal(s) awaiting a seal ({})", proposals.len(), proposals.join(", ")) }, s.lock)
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
    let under = errors.iter().filter(|d| d.kind == "completeness" && d.status != "loose-accepts-all").count();
    // errors only, as Pipeline.summary counts them: a warning is shown on its own
    let loose_all = errors.iter().filter(|d| d.status == "loose-accepts-all").count();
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
