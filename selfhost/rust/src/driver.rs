// The verification of a program by the compiler in Quod, built to Rust: what selfquod.py does for
// `check`, line by line (Session, counterexample, Run, verify, summary), with z3 behind one function
// of text (Z3::eval). Natively z3 is a process; in a page, z3.wasm through an import.
use std::cell::RefCell;
use super::quod::quod_rt::{Seq, Map, Set};
use std::rc::Rc;
use super::{cache, capabilities, clock, concrete, json, modules, option, parser, process, prove, report, seal, smt, store, style, typecheck, typed};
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
    /// A new z3 for the session `id`: one that its limit stopped is not asked anything again.
    fn fresh(&mut self, _id: usize) {}
}

pub type Shared = Rc<RefCell<dyn Z3>>;

// ---------- the proofs (selfhost/prove.quod, over solver.quod) ----------

/// A z3 of the host, as a program in a dialogue: what is written is evaluated at once, its answer read line by line.
struct Wire { z3: Shared, id: usize, taken: Rc<RefCell<Set<usize>>>, lines: std::collections::VecDeque<String> }

impl process::Session for Wire {
    fn write(&mut self, text: &str) {
        let out = self.z3.borrow_mut().eval(self.id, text);
        self.lines.extend(out.lines().map(|l| l.to_string()));
    }
    fn read_line(&mut self, _ms: u64) -> Option<String> { self.lines.pop_front() }
    fn stop(&mut self) -> i64 {
        self.z3.borrow_mut().fresh(self.id);
        self.taken.borrow_mut().remove(&self.id);
        0
    }
}

fn programs(z3: Shared) -> process::Process {
    let taken: Rc<RefCell<Set<usize>>> = Rc::new(RefCell::new(Set::new()));
    process::Process::new(&[("z3", "z3")]).with_start(Rc::new(move |_: &str, _: &[String]| {
        let id = (0..).find(|k| !taken.borrow().contains(k)).unwrap();
        taken.borrow_mut().insert(id);
        Some(Box::new(Wire { z3: z3.clone(), id, taken: taken.clone(), lines: Default::default() }) as Box<dyn process::Session>)
    }))
}

/// WebAssembly has no clock: no time passes there, so no budget.
fn host_clock() -> clock::Clock {
    if cfg!(target_arch = "wasm32") { clock::Clock::with(Rc::new(|| 0), Rc::new(|| 0)) } else { clock::Clock::new() }
}

/// The state of prove.quod, with the capabilities it goes through.
pub struct Run {
    p: process::Process,
    c: clock::Clock,
    r: prove::Run,
    pub determined: i64,
    pub with_contract: i64,
    /// stopped from outside (quod mcp): as if the budget were used up
    pub cancel: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,
}

impl Run {
    pub fn new(shared: Shared, data: Map<Seq<char>, typed::Data>, fns: Map<Seq<char>, typed::TFn>, timeout: i64, budget: i64) -> Run {
        let (c, r) = prove::start(&host_clock(), &data, &fns, &int(timeout), &int(budget));
        Run { p: programs(shared), c, r, determined: 0, with_contract: 0, cancel: None }
    }
    pub fn proved(&self) -> i64 { self.r.proved.to_i64() }
    pub fn not_attempted(&self) -> i64 { self.r.not_attempted.to_i64() }
    pub fn diags(&self) -> &Seq<smt::Diag> { &self.r.diags }
    pub fn over_budget(&self) -> bool {
        prove::over_budget(&self.c, &self.r).1 || self.cancel.as_ref().map_or(false, |c| c.load(std::sync::atomic::Ordering::Relaxed))
    }
    pub fn report_skipped(&mut self, f: &typed::TFn) { self.r = prove::report_skipped(&self.r, f); }
    pub fn completeness_skipped(&mut self, f: &typed::TFn) { self.r = prove::completeness_skipped(&self.r, f); }
    pub fn drain(&mut self, v: &smt::V) { self.r = prove::drain(&self.p, &self.c, &self.r, v).2; }
    pub fn runs(&mut self, ps: &smt::Ps, f: &typed::TFn, consts: &Seq<Int>, source: &Seq<char>) -> smt::Ps {
        let (_, _, r, ps) = prove::runs(&self.p, &self.c, &self.r, ps, f, consts, source);
        self.r = r;
        ps
    }
    pub fn completeness(&mut self, cx: &smt::Ctx, v: &smt::V, f: &typed::TFn) -> (smt::V, bool) {
        let (_, _, r, v, whole) = prove::completeness(&self.p, &self.c, &self.r, cx, v, f);
        self.r = r;
        (v, whole)
    }
    pub fn pinned(&mut self, cx: &smt::Ctx, v: &smt::V, f: &typed::TFn) -> smt::V {
        let (_, _, r, v) = prove::pinned(&self.p, &self.c, &self.r, cx, v, f);
        self.r = r;
        v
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
    let written: Set<Seq<char>> = ld.program.fns.iter().filter(|f| f.generics.is_empty()).map(|f| f.name.clone()).collect();
    let names: Seq<Seq<char>> = fns_list.iter().filter(|f| written.contains(&f.name)).map(|f| f.name.clone()).collect();
    let with_text: Seq<Seq<char>> = texts.by_mod.keys().map(|m| chars(m)).collect();
    let by_module: Vec<(String, Vec<String>)> = cache::by_module(&names, &with_text).iter().map(|(m, fs)| (text(m), fs.iter().map(|f| text(f)).collect())).collect();
    // the entries of the cache, and those that are there (selfhost/store.quod)
    let disk = super::files::Files::unrooted();
    let in_order: Seq<Seq<char>> = by_module.iter().map(|(m, _)| chars(m)).collect();
    let (entry_of, from_cache): (Map<Seq<char>, Seq<char>>, Vec<(String, i64)>) = match (&settings.cache, &settings.only) {
        (Some(dir), None) => {
            let sources: Seq<store::Source> = mods.iter().filter_map(|(m, s)| {
                let (path, t) = texts.by_mod.get(&text(m))?;
                Some(store::Source { name: m.clone(), local: s.local, path: chars(path), text: t.clone(), imports: s.program.imports.iter().map(|i| i.name.clone()).collect() })
            }).collect();
            let (_, entry_of) = store::entries(&disk, &sources, &chars(&src.root_path), cfg!(windows), &in_order, &chars(&settings.version), require_contracts);
            let (_, found) = store::recall(&disk, &chars(dir), &in_order, &entry_of, &int(0), &Seq::new());
            (entry_of, found.iter().map(|(m, n)| (text(m), n.to_string().parse().unwrap_or(0))).collect())
        }
        _ => (Map::new(), Vec::new()),
    };
    let cached: Set<String> = by_module.iter().filter(|(m, _)| from_cache.iter().any(|(x, _)| x == m)).flat_map(|(_, fs)| fs.iter().cloned()).collect();
    let skip = |f: &typed::TFn| { let n = text(&f.name); cached.contains(&n) || omitted.contains(&n) };
    let mut proved_by: Map<String, i64> = Map::new();
    // run_program
    let mut r = Run::new(z3, data.clone(), fns, timeout, settings.budget * 1000);
    r.cancel = settings.cancel.clone();
    let b = smt::begin(&data, &fns_list);
    mark("smt.begin");
    let cx = b.cx;
    let mut v = b.v;
    r.drain(&v);
    for f in &fns_list {
        if smt::terminating(f) && !skip(f) {
            let before = r.proved();
            let ps = smt::head(&cx, &v, f); r.drain(&ps.v);
            mark(&format!("head {}", text(&f.name)));
            let ran = if r.over_budget() { ps.clone() } else { r.runs(&ps, f, &consts, &source_of(f)) };
            mark(&format!("runs {}", text(&f.name)));
            v = smt::termination_from(&cx, &ran, f); r.drain(&v);
            r.report_skipped(f);
            *proved_by.entry(text(&f.name)).or_insert(0) += r.proved() - before;
            mark(&format!("termination {}", text(&f.name)));
        }
    }
    v = smt::recursive_defs(&cx, &v, &fns_list, &int(0)); r.drain(&v);
    mark("recursive_defs");
    let total = fns_list.iter().filter(|f| !skip(f)).count() as i64
        + fns_list.iter().filter(|f| !f.post.is_empty() && !f.is_lemma && !omitted.contains(&text(&f.name)) && !skip(f)).count() as i64;
    let mut step = 0i64;
    let tell = |d: f64, what: String| if let Some(p) = &settings.progress { p(d, total, &what); };
    for f in &fns_list {
        if skip(f) { continue; }
        tell(step as f64 + 0.5, format!("checking the obligations of {}", text(&f.name)));
        let before = r.proved();
        let ps = smt::head(&cx, &v, f); r.drain(&ps.v);
        mark(&format!("head {}", text(&f.name)));
        let ran = if r.over_budget() { ps.clone() } else { r.runs(&ps, f, &consts, &source_of(f)) };
        mark(&format!("runs {}", text(&f.name)));
        v = smt::function_from(&cx, &ran, f, &int(timeout)); r.drain(&v);
        r.report_skipped(f);
        *proved_by.entry(text(&f.name)).or_insert(0) += r.proved() - before;
        mark(&format!("function {}", text(&f.name)));
        step += 1;
        tell(step as f64, format!("checked the obligations of {}", text(&f.name)));
    }
    for f in &fns_list {
        if !f.post.is_empty() && !f.is_lemma && !omitted.contains(&text(&f.name)) {
            let det = if cached.contains(&text(&f.name)) { true }
                else if r.over_budget() { r.completeness_skipped(f); false }
                else {
                    let before = r.proved();
                    tell(step as f64 + 0.5, format!("checking the completeness of {}", text(&f.name)));
                    let (v2, det) = r.completeness(&cx, &v, f);
                    step += 1;
                    tell(step as f64, format!("checked the completeness of {}", text(&f.name)));
                    mark(&format!("completeness {}", text(&f.name)));
                    v = v2;
                    *proved_by.entry(text(&f.name)).or_insert(0) += r.proved() - before;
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
    if let (Some(dir), None, 0) = (&settings.cache, &settings.only, r.not_attempted()) {
        let spoken: Set<String> = r.diags().iter().map(|d| text(&d.fn_name)).collect();
        let done: Seq<(Seq<char>, Int)> = by_module.iter()
            .filter(|(m, fs)| !from_cache.iter().any(|(x, _)| x == m) && !fs.iter().any(|f| spoken.contains(f)))
            .map(|(m, fs)| (chars(m), int(fs.iter().map(|f| proved_by.get(f).cloned().unwrap_or(0)).sum()))).collect();
        store::keep(&disk, &chars(dir), &done, &entry_of, &int(0));
    }
    // the diagnostics, as selfquod.py lists them
    let mut ds: Vec<Diagnostic> = Vec::new();
    for d in r.diags() {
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
    let mut rep = Report { loaded: true, proved: r.proved() + from_cache_total, determined: r.determined, with_contract: r.with_contract, lemmas, diags: ds,
        program: Some(whole), not_attempted: r.not_attempted(), from_cache: from_cache_total, failure: None, seal_note };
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

// ---------- what is said of a check (selfhost/report.quod) ----------

pub fn said(d: &Diagnostic) -> report::Diagnostic {
    report::Diagnostic { file: chars(&d.file), fn_name: chars(&d.fn_name), line: int(d.line), col: int(d.col), kind: chars(&d.kind), status: chars(&d.status),
        severity: chars(&d.severity), property_text: chars(&d.property), pairs: d.pairs.iter().map(|(n, v)| (chars(n), chars(v))).collect(), witness: d.witness,
        reason: chars(&d.reason), message: chars(&d.message), evidence: chars(&d.evidence),
        end_line: int(d.end_line), end_col: int(d.end_col), early: d.form == 0 }
}

pub fn reported(r: &Report) -> report::Report {
    report::Report { diags: r.diags.iter().map(said).collect(), proved: int(r.proved), determined: int(r.determined), with_contract: int(r.with_contract),
        lemmas: int(r.lemmas), not_attempted: int(r.not_attempted), from_cache: int(r.from_cache),
        library: STANDARD.with(|s| s.borrow().iter().map(|m| chars(m)).collect()) }
}

pub fn seal_of(r: &Report) -> option::Option__string {
    match &r.seal_note { Some(n) => option::Option__string::Some { f0: chars(n) }, None => option::Option__string::None }
}
/// The summary line followed by what it says of the seal, if a lock applies
pub fn with_seal_note(r: &Report, line: &str) -> String { text(&report::noted(&chars(line), &seal_of(r))) }
/// The diagnostics shown, as an indented JSON array (--json)
pub fn diags_json(ds: &[Diagnostic]) -> String {
    let nl = if cfg!(windows) { "\r\n" } else { "\n" };
    text(&json::pretty(&report::shown_json(&ds.iter().map(said).collect()), &chars(nl))) + nl
}
/// Diagnostics.toBuildText: the format MSBuild reads, one line with a code (QUOD0001...)
pub fn build_text_of_diag(d: &Diagnostic) -> String { text(&report::build_text(&said(d))) }
pub fn text_of_diag(d: &Diagnostic) -> String { text(&report::text(&said(d))) }
/// Pipeline.summary: the counts, then the styles of the contracts and what to review.
pub fn summary(r: &Report) -> String { text(&report::summary(&reported(r))) }

/// What `selfquod.py check` prints (stderr, then stdout), as lines.
pub fn check_text(r: &Report) -> String {
    let mut out = String::new();
    for d in r.diags.iter().filter(|d| d.severity == "error" || !d.file.starts_with("stdlib/")) {
        if d.severity != "info" { out += &text_of_diag(d); out.push('\n'); }
    }
    if !r.loaded { out += "rejected: the program does not load or type-check\n"; return out; }
    out + &text(&report::verdict(&reported(r))) + "\n"
}
