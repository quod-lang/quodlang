// The host of a check: the sequence is in selfhost/check.quod, and here is what it is given. z3 is behind one function
// of text (Z3::eval): natively a process, in a page z3.wasm through an import. The files are read by the caller, the
// paths made absolute here; between two tasks, the progress is told and a cancelled call is stopped.
use std::cell::RefCell;
use super::quod::quod_rt::{Seq, Set};
use std::rc::Rc;
use super::{check, clock, files, json, option, process, report, seal, typed};
use super::quod::quod_rt::Int;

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
pub fn text(v: &[char]) -> String { v.iter().collect() }
fn some(s: Option<&String>) -> option::Option__string {
    match s { Some(x) => option::Option__string::Some { f0: chars(x) }, None => option::Option__string::None }
}

/// z3 as text: the commands sent to session `id`, and what z3 printed for them.
pub trait Z3 {
    fn eval(&mut self, id: usize, commands: &str) -> String;
    /// A new z3 for the session `id`: one that its limit stopped is not asked anything again.
    fn fresh(&mut self, _id: usize) {}
}

pub type Shared = Rc<RefCell<dyn Z3>>;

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

// ---------- what is checked, and how ----------

/// The program: its root file, and where its imports are looked for (its directory first, then the standard library).
pub struct Sources {
    pub root_path: String,
    pub root_text: String,
    pub local: std::collections::BTreeMap<String, (String, String)>,   // module -> (path, text)
    pub library: std::collections::BTreeMap<String, String>,           // module -> text
}

pub use check::Checked as Report;
pub use report::Diagnostic;

/// The time budget of the whole check in seconds (0: none), the one function to prove (--function), the folder of the proof cache.
#[derive(Default)]
pub struct Settings { pub budget: i64, pub only: Option<String>, pub cache: Option<String>, pub version: String,
    /// build without proving (--skip-proofs): loaded and type-checked only
    pub skip_proofs: bool,
    /// told before and after each function checked (quod mcp: MCP progress)
    pub progress: Option<Rc<dyn Fn(&check::Progress)>>,
    /// set from another thread to stop (quod mcp: notifications/cancelled); what is left is not attempted
    pub cancel: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,
    /// the lock of the sealed contracts (--lock); by default contracts.lock next to the program, if there is one
    pub lock: Option<String>,
    /// no z3 was found: said when the proofs start
    pub z3_missing: bool }

fn sources(src: &Sources) -> check::Sources {
    check::Sources { path: chars(&src.root_path), text: chars(&src.root_text),
        local: src.local.iter().map(|(m, (p, t))| (chars(m), (chars(p), chars(t)))).collect(),
        library: src.library.iter().map(|(m, t)| (chars(m), chars(t))).collect() }
}

pub fn verify(src: &Sources, z3: Shared, timeout: i64, require_contracts: bool) -> Report {
    verify_with(src, z3, timeout, require_contracts, &Settings::default())
}

pub fn verify_with(src: &Sources, z3: Shared, timeout: i64, require_contracts: bool, settings: &Settings) -> Report {
    mark("start");
    let lock = match lock_of(settings.lock.as_deref(), &src.root_path) {
        Some(l) => option::Option__check__Lock::Some { f0: lock_for(src, &l) },
        None => option::Option__check__Lock::None,
    };
    let asked = check::Settings { timeout: Int::from(timeout), budget: Int::from(settings.budget), require_contracts, only: some(settings.only.as_ref()),
        cache: some(settings.cache.as_ref()), version: chars(&settings.version), windows: cfg!(windows), skip_proofs: settings.skip_proofs,
        z3_missing: settings.z3_missing, lock };
    let base = match check::opened(&sources(src), &asked) {
        check::Opened::Over { f0 } => return f0,
        check::Opened::Open { f0 } => f0,
    };
    mark("load");
    let stopped = || settings.cancel.as_ref().map_or(false, |c| c.load(std::sync::atomic::Ordering::Relaxed));
    // a call that was cancelled is told nothing more
    let tell = |p: option::Option__check__Progress| if let (Some(say), option::Option__check__Progress::Some { f0 }, false) = (&settings.progress, p, stopped()) { say(&f0) };
    let disk = files::Files::unrooted();
    let mut p = programs(z3);
    let (mut c, _, mut job) = check::begin(&host_clock(), &disk, &base);
    while !check::is_done(&job) {
        tell(check::before(&job));
        (p, c, job) = check::step(&p, &c, &job, stopped());
        tell(check::after(&job));
        mark(&match check::after(&job) { option::Option__check__Progress::Some { f0 } => text(&f0.what), _ => "what z3 must know".to_string() });
    }
    check::finish(&disk, &job).1
}

// ---------- sealed contracts: the lock file and the paths in it ----------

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

/// The lock `lock` (it may not exist yet), as the check of this program reads it
fn lock_for(src: &Sources, lock: &str) -> check::Lock {
    let folder = std::path::Path::new(lock).parent().map(|d| d.to_path_buf()).unwrap_or_default();
    let written = std::fs::read_to_string(lock).map(|t| t.trim_start_matches('\u{feff}').to_string()).unwrap_or_default();
    check::Lock { path: chars(lock), text: chars(&written), folder: chars(&folder.join("").to_string_lossy()),
        files: src.local.iter().filter(|(_, (p, _))| !p.starts_with("stdlib/")).map(|(m, (p, _))| (chars(m), chars(&relative_to(&folder, p)))).collect(),
        root: chars(&relative_to(&folder, &src.root_path)) }
}

/// What `quod seal` writes: the entries of the lock after it, those it had, and the names that name no function
pub struct Sealed { pub entries: Seq<seal::Entry>, pub existing: Seq<seal::Entry>, pub missing: Vec<String>, pub text: String }

/// The lock `lock` with the functions named sealed (all those with an ensures that are not private, if none is named),
/// and those removed taken out; Err: the program does not load
pub fn seal_lock(src: &Sources, lock: &str, named: &[String], removed: &[String]) -> Result<Sealed, Seq<Diagnostic>> {
    let names = |xs: &[String]| -> Seq<Seq<char>> { xs.iter().map(|n| chars(n)).collect() };
    match check::seal_program(&sources(src), &lock_for(src, lock), &names(named), &names(removed)) {
        check::Sealed::NotLoaded { f0 } => Err(f0),
        check::Sealed::Wrote { f0, f1, f2, f3 } => Ok(Sealed { entries: f0, existing: f1, missing: f2.iter().map(|m| text(m)).collect(), text: text(&f3) }),
    }
}

// ---------- what is said of a check (selfhost/report.quod) ----------

fn is(s: &Seq<char>, word: &str) -> bool { s.iter().copied().eq(word.chars()) }
pub fn is_error(d: &Diagnostic) -> bool { is(&d.severity, "error") }
pub fn is_status(d: &Diagnostic, status: &str) -> bool { is(&d.status, status) }
pub fn is_kind(d: &Diagnostic, kind: &str) -> bool { is(&d.kind, kind) }
pub fn diags(r: &Report) -> &Seq<Diagnostic> { &r.report.diags }
pub fn has_error(r: &Report) -> bool { diags(r).iter().any(is_error) }
pub fn not_attempted(r: &Report) -> i64 { r.report.not_attempted.to_i64() }
/// The diagnostics to write: not the notes, which are in the summary, nor what is only a warning on the standard library
pub fn shown(ds: &Seq<Diagnostic>) -> Seq<Diagnostic> {
    report::shown(ds, &Int::from(0)).iter().filter(|d| !is(&d.severity, "info")).cloned().collect()
}
/// The typed program, when it loads
pub fn program(r: &Report) -> Option<&typed::TProgram> {
    match &r.program { option::Option__typed__TProgram::Some { f0 } => Some(f0), _ => None }
}
/// Why the check could not be made (an unknown --function, no z3)
pub fn failure(r: &Report) -> Option<String> {
    match &r.failure { option::Option__string::Some { f0 } => Some(text(f0)), _ => None }
}

/// The summary line followed by what it says of the seal, if a lock applies
pub fn with_seal_note(r: &Report, line: &str) -> String { text(&report::noted(&chars(line), &r.seal_note)) }
/// The diagnostics shown, as an indented JSON array (--json)
pub fn diags_json(ds: &Seq<Diagnostic>) -> String {
    let nl = if cfg!(windows) { "\r\n" } else { "\n" };
    text(&json::pretty(&report::shown_json(ds), &chars(nl))) + nl
}
/// The format MSBuild reads, one line with a code (QUOD0001...)
pub fn build_text_of_diag(d: &Diagnostic) -> String { text(&report::build_text(d)) }
pub fn text_of_diag(d: &Diagnostic) -> String { text(&report::text(d)) }
/// The counts, then the styles of the contracts and what to review.
pub fn summary(r: &Report) -> String { text(&report::summary(&r.report)) }

/// The whole of a check, as lines (the page)
pub fn check_text(r: &Report) -> String {
    let mut out: String = shown(diags(r)).iter().map(|d| text_of_diag(d) + "\n").collect();
    out += &if r.loaded { text(&report::verdict(&r.report)) } else { "rejected: the program does not load or type-check".to_string() };
    out + "\n"
}
