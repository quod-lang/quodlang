// The host of a check: the sequence is in selfhost/check.quod, and here is what it is given. z3 is behind one function
// of text (Z3::eval): natively a process, in a page z3.wasm through an import. Between two tasks, the progress is told
// and a cancelled call is stopped.
use std::cell::RefCell;
use super::quod::quod_rt::{Seq, Set};
use std::rc::Rc;
use super::{check, clock, files, option, process, report, typed};
use super::quod::quod_rt::Int;

pub fn chars(s: &str) -> Seq<char> { s.chars().collect() }
pub fn text(v: &[char]) -> String { v.iter().collect() }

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

/// The programs that the compiler runs: z3, and curl for the requests of `quod run`
pub fn programs(z3: Shared) -> process::Process {
    let taken: Rc<RefCell<Set<usize>>> = Rc::new(RefCell::new(Set::new()));
    process::Process::new(&[("z3", "z3"), ("curl", "curl")]).with_start(Rc::new(move |_: &str, _: &[String]| {
        let id = (0..).find(|k| !taken.borrow().contains(k)).unwrap();
        taken.borrow_mut().insert(id);
        Some(Box::new(Wire { z3: z3.clone(), id, taken: taken.clone(), lines: Default::default() }) as Box<dyn process::Session>)
    }))
}

/// WebAssembly has no clock: no time passes there, so no budget.
fn host_clock() -> clock::Clock {
    if cfg!(target_arch = "wasm32") { clock::Clock::with(Rc::new(|| 0), Rc::new(|| 0)) } else { clock::Clock::new() }
}

// ---------- a check, told and stopped ----------

pub use check::Checked as Report;
pub use report::Diagnostic;

/// What a check may be told from outside, between two tasks (quod mcp)
#[derive(Default)]
pub struct Call {
    /// told before and after each function checked (MCP progress)
    pub progress: Option<Rc<dyn Fn(&check::Progress)>>,
    /// set from another thread to stop (notifications/cancelled); what is left is not attempted
    pub cancel: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,
}

pub fn verify(src: &check::Sources, settings: &check::Settings, z3: Shared, call: &Call) -> Report {
    let base = match check::opened(src, settings) {
        check::Opened::Over { f0 } => return f0,
        check::Opened::Open { f0 } => f0,
    };
    let stopped = || call.cancel.as_ref().map_or(false, |c| c.load(std::sync::atomic::Ordering::Relaxed));
    // a call that was cancelled is told nothing more
    let tell = |p: option::Option__check__Progress| if let (Some(say), option::Option__check__Progress::Some { f0 }, false) = (&call.progress, p, stopped()) { say(&f0) };
    let disk = files::Files::unrooted();
    let mut p = programs(z3);
    let (mut c, _, mut job) = check::begin(&host_clock(), &disk, &base);
    while !check::is_done(&job) {
        tell(check::before(&job));
        (p, c, job) = check::step(&p, &c, &job, stopped());
        tell(check::after(&job));
    }
    check::finish(&disk, &job).1
}

// ---------- what is said of it (selfhost/report.quod) ----------

pub fn diags(r: &Report) -> &Seq<Diagnostic> { &r.report.diags }
/// The typed program, when it loads
pub fn program(r: &Report) -> Option<&typed::TProgram> {
    match &r.program { option::Option__typed__TProgram::Some { f0 } => Some(f0), _ => None }
}

/// The whole of a check, as lines (the page)
pub fn check_text(r: &Report) -> String {
    let shown = report::shown(diags(r), &Int::from(0));
    let mut out: String = shown.iter().filter(|d| text(&d.severity) != "info").map(|d| text(&report::text(d)) + "\n").collect();
    out += &if r.loaded { text(&report::verdict(&r.report)) } else { "rejected: the program does not load or type-check".to_string() };
    out + "\n"
}
