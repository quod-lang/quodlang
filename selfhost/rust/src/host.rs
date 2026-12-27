// The compiler written in Quod in a page: the exports of the WebAssembly module of the playground. The page writes the
// program in the buffer `input` gives, calls `check`, and reads the report in `output`; z3 is z3.wasm, through an import.
#![cfg(target_arch = "wasm32")]
use super::quod::quod_rt::{Int, Map, Seq};
use super::{check, clock, files, option, process, report};
use std::cell::RefCell;
use std::rc::Rc;

fn chars(s: &str) -> Seq<char> { s.chars().collect() }
fn text(v: &[char]) -> String { v.iter().collect() }

static mut BUF: Vec<u8> = Vec::new();
static mut REPLY: Vec<u8> = Vec::new();
static mut OUTPUT: Vec<u8> = Vec::new();

#[link(wasm_import_module = "quod")]
extern "C" {
    /// z3_eval(id, commands) of z3.wasm: the page reads the commands here, puts z3's answer in the
    /// buffer `reply` returns, and gives its length.
    fn z3_eval(id: u32, ptr: *const u8, len: usize) -> usize;
    /// z3_reset(id) of z3.wasm: a new context for the session.
    fn z3_reset(id: u32);
}

/// z3.wasm as a program in a dialogue: what is written is evaluated at once, its answer read line by line.
struct Page { id: usize, taken: Rc<RefCell<std::collections::BTreeSet<usize>>>, lines: std::collections::VecDeque<String> }

impl process::Session for Page {
    fn write(&mut self, text: &str) {
        let out = unsafe { let n = z3_eval(self.id as u32, text.as_ptr(), text.len()); String::from_utf8_lossy(&REPLY[..n]).into_owned() };
        self.lines.extend(out.lines().map(|l| l.to_string()));
    }
    fn read_line(&mut self, _ms: u64) -> Option<String> { self.lines.pop_front() }
    fn stop(&mut self) -> i64 {
        unsafe { z3_reset(self.id as u32) }
        self.taken.borrow_mut().remove(&self.id);
        0
    }
}

fn programs() -> process::Process {
    let taken: Rc<RefCell<std::collections::BTreeSet<usize>>> = Default::default();
    process::Process::new(&[("z3", "z3")]).with_start(Rc::new(move |_: &str, _: &[String]| {
        let id = (0..).find(|k| !taken.borrow().contains(k)).unwrap();
        taken.borrow_mut().insert(id);
        Some(Box::new(Page { id, taken: taken.clone(), lines: Default::default() }) as Box<dyn process::Session>)
    }))
}

#[no_mangle]
pub extern "C" fn input(n: usize) -> *mut u8 { unsafe { BUF = vec![0u8; n]; BUF.as_mut_ptr() } }

#[no_mangle]
pub extern "C" fn reply(n: usize) -> *mut u8 { unsafe { REPLY = vec![0u8; n]; REPLY.as_mut_ptr() } }

/// The bundle: "\u{1}"-separated fields, the text of the program, then pairs (key, text) where key is "local/<name>" or
/// "lib/<name>", the modules that it can import. The report is in output/output_len. The result: 0 verified, 1 rejected.
#[no_mangle]
pub extern "C" fn check(timeout_ms: i64) -> i32 {
    std::panic::set_hook(Box::new(|info| unsafe { OUTPUT = format!("PANIC {}", info).into_bytes(); }));
    let bundle = unsafe { String::from_utf8_lossy(&BUF).into_owned() };
    let fields: Vec<&str> = bundle.split('\u{1}').collect();
    let mut local = Map::new();
    let mut library = Map::new();
    for c in fields[1..].chunks(2) {
        if c.len() < 2 { continue; }
        if let Some(n) = c[0].strip_prefix("local/") { local.insert(chars(n), (chars(&format!("{}.quod", n)), chars(c[1]))); }
        if let Some(n) = c[0].strip_prefix("lib/") { library.insert(chars(n), chars(c[1])); }
    }
    let src = check::Sources { path: chars("main.quod"), text: chars(fields[0]), local, library };
    let settings = check::Settings { timeout: Int::from(timeout_ms), budget: Int::from(0), require_contracts: false, only: option::Option__string::None,
        cache: option::Option__string::None, version: Seq::new(), windows: false, skip_proofs: false, skip_runs: false, z3_missing: false, lock: option::Option__check__Lock::None };
    // WebAssembly has no clock: no time passes there, so no budget
    let still = clock::Clock::with(Rc::new(|| 0), Rc::new(|| 0));
    let r = check::whole(&programs(), &still, &files::Files::unrooted(), &src, &settings).3;
    let shown = report::shown(&r.report.diags, &Int::from(0));
    let mut out: String = shown.iter().filter(|d| text(&d.severity) != "info").map(|d| text(&report::text(d)) + "\n").collect();
    out += &if r.loaded { text(&report::verdict(&r.report)) } else { "rejected: the program does not load or type-check".to_string() };
    unsafe { OUTPUT = (out + "\n").into_bytes(); }
    if r.loaded && report::verified(&r.report.diags) { 0 } else { 1 }
}

#[no_mangle]
pub extern "C" fn output() -> *const u8 { unsafe { OUTPUT.as_ptr() } }

#[no_mangle]
pub extern "C" fn output_len() -> usize { unsafe { OUTPUT.len() } }
