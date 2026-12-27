// The compiler written in Quod in a page: the exports of the WebAssembly module of the playground. The page writes the
// program in the buffer `input` gives, calls `check`, and reads the report in `output`; z3 is z3.wasm, through an import.
#![cfg(target_arch = "wasm32")]
use super::quod::quod_rt::{Int, Map, Seq};
use super::{check, cli, clock, command, diff, files, json, option, paths, process, report, running};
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

/// The sessions that hold a context of z3.wasm (z3_text.c has two), the one used last at the end; and the count of sessions.
#[derive(Default)]
struct Contexts { held: Vec<(usize, usize)>, count: usize }
const CONTEXTS: usize = 2;

/// z3.wasm as a program in a dialogue: what is written is evaluated at once, its answer read line by line. There can be
/// more sessions than contexts: the one used least recently then gives its context up, and evaluates again all that it was
/// told if it is used once more.
struct Page { me: usize, contexts: Rc<RefCell<Contexts>>, told: String, lines: std::collections::VecDeque<String> }

fn evaluated(id: usize, text: &str) -> String {
    unsafe { let n = z3_eval(id as u32, text.as_ptr(), text.len()); String::from_utf8_lossy(&REPLY[..n]).into_owned() }
}

impl Page {
    /// The context of this session, in the state that it left it.
    fn context(&mut self) -> usize {
        let mut c = self.contexts.borrow_mut();
        if let Some(k) = c.held.iter().position(|(who, _)| *who == self.me) {
            let mine = c.held.remove(k);
            c.held.push(mine);
            return mine.1;
        }
        let id = (0..CONTEXTS).find(|id| c.held.iter().all(|(_, used)| used != id)).unwrap_or_else(|| c.held.remove(0).1);
        c.held.push((self.me, id));
        unsafe { z3_reset(id as u32) }
        if !self.told.is_empty() { evaluated(id, &self.told); }
        id
    }
}

impl process::Session for Page {
    fn write(&mut self, text: &str) {
        let id = self.context();
        self.lines.extend(evaluated(id, text).lines().map(|l| l.to_string()));
        self.told.push_str(text);
    }
    fn read_line(&mut self, _ms: u64) -> Option<String> { self.lines.pop_front() }
    fn stop(&mut self) -> i64 {
        self.contexts.borrow_mut().held.retain(|(who, _)| *who != self.me);
        0
    }
}

impl Drop for Page {
    fn drop(&mut self) { process::Session::stop(self); }
}

fn programs() -> process::Process {
    let contexts: Rc<RefCell<Contexts>> = Default::default();
    process::Process::new(&[("z3", "z3")]).with_start(Rc::new(move |_: &str, _: &[String]| {
        contexts.borrow_mut().count += 1;
        let me = contexts.borrow().count;
        Some(Box::new(Page { me, contexts: contexts.clone(), told: String::new(), lines: Default::default() }) as Box<dyn process::Session>)
    }))
}

#[no_mangle]
pub extern "C" fn input(n: usize) -> *mut u8 { unsafe { BUF = vec![0u8; n]; BUF.as_mut_ptr() } }

#[no_mangle]
pub extern "C" fn reply(n: usize) -> *mut u8 { unsafe { REPLY = vec![0u8; n]; REPLY.as_mut_ptr() } }

/// The bundle: "\u{1}"-separated fields, the text of the program, then pairs (key, text) where key is "local/<name>" or
/// "lib/<name>", the modules that it can import, or "old", the version of the program to compare it with (see `diff`).
fn bundle() -> (check::Sources, String) {
    let bundle = unsafe { String::from_utf8_lossy(&BUF).into_owned() };
    let fields: Vec<&str> = bundle.split('\u{1}').collect();
    let mut local = Map::new();
    let mut library = Map::new();
    let mut old = String::new();
    for c in fields[1..].chunks(2) {
        if c.len() < 2 { continue; }
        if c[0] == "old" { old = c[1].to_string(); }
        if let Some(n) = c[0].strip_prefix("local/") { local.insert(chars(n), (chars(&format!("{}.quod", n)), chars(c[1]))); }
        if let Some(n) = c[0].strip_prefix("lib/") { library.insert(chars(n), chars(c[1])); }
    }
    (check::Sources { path: chars("main.quod"), text: chars(fields[0]), local, library }, old)
}

/// Checks the program of the bundle. The report is in output/output_len. The result: 0 verified, 1 rejected.
#[no_mangle]
pub extern "C" fn check(timeout_ms: i64) -> i32 {
    std::panic::set_hook(Box::new(|info| unsafe { OUTPUT = format!("PANIC {}", info).into_bytes(); }));
    let (src, _) = bundle();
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

/// Compares the contracts of the two versions of the bundle, as `quod diff` does: what changes, for which inputs. In
/// output/output_len, a JSON object: "types", the types that changed; "functions", those of `quod diff --json`; "lines", for
/// each function, the lines of `quod diff`. When a version does not load: the errors, as text, and the result is 2 (the old
/// version) or 3 (the new one), 4 when they cannot be compared; otherwise 0.
#[no_mangle]
pub extern "C" fn diff(timeout_ms: i64) -> i32 {
    std::panic::set_hook(Box::new(|info| unsafe { OUTPUT = format!("PANIC {}", info).into_bytes(); }));
    let said = |t: String| unsafe { OUTPUT = t.into_bytes(); };
    let errors = |o: &command::Out| o.errors.iter().chain(o.lines.iter()).map(|l| text(l) + "\n").collect::<String>();
    let (new, old) = bundle();
    let old = check::Sources { text: chars(&old), ..new.clone() };
    let mut o = cli::no_options();
    o.timeout = option::Option__string::Some { f0: chars(&(timeout_ms / 1000).max(1).to_string()) };
    let place = paths::Where { cwd: chars("/"), windows: false };
    let w = command::World { run: running::World { place, variables: Seq::new(), terminal: false, folder: option::Option__seq__tuple2__string__int::None },
        beside: Seq::new(), version: Seq::new(), library: new.library.clone(), reference: Seq::new(), z3_missing: false };
    let side = |src: &check::Sources| command::side_of_texts(&w, &o, src);
    let x = match side(&old) { option::Result__command__Side__command__Out::Ok { f0 } => f0, option::Result__command__Side__command__Out::Err { f0 } => { said(errors(&f0)); return 2; } };
    let y = match side(&new) { option::Result__command__Side__command__Out::Ok { f0 } => f0, option::Result__command__Side__command__Out::Err { f0 } => { said(errors(&f0)); return 3; } };
    let still = clock::Clock::with(Rc::new(|| 0), Rc::new(|| 0));
    let names = diff::Said { old: chars("today"), new: chars("tomorrow") };
    match command::between(&programs(), &still, &files::Files::unrooted(), &o, &x, &y, &names).3 {
        option::Result__command__Compared__command__Out::Err { f0 } => { said(errors(&f0)); 4 }
        option::Result__command__Compared__command__Out::Ok { f0: c } => {
            let list = |v: Seq<Seq<char>>| json::Json::JArr { f0: v.iter().map(|l| json::Json::JStr { f0: l.clone() }).collect() };
            let lines = c.results.iter().map(|r| list(diff::result_lines(&c.cx, r))).collect();
            let all = json::Json::JObj { f0: [("types", list(c.types.clone())), ("functions", json::Json::JArr { f0: diff::results_json(&c.cx, &c.results, &Int::from(0)) }),
                ("lines", json::Json::JArr { f0: lines })].into_iter().map(|(k, v)| (chars(k), v)).collect() };
            said(text(&json::pretty(&all, &chars("\n"))));
            0
        }
    }
}

#[no_mangle]
pub extern "C" fn output() -> *const u8 { unsafe { OUTPUT.as_ptr() } }

#[no_mangle]
pub extern "C" fn output_len() -> usize { unsafe { OUTPUT.len() } }
