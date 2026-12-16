// `quod mcp`: the host of the Model Context Protocol server written in Quod (selfhost/mcp.quod), on
// stdin/stdout. Tool calls run one at a time on a worker thread, so that ping, tools/list and the resources are
// answered at once during a long check, and notifications/cancelled stops the call it names (its z3 is
// killed, and no response is sent). A call that gives a progressToken is told after each function.

use std::cell::RefCell;
use std::collections::HashMap;
use std::io::{BufRead, Write};
use std::process::Child;
use std::rc::Rc;
use std::sync::{atomic::{AtomicBool, Ordering}, mpsc, Arc, Mutex};

use super::{chars, codegen, driver, find_z3, option, proof_cache, read, reference, sources_of, text};
use super::{Native, Opts, Report, Z3, VERSION};
use quodself::json::{self, Json};
use quodself::mcp::{self, Given, Outcome, Step};
use quodself::quod::quod_rt::{Int, Seq};
use quodself::{report, typed};

/// The time budget of a check through the server, unless `quod mcp --budget` says otherwise
const DEFAULT_BUDGET: i64 = 60;

/// What the server was started with
struct Server { z3: Option<String>, timeout: i64, budget: i64, require_contracts: bool, lock: Option<String> }

/// What a tool call may be told from outside: its progress, and that it is cancelled
struct Call { progress: Option<Rc<dyn Fn(f64, i64, &str)>>, cancel: Arc<AtomicBool>, children: Arc<Mutex<Vec<Child>>> }

fn said(ds: &[driver::Diagnostic]) -> Seq<report::Diagnostic> { ds.iter().map(driver::said).collect() }
fn failed(why: String) -> Outcome { mcp::failed(&chars(&why)) }
fn is_file(p: &str) -> bool { std::path::Path::new(p).is_file() }

/// The modules a verdict rests on, and where each came from
fn modules_of(file: &str, prog: &typed::TProgram) -> Seq<(Seq<char>, Seq<char>)> {
    let dir = std::path::absolute(file).ok().and_then(|p| p.parent().map(|d| d.to_path_buf())).unwrap_or_default();
    codegen::imported_modules(prog).iter().map(|m| {
        let p = dir.join(format!("{}.quod", text(m)));
        (m.clone(), chars(&if p.is_file() { p.display().to_string() } else { "standard library".to_string() }))
    }).collect()
}

/// The check of the program of a call, or the failure that stopped it (no z3, no such function)
fn verify(server: &Server, call: &Call, args: &Json, file: &str, src: &str, only: Option<String>, skip_proofs: bool) -> Result<Report, Outcome> {
    let int_arg = |name: &str, other: i64| mcp::int_arg(args, &chars(name), &Int::from(other)).to_i64();
    let (timeout, budget) = (int_arg("timeout", server.timeout), int_arg("budget", server.budget));
    let exe = if skip_proofs { String::new() } else { find_z3(server.z3.clone()).unwrap_or_default() };
    let mut native = Native::new(exe.clone(), None);
    native.children = call.children.clone();
    native.cancel = Some(call.cancel.clone());
    let z3: Rc<RefCell<dyn Z3>> = Rc::new(RefCell::new(native));
    // a program given as a file: its imported modules proved earlier, and unchanged, are not proved again
    let cache = match str_arg(args, "path") { Some(p) if is_file(&p) && !skip_proofs => proof_cache(&p), _ => None };
    let settings = driver::Settings { budget, only, cache, version: VERSION.to_string(), skip_proofs,
        progress: call.progress.clone(), cancel: Some(call.cancel.clone()), lock: server.lock.clone(), z3_missing: !skip_proofs && exe.is_empty() };
    let r = driver::verify_with(&sources_of(file, src.to_string()), z3, timeout * 1000, server.require_contracts, &settings);
    match &r.failure { Some(why) => Err(failed(why.clone())), None => Ok(r) }
}

fn str_arg(args: &Json, name: &str) -> Option<String> {
    match mcp::str_arg(args, &chars(name)) { option::Option__string::Some { f0 } => Some(text(&f0)), _ => None }
}

/// The program of a call: its name in the diagnostics, and its text
fn program(args: &Json) -> Result<(String, String), Outcome> {
    match mcp::program(args) {
        Given::Text { f0, f1 } => Ok((text(&f0), text(&f1))),
        Given::File { f0 } if is_file(&text(&f0)) => { let p = text(&f0); let t = read(&p); Ok((p, t)) }
        Given::File { f0 } => Err(mcp::not_found(&f0, &chars(&std::env::current_dir().map(|d| d.display().to_string()).unwrap_or_default()))),
        Given::Wrong { f0 } => Err(mcp::failed(&f0)),
    }
}

fn check(me: &mcp::Server, server: &Server, call: &Call, args: &Json) -> Result<Outcome, Outcome> {
    let (file, src) = program(args)?;
    let r = verify(server, call, args, &file, &src, str_arg(args, "function"), false)?;
    if !r.loaded { return Ok(mcp::unchecked(me, &said(&r.diags))); }
    Ok(mcp::checked(me, &driver::reported(&r), &driver::seal_of(&r), &modules_of(&file, r.program.as_ref().unwrap())))
}

fn build(me: &mcp::Server, server: &Server, call: &Call, args: &Json) -> Result<Outcome, Outcome> {
    let asked = match mcp::build_options(args) {
        option::Result__mcp__Build__string::Ok { f0 } => f0,
        option::Result__mcp__Build__string::Err { f0 } => return Err(mcp::failed(&f0)),
    };
    let (file, src) = program(args)?;
    let r = verify(server, call, args, &file, &src, None, false)?;
    if !r.loaded { return Ok(mcp::not_loaded(me, &said(&r.diags))); }
    let not_built = |why: String| Ok(mcp::not_built(me, &chars(&why), &said(&r.diags)));
    let unproved = match super::unproved_of(&r, asked.runtime_checks) { Ok(u) => u, Err(why) => return not_built(why) };
    let prog = r.program.as_ref().unwrap();
    let files = match super::generated(prog, &file, &text(&asked.target), asked.options.big, &asked.options, &unproved) { Ok(f) => f, Err(why) => return not_built(why) };
    let imported = files.iter().skip(1).map(|(_, m, t)| (chars(m), chars(t))).collect();
    Ok(mcp::built(me, &driver::reported(&r), &driver::seal_of(&r), &asked.target, &unproved.iter().map(|f| chars(f)).collect(),
        &chars(&files[0].2), &imported, &modules_of(&file, prog)))
}

fn run(server: &Server, call: &Call, args: &Json) -> Result<Outcome, Outcome> {
    let (file, src) = program(args)?;
    let name = str_arg(args, "function").ok_or_else(|| failed("give the 'function' to run".to_string()))?;
    let r = verify(server, call, args, &file, &src, None, true)?;
    match &r.program {
        Some(p) if r.loaded => Ok(mcp::run(p, &chars(&file), &chars(&src), &chars(&name), args)),
        _ => Err(mcp::not_run(&said(&r.diags))),
    }
}

fn answer(me: &mcp::Server, server: &Server, call: &Call, asked: &mcp::Call) -> String {
    let outcome = match text(&asked.name).as_str() {
        "quod_check" => check(me, server, call, &asked.args),
        "quod_build" => build(me, server, call, &asked.args),
        "quod_run" => run(server, call, &asked.args),
        _ => Ok(mcp::reference_answer(me, &asked.args)),
    };
    text(&mcp::answer(&asked.id, &outcome.unwrap_or_else(|e| e)))
}

/// The values of Quod are shared by counting, not between threads: the server's own, made on each thread
fn myself() -> mcp::Server { mcp::Server { version: chars(VERSION), reference: chars(&reference::whole()) } }

/// Serve on stdin/stdout until stdin closes. Logs go to stderr only: stdout is the protocol.
pub fn serve(o: &Opts) -> i32 {
    let server = Server {
        z3: o.z3.clone(),
        timeout: o.timeout.as_deref().and_then(|t| t.parse().ok()).unwrap_or(10),
        budget: o.budget.as_deref().and_then(|b| b.parse().ok()).unwrap_or(DEFAULT_BUDGET),
        require_contracts: o.require_contracts,
        lock: o.lock.clone(),
    };
    let out = Arc::new(Mutex::new(std::io::stdout()));
    let write = {
        let out = out.clone();
        move |message: &str| { let mut o = out.lock().unwrap(); let _ = o.write_all(format!("{}\n", message).as_bytes()); let _ = o.flush(); }
    };
    // tool calls not answered yet, by the JSON text of their id: to cancel them; the z3 processes of the one that runs
    let pending: Arc<Mutex<HashMap<String, Arc<AtomicBool>>>> = Arc::new(Mutex::new(HashMap::new()));
    let children: Arc<Mutex<Vec<Child>>> = Arc::new(Mutex::new(Vec::new()));
    let (calls, queue) = mpsc::channel::<(String, String)>();
    let worker = {
        let (pending, children, write) = (pending.clone(), children.clone(), write.clone());
        std::thread::Builder::new().stack_size(1 << 30).spawn(move || {
            let me = myself();
            for (line, id) in queue {
                let flag = pending.lock().unwrap().get(&id).cloned();
                let cancel = match flag { Some(c) if !c.load(Ordering::Relaxed) => c, _ => { pending.lock().unwrap().remove(&id); continue; } };
                let asked = match mcp::line_step(&me, &chars(&line)) { Step::Run { f0 } => f0, _ => continue };
                let progress: Option<Rc<dyn Fn(f64, i64, &str)>> = match asked.token.clone() {
                    option::Option__json__Json::Some { f0: token } => {
                        let write = write.clone();
                        Some(Rc::new(move |d: f64, t: i64, what: &str| write(&text(&mcp::progress(&token, &chars(&format!("{}", d)), &Int::from(t), &chars(what))))))
                    }
                    _ => None,
                };
                let call = Call { progress, cancel: cancel.clone(), children: children.clone() };
                let response = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| answer(&me, &server, &call, &asked))).ok();
                if !cancel.load(Ordering::Relaxed) { if let Some(r) = response { write(&r); } }
                pending.lock().unwrap().remove(&id);
                // the processes of this call are done
                for mut c in children.lock().unwrap().drain(..) { let _ = c.kill(); let _ = c.wait(); }
            }
        }).unwrap()
    };
    let me = myself();
    for line in std::io::stdin().lock().lines() {
        let line = match line { Ok(l) => l, Err(_) => break };
        match mcp::line_step(&me, &chars(&line)) {
            Step::Silent => {}
            Step::Say { f0 } => write(&text(&f0)),
            Step::Cancel { f0 } => if let Some(c) = pending.lock().unwrap().get(&text(&f0)) {
                c.store(true, Ordering::Relaxed);
                for mut ch in children.lock().unwrap().drain(..) { let _ = ch.kill(); let _ = ch.wait(); }
            },
            Step::Run { f0 } => {
                let id = text(&json::compact(&f0.id));
                pending.lock().unwrap().insert(id.clone(), Arc::new(AtomicBool::new(false)));
                let _ = calls.send((line.clone(), id));
            }
        }
    }
    drop(calls);
    let _ = worker.join();
    0
}
