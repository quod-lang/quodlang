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

use super::{chars, driver, find_z3, option, reference, text, world, Native, VERSION};
use driver::Report;
use quodself::{cli, codegen, command, files, generate, typed};
use quodself::json::{self, Json};
use quodself::mcp::{self, Given, Outcome, Step};
use quodself::quod::quod_rt::{Int, Seq};
use quodself::check::Progress;

/// The time budget of a check through the server, unless `quod mcp --budget` says otherwise
const DEFAULT_BUDGET: i64 = 60;

/// What the server was started with
struct Server { opts: cli::Opts, timeout: i64, budget: i64, world: command::World, z3: String }

/// What a tool call may be told from outside: its progress, and that it is cancelled
struct Call { progress: Option<Rc<dyn Fn(&Progress)>>, cancel: Arc<AtomicBool>, children: Arc<Mutex<Vec<Child>>> }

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
fn verify(server: &Server, call: &Call, args: &Json, file: &str, src: &str, only: option::Option__string, skip_proofs: bool) -> Result<Report, Outcome> {
    let int_arg = |name: &str, other: i64, unit: i64| command::natural(&Int::from(mcp::int_arg(args, &chars(name), &Int::from(other)).to_i64() * unit));
    let native = Native { exe: server.z3.clone(), children: call.children.clone(), cancel: Some(call.cancel.clone()), ..Default::default() };
    // a program given as a file: its imported modules proved earlier, and unchanged, are not proved again
    let cached = !skip_proofs && str_arg(args, "path").is_some_and(|p| is_file(&p));
    let asked = command::Asked { path: chars(file), text: chars(src), only, timeout: int_arg("timeout", server.timeout, 1000), budget: int_arg("budget", server.budget, 1),
        require_contracts: server.opts.require_contracts, skip_proofs, cached, lock: server.opts.lock.clone() };
    let (_, sources, settings) = command::prepared(&files::Files::unrooted(), &server.world, &asked);
    let told = driver::Call { progress: call.progress.clone(), cancel: Some(call.cancel.clone()) };
    let r = driver::verify(&sources, &settings, Rc::new(RefCell::new(native)), &told);
    match &r.failure { option::Option__string::Some { f0 } => Err(mcp::failed(f0)), _ => Ok(r) }
}

fn str_arg(args: &Json, name: &str) -> Option<String> {
    match mcp::str_arg(args, &chars(name)) { option::Option__string::Some { f0 } => Some(text(&f0)), _ => None }
}

/// The program of a call: its name in the diagnostics, and its text
fn program(args: &Json) -> Result<(String, String), Outcome> {
    match mcp::program(args) {
        Given::Text { f0, f1 } => Ok((text(&f0), text(&f1))),
        Given::File { f0 } if is_file(&text(&f0)) => { let p = text(&f0);
            std::fs::read_to_string(&p).map(|t| (p.clone(), text(&command::read_text(&chars(&t))))).map_err(|_| failed(format!("{} is not UTF-8 text", p))) }
        Given::File { f0 } => Err(mcp::not_found(&f0, &chars(&std::env::current_dir().map(|d| d.display().to_string()).unwrap_or_default()))),
        Given::Wrong { f0 } => Err(mcp::failed(&f0)),
    }
}

fn check(me: &mcp::Server, server: &Server, call: &Call, args: &Json) -> Result<Outcome, Outcome> {
    let (file, src) = program(args)?;
    let r = verify(server, call, args, &file, &src, mcp::str_arg(args, &chars("function")), false)?;
    if !r.loaded { return Ok(mcp::unchecked(me, driver::diags(&r))); }
    Ok(mcp::checked(me, &r.report, &r.seal_note, &modules_of(&file, driver::program(&r).unwrap())))
}

fn build(me: &mcp::Server, server: &Server, call: &Call, args: &Json) -> Result<Outcome, Outcome> {
    let asked = match mcp::build_options(args) {
        option::Result__mcp__Build__string::Ok { f0 } => f0,
        option::Result__mcp__Build__string::Err { f0 } => return Err(mcp::failed(&f0)),
    };
    let (file, src) = program(args)?;
    let r = verify(server, call, args, &file, &src, option::Option__string::None, false)?;
    if !r.loaded { return Ok(mcp::not_loaded(me, driver::diags(&r))); }
    let not_built = |why: &Seq<char>| Ok(mcp::not_built(me, why, driver::diags(&r)));
    let prog = driver::program(&r).unwrap();
    let checks = match generate::unproved(&r.report, prog, asked.runtime_checks) {
        option::Result__seq__string__string::Ok { f0 } => f0,
        option::Result__seq__string__string::Err { f0 } => return not_built(&f0),
    };
    let code = generate::Asked { target: asked.target.clone(), options: asked.options.clone(), version: me.version.clone(), path: chars(&file), checks: checks.clone() };
    let files = match generate::code_files(&code, prog) {
        option::Result__seq__generate__Code__string::Ok { f0 } => f0,
        option::Result__seq__generate__Code__string::Err { f0 } => return not_built(&f0),
    };
    let imported = files.iter().skip(1).map(|c| (c.module_name.clone(), c.text.clone())).collect();
    Ok(mcp::built(me, &r.report, &r.seal_note, &asked.target, &checks, &files[0].text, &imported, &modules_of(&file, prog)))
}

fn run(server: &Server, call: &Call, args: &Json) -> Result<Outcome, Outcome> {
    let (file, src) = program(args)?;
    let name = str_arg(args, "function").ok_or_else(|| failed("give the 'function' to run".to_string()))?;
    let r = verify(server, call, args, &file, &src, option::Option__string::None, true)?;
    match driver::program(&r) {
        Some(p) if r.loaded => Ok(mcp::run(p, &chars(&file), &chars(&src), &chars(&name), args)),
        _ => Err(mcp::not_run(driver::diags(&r))),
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
pub fn serve(o: &cli::Opts) -> i32 {
    let number = |x: &option::Option__string, other: i64| super::given(x).and_then(|t| t.parse().ok()).unwrap_or(other);
    let (timeout, budget) = (number(&o.timeout, 10), number(&o.budget, DEFAULT_BUDGET));
    // the values of Quod are not shared between threads: the worker reads the command line again
    let args: Vec<String> = std::env::args().skip(1).collect();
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
            let opts = cli::parse_options(&args.iter().map(|a| chars(a)).collect()).0;
            let mut world = world(&opts);
            let z3 = find_z3(&mut world, &opts);
            let server = Server { opts, timeout, budget, world, z3 };
            for (line, id) in queue {
                let flag = pending.lock().unwrap().get(&id).cloned();
                let cancel = match flag { Some(c) if !c.load(Ordering::Relaxed) => c, _ => { pending.lock().unwrap().remove(&id); continue; } };
                let asked = match mcp::line_step(&me, &chars(&line)) { Step::Run { f0 } => f0, _ => continue };
                let progress: Option<Rc<dyn Fn(&Progress)>> = match asked.token.clone() {
                    option::Option__json__Json::Some { f0: token } => {
                        let write = write.clone();
                        Some(Rc::new(move |p: &Progress| write(&text(&mcp::progress(&token, &p.done, &p.total, &p.what)))))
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
