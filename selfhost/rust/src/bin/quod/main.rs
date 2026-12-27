// The compiler written in Quod, built to Rust, on the command line. The commands are in selfhost/command.quod: this
// file gives them what a program cannot know by itself (the arguments, the environment, the standard library of this
// binary, where z3 is) and the capabilities.
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

use std::cell::RefCell;
use std::io::{IsTerminal, Write};
use std::rc::Rc;
use quodself::quod::quod_rt::{Int, Seq};
use quodself::{cli, clock, command, console, entry, files, option, paths, process, rand, running};

mod stdlib { include!(concat!(env!("OUT_DIR"), "/stdlib.rs")); }
mod reference;

const VERSION: &str = env!("QUOD_VERSION");

fn chars(s: &str) -> Seq<char> { s.chars().collect() }
fn text(v: &[char]) -> String { v.iter().collect() }

/// A session whose input also goes to a file (--smt-log): `at` is the session of a Process that really runs the program
struct Logged { on: process::Process, at: Int, log: Rc<RefCell<std::fs::File>> }

impl process::Session for Logged {
    fn write(&mut self, t: &str) {
        self.log.borrow_mut().write_all(t.as_bytes()).expect("the file of --smt-log cannot be written");
        process::write(&self.on, &self.at, &chars(t));
    }
    fn read_line(&mut self, ms: u64) -> Option<String> { given(&process::read_line(&self.on, &self.at, &Int::from(ms as i64)).1) }
    fn stop(&mut self) -> i64 { process::stop(&self.on, &self.at).1.to_i64() }
}

fn logged(plain: process::Process, z3: &str, log: std::fs::File) -> process::Process {
    // the sessions of z3 are held apart: a session that writes to another of the same table would borrow it twice
    let (on, log) = (process::Process::new(&[("z3", z3)]), Rc::new(RefCell::new(log)));
    plain.with_start(Rc::new(move |_: &str, args: &[String]| {
        let (on, at) = process::start(&on, &chars("z3"), &args.iter().map(|a| chars(a)).collect());
        if at == Int::from(-1) { None } else { Some(Box::new(Logged { on, at, log: log.clone() }) as Box<dyn process::Session>) }
    }))
}

fn given(o: &option::Option__string) -> Option<String> {
    match o { option::Option__string::Some { f0 } => Some(text(f0)), _ => None }
}

/// The files under dir, as (path with `/`, size), in the order of their paths; None when dir is not a directory
fn files_under(dir: &str) -> Option<Vec<(String, u64)>> {
    let root = std::path::absolute(dir).ok().filter(|d| d.is_dir())?;
    let mut all = Vec::new();
    let mut todo = vec![root.clone()];
    while let Some(d) = todo.pop() {
        for e in std::fs::read_dir(&d).into_iter().flatten().flatten() {
            let p = e.path();
            if p.is_dir() { todo.push(p); } else { all.push(p); }
        }
    }
    all.sort();
    Some(all.iter().map(|f| (f.strip_prefix(&root).unwrap().to_string_lossy().replace('\\', "/"), std::fs::metadata(f).map_or(0, |m| m.len()))).collect())
}

/// What the commands cannot know by themselves
fn world(o: &cli::Opts) -> command::World {
    let cwd = std::env::current_dir().map(|d| d.display().to_string()).unwrap_or_default();
    let beside = std::env::current_exe().ok().and_then(|p| p.parent().map(|d| d.display().to_string())).unwrap_or_default();
    let folder = match given(&o.files_dir).and_then(|d| files_under(&d)) {
        Some(all) => option::Option__seq__tuple2__string__int::Some { f0: all.iter().map(|(p, n)| (chars(p), Int::from(*n as i64))).collect() },
        None => option::Option__seq__tuple2__string__int::None,
    };
    let run = running::World {
        place: paths::Where { cwd: chars(&cwd), windows: cfg!(windows) },
        variables: std::env::vars_os().map(|(n, v)| (chars(&n.to_string_lossy()), chars(&v.to_string_lossy()))).collect(),
        terminal: std::io::stdin().is_terminal(),
        folder,
    };
    command::World { run, beside: chars(&beside), version: chars(VERSION), reference: chars(&reference::whole()),
        library: stdlib::STDLIB.iter().map(|(n, t)| (chars(n), chars(&t.replace("\r\n", "\n")))).collect(), z3_missing: false }
}

fn run(args: Vec<String>) -> i32 {
    let args: Seq<Seq<char>> = args.iter().map(|a| chars(a)).collect();
    let (o, positional) = cli::parse_options(&args);
    let mut w = world(&o);
    // z3 is at the first of the places where it may be; the world says when it is at none
    let z3 = command::z3_places(&w, &o.z3).iter().map(|p| text(p)).find(|p| std::path::Path::new(p).is_file());
    w.z3_missing = z3.is_none();
    let quod = std::env::current_exe().map(|p| p.display().to_string()).unwrap_or_default();
    // git is for `quod diff --git` only, here or asked by an agent
    let git = if matches!(cli::command(&o, &positional), cli::Command::DiffGit { .. } | cli::Command::McpWorker) { "git" } else { "" };
    let mut tools = process::Process::new(&[("z3", z3.as_deref().unwrap_or("")), ("curl", "curl"), ("quod", &quod), ("git", git)]);
    // the server of `quod mcp` runs no z3: its worker does
    let serves = matches!(cli::command(&o, &positional), cli::Command::Mcp);
    if let Some(f) = given(&o.smt_log).filter(|_| !serves) {
        match std::fs::File::create(&f) { Ok(l) => tools = logged(tools, z3.as_deref().unwrap_or(""), l), Err(e) => { eprintln!("error: {}: {}", f, e); return 2; } }
    }
    // of two programs given the same name, the first
    let allowed: Vec<(String, String)> = o.allow_programs.iter().rev().map(|(n, p)| (text(n), text(p))).collect();
    let guest = process::Process::new(&allowed.iter().map(|(n, p)| (n.as_str(), p.as_str())).collect::<Vec<_>>());
    let (_, _, exit) = entry::main(&console::Console::new(), &files::Files::unrooted(), &tools, &guest, &clock::Clock::new(), &rand::Rand::new(), &w, &args);
    exit.to_i64() as i32
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    // the compiler recurses deeply: a large stack
    let code = std::thread::Builder::new().stack_size(1 << 30).spawn(move || run(a)).unwrap().join().unwrap();
    std::process::exit(code);
}
