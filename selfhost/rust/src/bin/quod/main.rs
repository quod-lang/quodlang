// The compiler written in Quod, built to Rust, on the command line. The commands are in selfhost/command.quod: this
// file gives them what a program cannot know by itself (the arguments, the environment, the standard library of this
// binary, where z3 is) and the capabilities, z3 among them (one process for each session).
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, IsTerminal, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::rc::Rc;
use std::sync::{atomic::{AtomicBool, Ordering}, Arc, Mutex};
use quodself::driver::{self, chars, text, Z3};
use quodself::quod::quod_rt::{Int, Seq};
use quodself::{cli, clock, command, console, files, option, paths, process, rand, running};

mod stdlib { include!(concat!(env!("OUT_DIR"), "/stdlib.rs")); }
mod reference;
mod mcp;

const VERSION: &str = env!("QUOD_VERSION");

struct Process { stdin: ChildStdin, stdout: BufReader<ChildStdout> }
/// The z3 processes, one per session; `children` lets another thread kill them, and once `cancel` is set
/// every answer is "unknown" (quod mcp: a cancelled call)
#[derive(Default)]
struct Native { exe: String, sessions: BTreeMap<usize, Process>, log: Option<std::fs::File>,
    children: Arc<Mutex<Vec<Child>>>, cancel: Option<Arc<AtomicBool>> }

impl Native {
    fn cancelled(&self) -> bool { self.cancel.as_ref().map_or(false, |c| c.load(Ordering::Relaxed)) }
}

impl Z3 for Native {
    /// Its input closed, the z3 of before ends; the next command starts another.
    fn fresh(&mut self, id: usize) { self.sessions.remove(&id); }
    fn eval(&mut self, id: usize, commands: &str) -> String {
        if self.cancelled() { return "unknown\n".to_string(); }
        let exe = self.exe.clone();
        let children = self.children.clone();
        let p = self.sessions.entry(id).or_insert_with(|| {
            let mut child = Command::new(&exe).args(["-in", "-smt2"]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("z3");
            let stdin = child.stdin.take().unwrap();
            let stdout = BufReader::new(child.stdout.take().unwrap());
            children.lock().unwrap().push(child);
            Process { stdin, stdout }
        });
        if let Some(f) = self.log.as_mut() { f.write_all(commands.as_bytes()).unwrap(); }
        let sent = p.stdin.write_all(commands.as_bytes()).and_then(|_| p.stdin.write_all(b"(echo \"@@quod-end\")\n")).and_then(|_| p.stdin.flush());
        let mut out = String::new();
        if sent.is_ok() {
            loop {
                let mut line = String::new();
                match p.stdout.read_line(&mut line) { Ok(0) | Err(_) => break, _ => {} }
                if line.trim_end() == "@@quod-end" { break; }
                out.push_str(&line);
            }
        }
        // killed (a cancelled call): what is left is not decided
        if self.cancelled() { return "unknown\n".to_string(); }
        out
    }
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

/// z3, at the first of the places where it may be ("" when it is at none, which the world then says)
fn find_z3(w: &mut command::World, o: &cli::Opts) -> String {
    let found = command::z3_places(w, &o.z3).iter().map(|p| text(p)).find(|p| std::path::Path::new(p).is_file());
    w.z3_missing = found.is_none();
    found.unwrap_or_default()
}

fn run(args: Vec<String>) -> i32 {
    let args: Seq<Seq<char>> = args.iter().map(|a| chars(a)).collect();
    let (o, positional) = cli::parse_options(&args);
    let mut w = world(&o);
    if let cli::Command::Mcp = cli::command(&o, &positional) { return mcp::serve(&o); }
    let log = match given(&o.smt_log).map(|f| (std::fs::File::create(&f), f)) {
        Some((Err(e), f)) => { eprintln!("error: {}: {}", f, e); return 2; }
        Some((Ok(l), _)) => Some(l),
        None => None,
    };
    let z3: driver::Shared = Rc::new(RefCell::new(Native { exe: find_z3(&mut w, &o), log, ..Default::default() }));
    // of two programs given the same name, the first
    let allowed: Vec<(String, String)> = o.allow_programs.iter().rev().map(|(n, p)| (text(n), text(p))).collect();
    let guest = process::Process::new(&allowed.iter().map(|(n, p)| (n.as_str(), p.as_str())).collect::<Vec<_>>());
    let (_, _, exit) = command::main(&console::Console::new(), &files::Files::unrooted(), &driver::programs(z3), &guest, &clock::Clock::new(), &rand::Rand::new(), &w, &args);
    exit.to_i64() as i32
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    // the compiler recurses deeply: a large stack
    let code = std::thread::Builder::new().stack_size(1 << 30).spawn(move || run(a)).unwrap().join().unwrap();
    std::process::exit(code);
}
