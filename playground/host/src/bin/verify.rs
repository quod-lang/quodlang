// verify FILE [--timeout S] [--z3 PATH]: what `selfquod.py check FILE` prints, from the compiler in
// Quod built to Rust, z3 as a process (one per session).
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::rc::Rc;
use quodself::driver::{self, Sources, Z3};

struct Process { _child: Child, stdin: ChildStdin, stdout: BufReader<ChildStdout> }
struct Native { exe: String, sessions: BTreeMap<usize, Process>, pub spent: std::time::Duration, pub calls: usize }

impl Z3 for Native {
    fn eval(&mut self, id: usize, commands: &str) -> String {
        let t0 = std::time::Instant::now();
        let r = self.eval1(id, commands);
        self.spent += t0.elapsed(); self.calls += 1;
        r
    }
}

impl Native {
    fn eval1(&mut self, id: usize, commands: &str) -> String {
        let exe = self.exe.clone();
        let p = self.sessions.entry(id).or_insert_with(|| {
            let mut child = Command::new(&exe).args(["-in", "-smt2"]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("z3");
            let stdin = child.stdin.take().unwrap();
            let stdout = BufReader::new(child.stdout.take().unwrap());
            Process { _child: child, stdin, stdout }
        });
        if let Ok(log) = std::env::var("QUOD_SMT_LOG") {
            let mut f = std::fs::OpenOptions::new().create(true).append(true).open(log).unwrap();
            writeln!(f, ";; ---- session {} sends {} bytes at {:?}", id, commands.len(), std::time::SystemTime::now()).unwrap();
            f.write_all(commands.as_bytes()).unwrap();
        }
        p.stdin.write_all(commands.as_bytes()).unwrap();
        p.stdin.write_all(b"(echo \"@@quod-end\")\n").unwrap();
        p.stdin.flush().unwrap();
        let mut out = String::new();
        loop {
            let mut line = String::new();
            if p.stdout.read_line(&mut line).unwrap() == 0 { break; }
            if line.trim_end() == "@@quod-end" { break; }
            out.push_str(&line);
        }
        out
    }
}

fn read(path: &str) -> String { std::fs::read_to_string(path).unwrap().replace("\r\n", "\n") }

fn quods(dir: &str) -> Vec<String> {
    let mut v: Vec<String> = std::fs::read_dir(if dir.is_empty() { "." } else { dir }).unwrap()
        .filter_map(|e| e.ok()).map(|e| e.file_name().to_string_lossy().into_owned()).filter(|n| n.ends_with(".quod")).collect();
    v.sort();
    v
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let path = a[1].clone();
    let opt = |name: &str| a.iter().position(|x| x == name).and_then(|k| a.get(k + 1)).cloned();
    let timeout: i64 = opt("--timeout").map(|s| s.parse().unwrap()).unwrap_or(10) * 1000;
    let exe = opt("--z3").unwrap_or("C:/outils/quod/z3.exe".to_string());
    let stdlib = opt("--stdlib").unwrap_or("C:/ClaudeCodeRepo/Quod/stdlib".to_string());
    let dir = match path.rfind(|c| c == '/' || c == '\\') { Some(k) => path[..k].to_string(), None => String::new() };
    let local = quods(&dir).into_iter().map(|f| {
        let p = if dir.is_empty() { f.clone() } else { format!("{}\\{}", dir, f) };
        (f.trim_end_matches(".quod").to_string(), (p.clone(), read(&p)))
    }).collect();
    let library = quods(&stdlib).into_iter().map(|f| (f.trim_end_matches(".quod").to_string(), read(&format!("{}/{}", stdlib, f)))).collect();
    let src = Sources { root_path: path.clone(), root_text: read(&path), local, library };
    let r = std::thread::Builder::new().stack_size(1 << 30).spawn(move || {
        let native = Rc::new(RefCell::new(Native { exe, sessions: BTreeMap::new(), spent: std::time::Duration::ZERO, calls: 0 }));
        let z3: Rc<RefCell<dyn Z3>> = native.clone();
        let t0 = std::time::Instant::now();
        let r = driver::verify(&src, z3, timeout, a.iter().any(|x| x == "--require-contracts"));
        if std::env::var("QUOD_PROFILE").is_ok() {
            let n = native.borrow();
            eprintln!("total {:?}, in z3 {:?} ({} calls)", t0.elapsed(), n.spent, n.calls);
        }
        driver::check_text(&r)
    }).unwrap().join().unwrap();
    print!("{}", r);
}
