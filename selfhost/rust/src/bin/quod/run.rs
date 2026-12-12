// `quod run`: Program.runCommand of the F# quod. The program is proved (or was, on this very text: the
// verdict is remembered in `.quod-cache/NAME.verified`), then its function runs with the evaluator written
// in Quod, in its running mode (eval.Io): the console lines are printed as they are said, the files are those
// of --files DIR (written back at the end), and the host answers the clock, the random numbers and the
// network. The evaluator is pure: at a call the host has not answered yet it stops, the host makes the
// call, and the program runs again from the start with one answer more (what it does is the same up to
// there: it is a function of its inputs and of the answers).

use std::io::{IsTerminal, Read, Write};

use super::contract::{data, text_value};
use super::{chars, codegen, driver, text, Opts, VERSION};
use quodself::eval::{self, Value};
use quodself::quod::quod_rt::{self, Int, Seq};
use quodself::typed::{self, Ty};

const CAPABILITY_TYPES: [&str; 6] = ["console.Console", "files.Files", "clock.Clock", "rand.Rand", "net.Net", "process.Process"];

fn capability_name(t: &Ty) -> Option<String> {
    match t { Ty::TData { f0 } if CAPABILITY_TYPES.contains(&text(f0).as_str()) => Some(text(f0)), _ => None }
}

/// Capabilities.isCapability: a capability, or a tuple that holds one
fn is_capability(t: &Ty) -> bool {
    match t { Ty::TData { .. } => capability_name(t).is_some(), Ty::TTuple { f0 } => f0.iter().any(is_capability), _ => false }
}

fn string_of(v: &Value) -> String {
    match v {
        Value::VSeq { f0 } => f0.iter().filter_map(|c| match c { Value::VChar { f0 } => f0.to_string().parse::<u32>().ok().and_then(char::from_u32), _ => None }).collect(),
        _ => String::new(),
    }
}

// ---------- the verdict remembered ----------

fn verdict_file(path: &str) -> std::path::PathBuf {
    let abs = std::path::absolute(path).unwrap_or_else(|_| path.into());
    let name = abs.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
    abs.parent().map(|d| d.to_path_buf()).unwrap_or_default().join(".quod-cache").join(format!("{}.verified", name))
}

/// Pipeline.verdictKey: the version, --require-contracts, the text of the program and of the modules it imports
/// from its folder, as written
pub fn verdict_key(path: &str, prog: &typed::TProgram, require_contracts: bool) -> Option<String> {
    let src = std::fs::read_to_string(path).ok()?.trim_start_matches('\u{feff}').to_string();
    let dir = std::path::absolute(path).ok()?.parent()?.to_path_buf();
    let mut local: Vec<String> = codegen::imported_modules(prog).iter().map(|m| text(m)).filter(|m| dir.join(format!("{}.quod", m)).is_file()).collect();
    local.sort();
    let mut parts = vec![VERSION.to_string(), if require_contracts { "True" } else { "False" }.to_string(), src];
    for m in local {
        let t = std::fs::read_to_string(dir.join(format!("{}.quod", m))).ok()?.trim_start_matches('\u{feff}').to_string();
        parts.push(format!("{}\n{}", m, t));
    }
    Some(driver::sha256_hex(parts.join("\u{0}").as_bytes()))
}

pub fn is_cached(path: &str, key: &str) -> bool {
    std::fs::read_to_string(verdict_file(path)).map(|t| t.trim() == key).unwrap_or(false)
}

pub fn remember(path: &str, key: &str) {
    let file = verdict_file(path);
    if let Some(dir) = file.parent() {
        if std::fs::create_dir_all(dir).is_err() { return; }
        // the folder keeps itself out of version control
        let ignore = dir.join(".gitignore");
        if !ignore.exists() { let _ = std::fs::write(&ignore, "*\n"); }
    }
    let _ = std::fs::write(&file, format!("{}\n", key));
}

// ---------- the host ----------

/// What the host answers with, and what it was told to run with
struct Host { allowed: Vec<String>, headers: Vec<(String, String)>, programs: Vec<(String, String)>, start: std::time::Instant, drawn: u64, sessions: Sessions }

/// Eval's sessions (process.start): the programs started, by number, each with the lines of its output as a thread
/// reads them (None at its end)
#[derive(Default)]
struct Sessions { count: i64, open: std::collections::HashMap<i64, (std::process::Child, Option<std::process::ChildStdin>, std::sync::mpsc::Receiver<String>, bool)> }

impl Sessions {
    /// Eval.startProgram: the number of the session, or -1
    fn start(&mut self, programs: &[(String, String)], name: &str, args: &[String]) -> i64 {
        use std::io::BufRead;
        use std::process::{Command, Stdio};
        let path = match programs.iter().find(|(n, _)| n == name) { Some((_, p)) => p, None => return -1 };
        let mut child = match Command::new(path).args(args).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null()).spawn() {
            Ok(c) => c,
            Err(_) => return -1,
        };
        let input = child.stdin.take();
        let output = match child.stdout.take() { Some(o) => o, None => return -1 };
        let (send, lines) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let mut reader = std::io::BufReader::new(output);
            let mut buf = Vec::new();
            loop {
                buf.clear();
                match reader.read_until(b'\n', &mut buf) {
                    Ok(0) | Err(_) => break,
                    Ok(_) => {
                        let line = String::from_utf8_lossy(&buf).trim_end_matches(|c: char| c == '\r' || c == '\n').to_string();
                        if send.send(line).is_err() { break; }
                    }
                }
            }
        });
        self.count += 1;
        self.open.insert(self.count, (child, input, lines, false));
        self.count
    }

    /// Eval.writeProgram: the text as it is; nothing for a session that has ended or is not one
    fn write(&mut self, id: i64, text: &str) {
        if let Some((_, Some(i), _, _)) = self.open.get_mut(&id) { let _ = i.write_all(text.as_bytes()).and_then(|_| i.flush()); }
    }

    /// Eval.readProgramLine: the next line, None at the end, past the wait, or for a number that is not a session's
    fn read_line(&mut self, id: i64, ms: u64) -> Option<String> {
        let (_, _, lines, ended) = self.open.get_mut(&id)?;
        if *ended { return None; }
        match lines.recv_timeout(std::time::Duration::from_millis(ms)) {
            Ok(l) => Some(l),
            Err(std::sync::mpsc::RecvTimeoutError::Timeout) => None,
            Err(_) => { *ended = true; None }
        }
    }

    /// Eval.stopProgram: the input closed, 2 seconds to end, then stopped; the exit code, or -1
    fn stop(&mut self, id: i64) -> i64 {
        let (mut child, input, _, _) = match self.open.remove(&id) { Some(x) => x, None => return -1 };
        drop(input);
        let until = std::time::Instant::now() + std::time::Duration::from_secs(2);
        loop {
            match child.try_wait() {
                Ok(Some(s)) => return s.code().map_or(-1, |c| c as i64),
                Ok(None) if std::time::Instant::now() < until => std::thread::sleep(std::time::Duration::from_millis(10)),
                _ => { let _ = child.kill(); let _ = child.wait(); return -1; }
            }
        }
    }
}

/// The Process `n(f1)` with `entry` added to its field k (runs, sessions, writes)
fn with_entry(n: &Seq<char>, f1: &Seq<Value>, k: usize, entry: Value) -> Result<Value, String> {
    let mut fields: Vec<Value> = f1.iter().cloned().collect();
    let mut items: Vec<Value> = match &fields[k] { Value::VSeq { f0 } => f0.iter().cloned().collect(), _ => return Err("not a Process".to_string()) };
    items.push(entry);
    fields[k] = Value::VSeq { f0: items.into_iter().collect() };
    Ok(Value::VData { f0: n.clone(), f1: fields.into_iter().collect() })
}

/// A number of the program as an i64 (one that does not fit is no session)
fn small(v: &Value) -> i64 {
    match v { Value::VInt { f0 } => f0.to_string().parse::<i64>().unwrap_or(-1), _ => -1 }
}

/// Eval.runProgram: one run of a program allowed by name, its input written while its outputs are read. The exit code,
/// the output and the error output; -1 and the reason when the name is not allowed or the program does not start.
fn run_program(programs: &[(String, String)], name: &str, args: &[String], input: &str) -> (i64, String, String) {
    use std::process::{Command, Stdio};
    let path = match programs.iter().find(|(n, _)| n == name) {
        Some((_, p)) => p,
        None => return (-1, String::new(), format!("the program '{}' is not allowed: quod run <file> --allow-program {}=PATH", name, name)),
    };
    let mut child = match Command::new(path).args(args).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn() {
        Ok(c) => c,
        Err(e) => return (-1, String::new(), format!("the program cannot start: {}", e)),
    };
    let mut stdin = child.stdin.take().expect("the input of the program");
    let text = input.to_string();
    let feed = std::thread::spawn(move || { let _ = stdin.write_all(text.as_bytes()); });
    let done = match child.wait_with_output() {
        Ok(o) => o,
        Err(e) => return (-1, String::new(), format!("the program cannot start: {}", e)),
    };
    let _ = feed.join();
    (done.status.code().map_or(-1, |c| c as i64), String::from_utf8_lossy(&done.stdout).into_owned(), String::from_utf8_lossy(&done.stderr).into_owned())
}

impl Host {
    fn random(&mut self) -> u64 {
        use std::hash::{BuildHasher, Hasher};
        self.drawn += 1;
        let mut h = std::collections::hash_map::RandomState::new().build_hasher();
        h.write_u64(self.drawn);
        h.write_u128(std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0));
        h.finish()
    }

    /// A number drawn evenly in 0..n (n > 0)
    fn below(&mut self, n: &Int) -> Int {
        if let Ok(small) = n.to_string().parse::<u64>() {
            let zone = u64::MAX - (u64::MAX % small);
            loop { let x = self.random(); if x < zone { return Int::parse(&(x % small).to_string()); } }
        }
        // past 64 bits: more digits than n has, taken modulo n
        let digits: String = (0..n.to_string().len() + 20).map(|_| char::from(b'0' + (self.random() % 10) as u8)).collect();
        quod_rt::rem(&Int::parse(&digits), n)
    }

    /// The answer to a call of the program to the host: its whole result
    fn answer(&mut self, call: &Value) -> Result<Value, String> {
        let (name, args) = match call { Value::VData { f0, f1 } => (text(f0), f1.clone()), _ => return Err("not a call".to_string()) };
        let tuple = |xs: Vec<Value>| Value::VTuple { f0: xs.into_iter().collect() };
        match (name.as_str(), args.as_slice()) {
            ("clock.ticks", [Value::VData { f0: n, f1 }]) if f1.len() == 1 => {
                let now = Int::from(self.start.elapsed().as_millis() as i64 + 1);
                let last = match &f1[0] { Value::VInt { f0 } => f0.clone(), _ => return Err("clock.ticks: not a Clock".to_string()) };
                let t = if now < last { last } else { now };
                Ok(tuple(vec![Value::VData { f0: n.clone(), f1: vec![Value::VInt { f0: t.clone() }].into_iter().collect() }, Value::VInt { f0: t }]))
            }
            ("clock.ticks", _) => Err("clock.ticks: not a Clock".to_string()),
            ("clock.unix", [c]) => {
                let secs = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_secs() as i64).unwrap_or(0);
                Ok(tuple(vec![c.clone(), Value::VInt { f0: Int::from(secs) }]))
            }
            ("clock.unix", _) => Err("clock.unix: not a Clock".to_string()),
            ("rand.below", [r, Value::VInt { f0: n }]) if !n.is_negative() && *n != Int::from(0) => {
                let drawn = self.below(n);
                Ok(tuple(vec![r.clone(), Value::VInt { f0: drawn }]))
            }
            ("rand.below", _) => Err("rand.below: n must be positive".to_string()),
            ("net.get" | "net.post", [Value::VData { f0: n, f1 }, url, headers, rest @ ..]) if f1.len() == 2 => {
                let sent = match &f1[0] { Value::VSeq { f0 } => f0.clone(), _ => return Err("net: not a Net".to_string()) };
                let lines: Vec<String> = match headers { Value::VSeq { f0 } => f0.iter().map(string_of).collect(), _ => Vec::new() };
                let post = name == "net.post";
                let body = if post { rest.first().map(string_of) } else { None };
                let (status, reply) = self.send(if post { "POST" } else { "GET" }, &string_of(url), lines, body)?;
                let entry = tuple(vec![text_value(if post { "POST" } else { "GET" }), url.clone(), if post { rest[0].clone() } else { text_value("") }]);
                let mut sent = sent.iter().cloned().collect::<Vec<_>>();
                sent.push(entry);
                Ok(tuple(vec![Value::VData { f0: n.clone(), f1: vec![Value::VSeq { f0: sent.into_iter().collect() }, f1[1].clone()].into_iter().collect() },
                    Value::VInt { f0: Int::from(status) }, text_value(&reply)]))
            }
            ("process.run", [Value::VData { f0: n, f1 }, name, Value::VSeq { f0: args }, input]) if f1.len() == 5 => {
                let words: Vec<String> = args.iter().map(string_of).collect();
                let (code, output, error) = run_program(&self.programs, &string_of(name), &words, &string_of(input));
                let p = with_entry(n, f1, 0, tuple(vec![name.clone(), Value::VSeq { f0: args.clone() }, input.clone()]))?;
                Ok(tuple(vec![p, Value::VInt { f0: Int::from(code) }, text_value(&output), text_value(&error)]))
            }
            ("process.run", _) => Err("process.run: not a Process".to_string()),
            ("process.start", [Value::VData { f0: n, f1 }, name, Value::VSeq { f0: args }]) if f1.len() == 5 => {
                let words: Vec<String> = args.iter().map(string_of).collect();
                let id = self.sessions.start(&self.programs, &string_of(name), &words);
                let p = with_entry(n, f1, 1, tuple(vec![name.clone(), Value::VSeq { f0: args.clone() }]))?;
                Ok(tuple(vec![p, Value::VInt { f0: Int::from(id) }]))
            }
            ("process.start", _) => Err("process.start: not a Process".to_string()),
            ("process.write", [Value::VData { f0: n, f1 }, id, text]) if f1.len() == 5 => {
                self.sessions.write(small(id), &string_of(text));
                with_entry(n, f1, 2, tuple(vec![id.clone(), text.clone()]))
            }
            ("process.write", _) => Err("process.write: not a Process".to_string()),
            ("process.read_line", [p, id, ms]) => {
                let ms = small(ms).max(0) as u64;
                let line = self.sessions.read_line(small(id), ms);
                let o = match line {
                    Some(l) => Value::VData { f0: "option.Some".chars().collect(), f1: vec![text_value(&l)].into_iter().collect() },
                    None => Value::VData { f0: "option.None".chars().collect(), f1: Seq::new() },
                };
                Ok(tuple(vec![p.clone(), o]))
            }
            ("process.stop", [p, id]) => {
                let code = self.sessions.stop(small(id));
                Ok(tuple(vec![p.clone(), Value::VInt { f0: Int::from(code) }]))
            }
            _ => Err("net: not a Net".to_string()),
        }
    }

    /// Eval.hostHeaderLines: the program's header lines, without those the host sets itself, then the host's,
    /// with their `${VARIABLE}` read from the environment; a secret goes over https only, or to this machine
    fn header_lines(&self, host: &str, scheme: &str, program: Vec<String>) -> Result<Vec<String>, String> {
        let mine: Vec<&String> = self.headers.iter().filter(|(h, _)| h == host).map(|(_, l)| l).collect();
        if mine.is_empty() { return Ok(program); }
        if scheme != "https" && !is_loopback(host) {
            return Err(format!("net: the headers set for '{}' hold a secret: they go over https only (or to a server of this machine), not over {}", host, scheme));
        }
        let mut set = Vec::new();
        for line in mine {
            let mut out = String::new();
            let mut rest = line.as_str();
            while let Some(k) = rest.find("${") {
                let after = &rest[k + 2..];
                let close = after.find('}');
                let name_ok = |n: &str| !n.is_empty() && n.chars().next().map_or(false, |c| c.is_ascii_alphabetic() || c == '_') && n.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
                match close {
                    Some(e) if name_ok(&after[..e]) => {
                        let var = &after[..e];
                        let value = std::env::var(var).map_err(|_| format!("net: the variable '{}', which a header for '{}' needs, is not set", var, host))?;
                        out.push_str(&rest[..k]);
                        out.push_str(&value);
                        rest = &after[e + 1..];
                    }
                    _ => { out.push_str(&rest[..k + 2]); rest = after; }
                }
            }
            out.push_str(rest);
            set.push(out);
        }
        let name_of = |l: &str| match l.find(':') { Some(k) => l[..k].trim().to_lowercase(), None => l.trim().to_lowercase() };
        let names: Vec<String> = set.iter().map(|l| name_of(l)).collect();
        Ok(program.into_iter().filter(|l| !names.contains(&name_of(l))).chain(set).collect())
    }

    /// One request, as the generated code sends it: http or https to an allowed host, no redirect followed, 30 s
    /// (by curl). The status and the text; 0 and the reason if the request failed.
    fn send(&self, method: &str, url: &str, lines: Vec<String>, body: Option<String>) -> Result<(i64, String), String> {
        let (scheme, rest) = match url.split_once("://") {
            Some((s, r)) if s.eq_ignore_ascii_case("http") || s.eq_ignore_ascii_case("https") => (s.to_lowercase(), r),
            _ => return Err(format!("net: '{}' is not an http or https address", url)),
        };
        let authority = rest.split(|c| c == '/' || c == '?' || c == '#').next().unwrap_or("");
        let authority = match authority.rfind('@') { Some(k) => &authority[k + 1..], None => authority };
        let host = if authority.starts_with('[') { authority[..authority.find(']').map(|k| k + 1).unwrap_or(authority.len())].to_string() }
            else { authority.split(':').next().unwrap_or("").to_string() }.to_lowercase();
        if host.is_empty() { return Err(format!("net: '{}' is not an http or https address", url)); }
        if !self.allowed.contains(&host) {
            return Err(format!("net: the host '{}' is not allowed: quod run <file> --allow-host {}", host, host));
        }
        let lines = self.header_lines(&host, &scheme, lines)?;
        let mut cmd = std::process::Command::new("curl");
        cmd.args(["-s", "-S", "--max-time", "30", "-o", "-", "-w", "\n%{http_code}", "-X", method, "-H", "Connection: close"]);
        let has_type = lines.iter().any(|l| l.split(':').next().map_or(false, |n| n.trim().eq_ignore_ascii_case("content-type")));
        for l in &lines { if l.find(':').map_or(false, |k| k > 0) { cmd.args(["-H", l]); } }
        if body.is_some() {
            if !has_type { cmd.args(["-H", "Content-Type: text/plain; charset=utf-8"]); }
            cmd.args(["--data-binary", "@-"]);
        }
        cmd.arg(url).stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped());
        let mut child = match cmd.spawn() { Ok(c) => c, Err(e) => return Ok((0, format!("curl, which sends the requests of quod run, cannot be started: {}", e))) };
        if let Some(mut stdin) = child.stdin.take() { let _ = stdin.write_all(body.unwrap_or_default().as_bytes()); }
        let out = match child.wait_with_output() { Ok(o) => o, Err(e) => return Ok((0, e.to_string())) };
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        if !out.status.success() { return Ok((0, String::from_utf8_lossy(&out.stderr).trim().trim_start_matches("curl: ").to_string())); }
        let (reply, code) = match text.rfind('\n') { Some(k) => (text[..k].to_string(), text[k + 1..].trim().to_string()), None => (String::new(), text) };
        let status: i64 = code.parse().unwrap_or(0);
        Ok((if (100..=599).contains(&status) { status } else { 0 }, reply))
    }
}

fn is_loopback(host: &str) -> bool { ["localhost", "127.0.0.1", "::1", "[::1]"].contains(&host) }

// ---------- the files ----------

/// The files under dir, as (path with `/`, text)
fn load_disk(dir: &str) -> Result<Vec<(String, String)>, String> {
    let root = std::path::absolute(dir).map_err(|e| e.to_string())?;
    let mut all = Vec::new();
    let mut todo = vec![root.clone()];
    while let Some(d) = todo.pop() {
        for e in std::fs::read_dir(&d).map_err(|e| e.to_string())?.filter_map(|e| e.ok()) {
            let p = e.path();
            if p.is_dir() { todo.push(p); } else { all.push(p); }
        }
    }
    if all.len() > 1000 { return Err(format!("more than 1000 files under {}: give a smaller directory to --files", dir)); }
    all.sort();
    let mut rows = Vec::new();
    for f in all {
        let rel = f.strip_prefix(&root).unwrap().to_string_lossy().replace('\\', "/");
        let fail = |why: String| format!("cannot start from {}: {} (put the files the program needs in a directory of their own)", dir, why);
        if std::fs::metadata(&f).map(|m| m.len()).unwrap_or(0) > 1000000 { return Err(fail(format!("{} is larger than 1 MB", rel))); }
        let bytes = std::fs::read(&f).map_err(|e| e.to_string())?;
        let bytes = bytes.strip_prefix(&[0xEF, 0xBB, 0xBF][..]).unwrap_or(&bytes).to_vec();
        match String::from_utf8(bytes) { Ok(t) => rows.push((rel, t)), Err(_) => return Err(fail(format!("{} is not UTF-8 text", rel))) }
    }
    Ok(rows)
}

/// A path of the model is a relative path with no `..`: the files a program names stay under the directory
fn safe_relative(path: &str) -> bool {
    !path.is_empty() && !std::path::Path::new(path).has_root() && !(path.len() >= 2 && path.as_bytes()[1] == b':')
        && !path.split(|c| c == '/' || c == '\\').any(|p| p == ".." || p == ".")
}

// ---------- the command ----------

pub fn command(path: &str, o: &Opts) -> i32 {
    if !std::path::Path::new(path).is_file() { eprintln!("error: {} not found", path); return 2; }
    // already proved, on this very text: no new proof (the program is still parsed and type-checked)
    let already = match super::load_program(path) {
        Some(prog) if !o.reverify => match verdict_key(path, &prog, o.require_contracts) {
            Some(key) if is_cached(path, &key) => {
                eprintln!("quod: {} was verified earlier and has not changed: run without a new proof (--reverify to prove it again)", path);
                true
            }
            _ => false,
        },
        _ => false,
    };
    let r = match super::checked(path, o, already) { Ok(r) => r, Err(code) => return code };
    let errors = r.diags.iter().any(|d| d.severity == "error");
    let name = o.function.clone().unwrap_or("main".to_string());
    if errors {
        eprintln!("rejected: {}; the program is not run", driver::summary(&r));
        if r.not_attempted > 0 {
            let budget = o.budget.clone().unwrap_or("300".to_string());
            eprintln!("the proof did not finish within the budget ({}). Prove the program once with: quod check {} --budget 0\nthen `quod run {}` starts at once, as long as the file does not change. Or: quod run {} --budget 0",
                if budget == "0" { "none".to_string() } else { format!("{} s", budget) }, path, path, path);
        }
        return 1;
    }
    let prog = r.program.as_ref().unwrap();
    let f = match prog.fns.iter().find(|f| text(&f.name) == name) {
        Some(f) => f,
        None => { eprintln!("error: {} has no function '{}' to run (quod run FILE [--function NAME] [--files DIR])", path, name); return 2; }
    };
    // main takes the arguments first (`args: seq<string>`), if it wants them, then capabilities; it returns
    // capabilities, then the exit code (an int), if it gives one
    let is_args = |t: &Ty| matches!(t, Ty::TSeq { f0 } if matches!(&**f0, Ty::TSeq { f0: c } if matches!(&**c, Ty::TChar)));
    let is_code = |t: &Ty| matches!(t, Ty::TInt | Ty::TNat | Ty::TI32 | Ty::TI64);
    let takes_args = f.params.first().map_or(false, |p| is_args(&p.ty));
    let caps: Vec<&typed::TParam> = f.params.iter().skip(if takes_args { 1 } else { 0 }).collect();
    let outs: Vec<Ty> = match &f.ret { Ty::TTuple { f0 } => f0.iter().cloned().collect(), t => vec![t.clone()] };
    let out_caps: Vec<Ty> = if outs.last().map_or(false, |t| is_code(t)) { outs[..outs.len() - 1].to_vec() } else { outs.clone() };
    let runnable = (!f.params.is_empty() || is_code(&f.ret))
        && caps.iter().all(|p| capability_name(&p.ty).is_some())
        && out_caps.iter().all(|t| capability_name(t).is_some())
        && (!out_caps.is_empty() || outs.len() == 1);
    if !runnable {
        eprintln!("error: '{}' must take capabilities and return them: fn {}(c: console.Console, f: files.Files) -> (console.Console, files.Files); it may take the arguments first, args: seq<string> (quod run FILE -- ARGS), and return an exit code last, -> (console.Console, int)", name, name);
        return 2;
    }
    let wants = |t: &str| f.params.iter().any(|p| capability_name(&p.ty).as_deref() == Some(t));
    let initial = if wants("files.Files") {
        match &o.files_dir {
            Some(dir) if std::path::Path::new(dir).is_dir() => match load_disk(dir) { Ok(rows) => rows, Err(why) => { eprintln!("error: {}", why); return 2; } },
            Some(dir) => { eprintln!("error: no directory {}", dir); return 2; }
            None => { eprintln!("error: '{}' takes a Files: say where they are with --files DIR (what it writes is written there)", name); return 2; }
        }
    } else { Vec::new() };
    // what the program reads is standard input, all of it up front (none when it is a terminal)
    let input: Vec<String> = if !std::io::stdin().is_terminal() && wants("console.Console") {
        let mut all = String::new();
        let _ = std::io::stdin().read_to_string(&mut all);
        let mut ls: Vec<String> = all.replace("\r\n", "\n").split('\n').map(|s| s.to_string()).collect();
        if ls.last().map_or(false, |l| l.is_empty()) { ls.pop(); }
        ls
    } else { Vec::new() };
    let start: Seq<Value> = f.params.iter().map(|p| match capability_name(&p.ty).unwrap_or_default().as_str() {
        // the arguments after `--`
        "" => Value::VSeq { f0: o.program_args.iter().map(|a| text_value(a)).collect() },
        "files.Files" => {
            let mut m = Value::VMap { f0: Seq::new(), f1: Seq::new() };
            for (k, v) in &initial { m = eval::put_entry(&m, &text_value(k), &text_value(v)); }
            data("files.Files", vec![m])
        }
        // the clock and the random numbers are the host's
        n @ ("clock.Clock" | "rand.Rand") => data(n, vec![Value::VInt { f0: Int::from(0) }]),
        // a Net: nothing sent yet, nothing to replay (the real requests go to the hosts that were allowed)
        "net.Net" => data("net.Net", vec![Value::VSeq { f0: Seq::new() }, Value::VSeq { f0: Seq::new() }]),
        // a Process: nothing run yet, nothing to replay (the real runs go to the programs that were allowed)
        "process.Process" => data("process.Process", (0..5).map(|_| Value::VSeq { f0: Seq::new() }).collect()),
        n => data(n, vec![Value::VSeq { f0: Seq::new() }, Value::VSeq { f0: input.iter().map(|l| text_value(l)).collect() }]),
    }).collect();
    let fns: quod_rt::Map<Seq<char>, typed::TFn> = prog.fns.iter().map(|g| (g.name.clone(), g.clone())).collect();
    let data_types: quod_rt::Map<Seq<char>, typed::Data> = prog.types.iter().map(|d| (d.name.clone(), d.clone())).collect();
    // a program runs its statement functions, as long as it needs (Ctrl+C stops it)
    let cx = eval::Cx { data: data_types, fns, checking: false, depth: Int::from(0), running: Seq::new(), limit: Int::from(i64::MAX) };
    let mut host = Host { allowed: o.allow_hosts.clone(), headers: o.headers.clone(), programs: o.allow_programs.clone(), start: std::time::Instant::now(), drawn: 0, sessions: Sessions::default() };
    let mut answers: Vec<Value> = Vec::new();
    let mut printed = 0usize;
    let mut printed_errors = 0usize;
    let out = loop {
        let r = eval::run(&cx, &Int::from(i64::MAX), f, &start, &eval::running_with(&answers.iter().cloned().collect()));
        let ev = match &r { eval::R::Ok { f1, .. } | eval::R::Cannot { f1, .. } => f1, eval::R::Broken { f3, .. } | eval::R::Returned { f3, .. } => f3 };
        let io = match &ev.io { quodself::option::Option__eval__Io::Some { f0 } => f0.clone(), _ => unreachable!("a run without its host") };
        // the console lines are written as they are said: a run that stops, or that waits for the network, has shown them
        if io.said.len() > printed {
            let mut so = std::io::stdout().lock();
            for line in io.said.iter().skip(printed) { let _ = writeln!(so, "{}", string_of(line)); }
            let _ = so.flush();
            printed = io.said.len();
        }
        if io.said_errors.len() > printed_errors {
            let mut se = std::io::stderr().lock();
            for line in io.said_errors.iter().skip(printed_errors) { let _ = writeln!(se, "{}", string_of(line)); }
            let _ = se.flush();
            printed_errors = io.said_errors.len();
        }
        match r {
            eval::R::Cannot { .. } if !io.pending.is_empty() => match host.answer(&io.pending[0]) {
                Ok(a) => answers.push(a),
                Err(why) => { eprintln!("error: cannot run '{}': {}", name, why); return 1; }
            },
            eval::R::Ok { f0, .. } | eval::R::Returned { f0, .. } => break f0,
            eval::R::Broken { f0, .. } => { eprintln!("error: {} fails while running '{}'", text(&f0), name); return 1; }
            eval::R::Cannot { f0, .. } => { eprintln!("error: cannot run '{}': {}", name, text(&f0)); return 1; }
        }
    };
    let parts: Vec<Value> = match &out { Value::VTuple { f0 } => f0.iter().cloned().collect(), x => vec![x.clone()] };
    // the files first, then what was said (printed as it was said)
    let mut code = 0;
    for part in parts {
        // the exit code main gives, unless writing the files failed
        if let Value::VInt { f0: n } = &part {
            if code == 0 { code = n.to_string().parse::<i64>().map(|v| v.clamp(i32::MIN as i64, i32::MAX as i64) as i32).unwrap_or(if n.to_string().starts_with('-') { i32::MIN } else { i32::MAX }); }
            continue;
        }
        if let Value::VData { f0, f1 } = &part {
            if text(f0) != "files.Files" || f1.len() != 1 { continue; }
            let final_files: Vec<(String, String)> = match &f1[0] {
                Value::VMap { f0: ks, f1: vs } => ks.iter().zip(vs.iter()).map(|(k, v)| (string_of(k), string_of(v))).collect(),
                _ => continue,
            };
            let root = std::path::absolute(o.files_dir.as_ref().unwrap()).unwrap();
            if let Some((bad, _)) = final_files.iter().find(|(k, _)| !safe_relative(k)) {
                eprintln!("error: the program names a path that leaves the directory: {}", bad);
                code = 1;
                continue;
            }
            for (k, v) in &final_files {
                if initial.iter().find(|(p, _)| p == k).map(|(_, t)| t) != Some(v) {
                    let full = root.join(k);
                    if let Some(d) = full.parent() { let _ = std::fs::create_dir_all(d); }
                    let _ = std::fs::write(&full, v);
                }
            }
            for (k, _) in &initial {
                if !final_files.iter().any(|(p, _)| p == k) { let _ = std::fs::remove_file(root.join(k)); }
            }
        }
    }
    code
}
