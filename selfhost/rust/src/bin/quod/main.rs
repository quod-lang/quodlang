// The Quod compiler written in Quod, built to Rust, on the command line: what `selfquod.py` does,
// natively. The rules of the language are all in the modules of selfhost/; this file reads the
// files, runs z3 (one process per session), prints the reports and writes the generated code.
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::rc::Rc;
use std::sync::{Arc, Mutex, atomic::{AtomicBool, Ordering}};
use quodself::driver::{self, chars, text, Diagnostic, Report, Sources, Z3};
use quodself::{codegen, csharp, option, runtimes, rust};

mod stdlib { include!(concat!(env!("OUT_DIR"), "/stdlib.rs")); }
mod reference;
mod json;
mod contract;
mod mcp;
mod run;

const VERSION: &str = env!("QUOD_VERSION");
const CAPABILITIES: [&str; 7] = ["console", "files", "clock", "rand", "net", "process", "hash"];
/// The usage of the F# quod, word for word
const USAGE: &str = r#"usage: quod <command> FILE [options]
  parse   read FILE, report the first syntax error, or print the program back
  check   type-check FILE, prove its contracts, check that they are complete (--function NAME: prove that one
          function only, the others taken as proved)
  build   check FILE, then generate code (only for a verified program)
  seal    record the contracts of FILE in contracts.lock (a person runs it): check, build, run and mcp then refuse
          a program whose sealed contract changed (--fn NAME to seal those only, --remove NAME, --lock FILE,
          --accept to seal only the proposals that check proves: stronger contracts written in place of sealed ones)
  run     check FILE, then run its main(c: console.Console) and print what it writes (--function NAME for another);
          quod run FILE -- ARGS gives ARGS to a main that takes args: seq<string> first, and an int that main
          returns last is the exit code
  mcp     serve check, build, run and the language reference to an AI agent (MCP, stdio)
  contract FILE CASES --function NAME   evaluate a contract on the arguments and results of a JSON file
  reference [SECTION]   print the language reference (all there is to know to write Quod),
          or one section of it, e.g. quod reference "Hints and lemmas"
options:
  --json              diagnostics as JSON
  --z3 PATH           the z3 executable (default: next to quod, $QUOD_Z3, then PATH)
  --timeout SECONDS   limit per proof obligation, in solver operations: 4000 per ms (default 10)
  --budget SECONDS    time limit of the whole check (default 300, 60 for mcp, 0 for none): the obligations
                      left when it is used up are reported as not attempted
  --require-contracts a function without a contract, or a 'loose' that accepts every result, is an
                      error (check, build, mcp); expression functions that another function calls
                      are explained by their definition
  --smt-log FILE      write every command sent to z3 to FILE
  --target TARGET     code generation target (build): python (default), csharp or rust
  --namespace NAME    namespace of the generated C# (default Quod.Generated)
  --csharp-version V  the C# the generated code is written in: 7.3 (.NET Framework 4.7.2), 8 ... 14, or latest
                      (default: latest, the newest the generator knows)
  --int big           Quod's int exact at any size in the generated code (a BigInteger in C#, an Int of its own in Rust); --int 64,
                      the default, is a checked 64-bit integer whose overflow throws (Python's are exact)
  --skip-proofs       build without proving (a development aid, e.g. to regenerate code whose modules
                      were checked one by one): the output says it was not proved, nothing is cached
  --check-requires all  also check the quantified requires when a public function is called
  -o DIR              output directory (build; default: next to FILE)
  --output-file FILE  the generated file itself (build), instead of -o
  --format msbuild    diagnostics as MSBuild reads them, each with a code QUOD0001...
  --reverify          run: prove the program again (by default, a program that `quod check` or `quod run`
                      verified, and that has not changed since, is run without a new proof); check, build, run: prove
                      again the imported modules too (by default, those proved earlier and unchanged are not)
  --allow-host HOST   run: a host that the program may send HTTP requests to (repeat for several): none by default
  --allow-program NAME=PATH  run: a program that it may run by NAME (repeat for several): none by default
  --header HOST LINE  run: a header added to every request to HOST, which the program never sees: "Authorization: Bearer ${TOKEN}"
                      (${NAME} is read from the environment: no secret on the command line; HOST must be allowed; https only, or to a server of this machine)
  --lock FILE         the lock of the sealed contracts (default: contracts.lock next to the program, if there is one)
  --files DIR        the directory a program run by `quod run` reads and writes (a main that takes a Files)
  --runtime-checks    build even if some proofs fail: their contracts become run-time
                      assertions (an underspecified contract still blocks the build)"#;

struct Process { stdin: ChildStdin, stdout: BufReader<ChildStdout> }
/// The z3 processes, one per session; `children` lets another thread kill them, and once `cancel` is set
/// every answer is "unknown" (quod mcp: a cancelled call)
struct Native { exe: String, sessions: BTreeMap<usize, Process>, log: Option<std::fs::File>,
    children: Arc<Mutex<Vec<Child>>>, cancel: Option<Arc<AtomicBool>> }

impl Native {
    fn new(exe: String, log: Option<std::fs::File>) -> Native {
        Native { exe, sessions: BTreeMap::new(), log, children: Arc::new(Mutex::new(Vec::new())), cancel: None }
    }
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
        if self.cancel.as_ref().map_or(false, |c| c.load(Ordering::Relaxed)) { return "unknown\n".to_string(); }
        out
    }
}

fn read(path: &str) -> String { std::fs::read_to_string(path).unwrap().trim_start_matches('\u{feff}').replace("\r\n", "\n") }

/// os.path.join, as Python joins on this system
fn join(dir: &str, name: &str) -> String {
    let sep = if cfg!(windows) { '\\' } else { '/' };
    if dir.is_empty() { name.to_string() }
    else if dir.ends_with('/') || dir.ends_with(sep) { format!("{}{}", dir, name) }
    else { format!("{}{}{}", dir, sep, name) }
}

fn dirname(path: &str) -> String {
    match path.rfind(|c| c == '/' || (cfg!(windows) && c == '\\')) { Some(k) => path[..k].to_string(), None => String::new() }
}

/// z3: --z3, beside this program, $QUOD_Z3, then the PATH
fn find_z3(given: Option<String>) -> Option<String> {
    let exe = if cfg!(windows) { "z3.exe" } else { "z3" };
    let beside = std::env::current_exe().ok().and_then(|p| p.parent().map(|d| d.join(exe).display().to_string()));
    let on_path = std::env::var_os("PATH").and_then(|ps| std::env::split_paths(&ps).map(|d| d.join(exe)).find(|p| p.is_file()))
        .map(|p| p.display().to_string());
    [given, beside, std::env::var("QUOD_Z3").ok(), on_path].into_iter().flatten().find(|z| std::path::Path::new(z).is_file())
}

/// The program's sources: its directory's modules, the standard library (in this binary)
fn sources(path: &str) -> Sources { sources_of(path, read(path)) }

/// The sources of a program given as text (quod mcp's `source`): its imports are looked for beside `path`
fn sources_of(path: &str, root_text: String) -> Sources {
    let dir = dirname(path);
    let mut local = BTreeMap::new();
    for e in std::fs::read_dir(if dir.is_empty() { "." } else { &dir }).unwrap().filter_map(|e| e.ok()) {
        let f = e.file_name().to_string_lossy().into_owned();
        if let Some(m) = f.strip_suffix(".quod") {
            // Path.GetDirectoryName, as the F# names the file of a module: the separators of this system
            let p = join(&if cfg!(windows) { dir.replace('/', "\\") } else { dir.clone() }, &f);
            local.insert(m.to_string(), (p.clone(), read(&p)));
        }
    }
    let library = stdlib::STDLIB.iter().map(|(n, t)| (n.to_string(), t.replace("\r\n", "\n"))).collect();
    Sources { root_path: path.to_string(), root_text: root_text.replace("\r\n", "\n"), local, library }
}

/// Pipeline.proofCacheOf: `.quod-cache/proofs` beside the program, the folder kept out of version control
fn proof_cache(path: &str) -> Option<String> {
    let dir = std::path::absolute(path).ok()?.parent()?.join(".quod-cache");
    quodself::store::hidden(&quodself::files::Files::unrooted(), &chars(&dir.display().to_string()));
    Some(dir.join("proofs").display().to_string())
}

fn shown(r: &Report) -> impl Iterator<Item = &Diagnostic> {
    r.diags.iter().filter(|d| d.severity == "error" || !d.file.starts_with("stdlib/"))
}

// ---------- the commands ----------

/// The options, as Program.parseOptions reads them: anywhere on the line, the rest positional
#[derive(Default, Clone)]
struct Opts {
    json: bool, z3: Option<String>, timeout: Option<String>, budget: Option<String>, require_contracts: bool,
    smt_log: Option<String>, target: Option<String>, namespace: Option<String>, all_requires: bool,
    out_dir: Option<String>, output_file: Option<String>, function: Option<String>, reverify: bool,
    csharp_version: Option<String>, big: bool, skip_proofs: bool, lock: Option<String>, seal_fns: Vec<String>,
    seal_accept: bool, seal_remove: Vec<String>, headers: Vec<(String, String)>, allow_hosts: Vec<String>, allow_programs: Vec<(String, String)>,
    files_dir: Option<String>, msbuild: bool, runtime_checks: bool,
    /// quod run FILE -- ARGS: what follows `--`, given to a main that takes `args: seq<string>`
    program_args: Vec<String>,
}

fn parse_options(args: &[String]) -> (Opts, Vec<String>) {
    let mut o = Opts::default();
    let mut positional = Vec::new();
    let mut k = 0;
    let at = |k: usize| args.get(k).cloned();
    while k < args.len() {
        let x = args[k].as_str();
        let next = at(k + 1);
        let two = |n: Option<String>, v: &str| n.as_deref() == Some(v);
        match x {
            "--json" => { o.json = true; k += 1; }
            "--require-contracts" => { o.require_contracts = true; k += 1; }
            "--reverify" => { o.reverify = true; k += 1; }
            "--skip-proofs" => { o.skip_proofs = true; k += 1; }
            "--accept" => { o.seal_accept = true; k += 1; }
            "--runtime-checks" => { o.runtime_checks = true; k += 1; }
            "--check-requires" if two(next.clone(), "all") => { o.all_requires = true; k += 2; }
            "--int" if two(next.clone(), "big") => { o.big = true; k += 2; }
            "--int" if two(next.clone(), "64") => { o.big = false; k += 2; }
            "--format" if two(next.clone(), "msbuild") => { o.msbuild = true; k += 2; }
            "--allow-program" if next.as_deref().map_or(false, |v| v.find('=').map_or(false, |i| i > 0)) => {
                let v = next.unwrap();
                let i = v.find('=').unwrap();
                o.allow_programs.push((v[..i].to_string(), v[i + 1..].to_string()));
                k += 2;
            }
            "--header" if k + 2 < args.len() => { o.headers.push((args[k + 1].to_lowercase(), args[k + 2].clone())); k += 3; }
            "--z3" | "--timeout" | "--budget" | "--smt-log" | "--target" | "--namespace" | "-o" | "--output-file" | "--function"
            | "--csharp-version" | "--lock" | "--fn" | "--remove" | "--allow-host" | "--files" if next.is_some() => {
                let v = next.unwrap();
                match x {
                    "--z3" => o.z3 = Some(v), "--timeout" => o.timeout = Some(v), "--budget" => o.budget = Some(v),
                    "--smt-log" => o.smt_log = Some(v), "--target" => o.target = Some(v), "--namespace" => o.namespace = Some(v),
                    "-o" => o.out_dir = Some(v), "--output-file" => o.output_file = Some(v), "--function" => o.function = Some(v),
                    "--csharp-version" => o.csharp_version = Some(v), "--lock" => o.lock = Some(v), "--fn" => o.seal_fns.push(v),
                    "--remove" => o.seal_remove.push(v), "--allow-host" => o.allow_hosts.push(v.to_lowercase()), _ => o.files_dir = Some(v),
                }
                k += 2;
            }
            // the rest is the program's (quod run FILE -- ARGS)
            "--" => { o.program_args = args[k + 1..].to_vec(); break; }
            _ => { positional.push(args[k].clone()); k += 1; }
        }
    }
    (o, positional)
}

/// Program.report: the diagnostics shown, as JSON or as text on the error output (notes are in the summary)
fn report_diags(o: &Opts, ds: &[Diagnostic]) {
    if o.json { print!("{}{}", json::pretty(&json::Json::Arr(ds.iter().filter(|d| d.severity == "error" || !d.file.replace('\\', "/").starts_with("stdlib/")).map(mcp::diagnostic).collect())), if cfg!(windows) { "\r\n" } else { "\n" }); }
    else {
        for d in ds.iter().filter(|d| d.severity != "info" && (d.severity == "error" || !d.file.replace('\\', "/").starts_with("stdlib/"))) {
            eprintln!("{}", if o.msbuild { driver::build_text_of_diag(d) } else { driver::text_of_diag(d) });
        }
    }
}

/// `quod seal FILE`: record the contracts of the program in its lock (Program.sealCommand)
fn seal_command(path: &str, o: &Opts) -> i32 {
    if !std::path::Path::new(path).is_file() { eprintln!("error: {} not found", path); return 2; }
    let lock = driver::lock_of(o.lock.as_deref(), path).unwrap_or_else(|| {
        std::path::absolute(path).ok().and_then(|p| p.parent().map(|d| d.join("contracts.lock"))).map(|p| p.to_string_lossy().into_owned()).unwrap_or_default()
    });
    // the program must load before anything is checked
    if let Err(ds) = driver::seal_lock(&sources(path), &lock, &[], &[]) { report_diags(o, &ds); return 1; }
    // --accept: the check proves the proposals (and the rest of the program); only those are sealed
    let named: Vec<String> = if !o.seal_accept { o.seal_fns.clone() } else {
        let timeout: i64 = match o.timeout.clone().unwrap_or("10".to_string()).parse::<i64>() { Ok(t) => t * 1000, Err(_) => { eprintln!("error: --timeout takes a number of seconds"); return 2; } };
        let budget: i64 = match o.budget.clone().unwrap_or("300".to_string()).parse::<i64>() { Ok(b) => b, Err(_) => { eprintln!("error: --budget takes a number of seconds"); return 2; } };
        let exe = find_z3(o.z3.clone()).unwrap_or_default();
        let log = o.smt_log.as_ref().map(|f| std::fs::File::create(f).unwrap());
        let z3: Rc<RefCell<dyn Z3>> = Rc::new(RefCell::new(Native::new(exe.clone(), log)));
        let settings = driver::Settings { budget, version: VERSION.to_string(), lock: Some(lock.clone()), z3_missing: exe.is_empty(), ..Default::default() };
        let r = driver::verify_with(&sources(path), z3, timeout, o.require_contracts, &settings);
        if let Some(why) = &r.failure { eprintln!("error: {}", why); return 2; }
        if !r.loaded { report_diags(o, &r.diags); eprintln!("not accepted: the program is rejected; nothing was sealed"); return 1; }
        if r.diags.iter().any(|d| d.severity == "error") {
            report_diags(o, &r.diags);
            eprintln!("not accepted: the program is not verified ({}); nothing was sealed", driver::summary(&r));
            return 1;
        }
        let mut proposals: Vec<String> = Vec::new();
        for d in &r.diags {
            if d.status == "sealed-proposal" && !d.fn_name.is_empty() && !proposals.contains(&d.fn_name)
                && (o.seal_fns.is_empty() || o.seal_fns.contains(&d.fn_name)) { proposals.push(d.fn_name.clone()); }
        }
        if proposals.is_empty() {
            println!("nothing to accept: no proposal in {} (the program is verified, and its sealed contracts are unchanged)", path);
            return 0;
        }
        proposals
    };
    let sealed = match driver::seal_lock(&sources(path), &lock, &named, &o.seal_remove) { Ok(s) => s, Err(ds) => { report_diags(o, &ds); return 1; } };
    if !sealed.missing.is_empty() {
        eprintln!("error: no function named {} in {}", sealed.missing.iter().map(|m| format!("'{}'", m)).collect::<Vec<_>>().join(", "), path);
        return 2;
    }
    if let Err(e) = std::fs::write(&lock, &sealed.text) { eprintln!("error: {}: {}", lock, e); return 2; }
    let now: Vec<String> = sealed.entries.iter().filter(|e| !sealed.existing.contains(e)).map(|e| text(&e.fn_name)).collect();
    let removed: Vec<String> = sealed.existing.iter().filter(|e| !sealed.entries.iter().any(|x| x.file == e.file && x.fn_name == e.fn_name)).map(|e| text(&e.fn_name)).collect();
    println!("{}sealed {} function(s) in {}{}{} ({} in all)", if o.seal_accept { "accepted the proposal(s): " } else { "" }, now.len(), lock,
        if now.is_empty() { String::new() } else { format!(": {}", now.join(", ")) },
        if removed.is_empty() { String::new() } else { format!("; removed {}", removed.join(", ")) }, sealed.entries.len());
    0
}

/// `quod parse FILE`: the program printed back from its tree (only the functions), or its syntax error
fn parse_command(path: &str, o: &Opts) -> i32 {
    if !std::path::Path::new(path).is_file() { eprintln!("error: {} not found", path); return 2; }
    let src = chars(read(path).trim_start_matches('\u{feff}'));
    let ds = match quodself::parser::parse(&src) {
        quodself::parser::Outcome::Done { f0 } => {
            if o.json { print!("[]{}", if cfg!(windows) { "\r\n" } else { "\n" }); } else { print!("{}", text(&quodself::printer::program_text(&f0))); }
            return 0;
        }
        quodself::parser::Outcome::Rejected { f0, f1 } => driver::syntax_diagnostics(driver::plain_error(path, &src, &f1, "parse", text(&f0), String::new()), &src),
    };
    if o.json { print!("{}{}", json::pretty(&json::Json::Arr(ds.iter().map(mcp::diagnostic).collect())), if cfg!(windows) { "\r\n" } else { "\n" }); }
    else { for d in &ds { eprintln!("{}", if o.msbuild { driver::build_text_of_diag(d) } else { driver::text_of_diag(d) }); } }
    1
}

fn run(a: Vec<String>) -> i32 {
    let (o, args) = parse_options(&a);
    let args: Vec<&str> = args.iter().map(|s| s.as_str()).collect();
    if let ["parse", file] = args.as_slice() { return parse_command(file, &o); }
    if o.skip_proofs && args.first() != Some(&"build") {
        eprintln!("error: --skip-proofs is for build only: a check that proves nothing would say nothing"); return 2;
    }
    match args.as_slice() {
        ["check", file] => verify_command("check", file, &o),
        ["build", file] => verify_command("build", file, &o),
        ["contract", file, cases] if o.function.is_some() => {
            if !std::path::Path::new(file).is_file() { eprintln!("error: {} not found", file); return 2; }
            let prog = match load_program(file) { Some(p) => p, None => { eprintln!("error: the program has type errors"); return 1; } };
            let cases_text = match std::fs::read_to_string(cases) { Ok(t) => t, Err(e) => { eprintln!("error: {}: {}", cases, e); return 2; } };
            match contract::cases(&prog, o.function.as_ref().unwrap(), &cases_text) {
                Ok(t) => { println!("{}", t); 0 }
                Err(why) => { eprintln!("error: {}", why); 1 }
            }
        }
        ["reference", title @ ..] => match reference::text(if title.is_empty() { None } else { Some(title.join(" ")) }) {
            Ok(t) => { print!("{}", t); 0 }
            Err(why) => { eprintln!("{}", why); 2 }
        },
        ["mcp"] => mcp::serve(&o),
        ["seal", file] => seal_command(file, &o),
        ["run", file] => {
            // a header is for a host that is allowed, and it is a header
            for (h, line) in &o.headers {
                if !o.allow_hosts.contains(h) { eprintln!("error: --header {}: the host is not allowed; add --allow-host {}", h, h); return 2; }
                if line.find(':').map_or(true, |k| k == 0) { eprintln!("error: --header {}: '{}' is not a header (Name: value)", h, line); return 2; }
            }
            run::command(file, &o)
        }
        ["--version"] => { println!("quod {}", VERSION); 0 }
        _ => { eprintln!("{}", USAGE); 2 }
    }
}

/// Really proved, with nothing left out: worth remembering (quod run then starts at once)
fn remember_verdict(path: &str, r: &Report, o: &Opts, skip_proofs: bool) {
    if !skip_proofs && o.function.is_none() && r.loaded && r.not_attempted == 0 && !r.diags.iter().any(|d| d.severity == "error") {
        if let Some(key) = run::verdict_key(path, r.program.as_ref().unwrap(), o.require_contracts) { run::remember(path, &key); }
    }
}

/// Program.verifyFile, for quod run: the program checked (or only loaded, when it was proved on this very text),
/// its diagnostics reported; Err: the exit code, once said why
fn checked(path: &str, o: &Opts, already: bool) -> Result<Report, i32> {
    let timeout: i64 = match o.timeout.clone().unwrap_or("10".to_string()).parse::<i64>() {
        Ok(t) => t * 1000,
        Err(_) => { eprintln!("error: --timeout takes a number of seconds"); return Err(2); }
    };
    let budget: i64 = match o.budget.clone().unwrap_or("300".to_string()).parse::<i64>() {
        Ok(b) => b,
        Err(_) => { eprintln!("error: --budget takes a number of seconds"); return Err(2); }
    };
    let exe = if already { String::new() } else { find_z3(o.z3.clone()).unwrap_or_default() };
    let log = o.smt_log.as_ref().map(|f| std::fs::File::create(f).unwrap());
    let z3: Rc<RefCell<dyn Z3>> = Rc::new(RefCell::new(Native::new(exe.clone(), log)));
    let settings = driver::Settings { budget, only: None, cache: if o.reverify { None } else { proof_cache(path) },
        version: VERSION.to_string(), skip_proofs: already, lock: o.lock.clone(), z3_missing: !already && exe.is_empty(), ..Default::default() };
    let r = driver::verify_with(&sources(path), z3, timeout, o.require_contracts, &settings);
    if let Some(why) = &r.failure { eprintln!("error: {}", why); return Err(2); }
    for d in shown(&r) { if d.severity != "info" { eprintln!("{}", driver::text_of_diag(d)); } }
    if !r.loaded { return Err(1); }
    if !already { remember_verdict(path, &r, &Opts { function: None, ..o.clone() }, false); }
    Ok(r)
}

/// The program loaded and type-checked, not proved (None: it does not load or type-check)
fn load_program(path: &str) -> Option<quodself::typed::TProgram> {
    let z3: Rc<RefCell<dyn Z3>> = Rc::new(RefCell::new(Native::new(String::new(), None)));
    let settings = driver::Settings { skip_proofs: true, version: VERSION.to_string(), ..Default::default() };
    driver::verify_with(&sources(path), z3, 10000, false, &settings).program
}

fn verify_command(command: &str, path: &str, o: &Opts) -> i32 {
    let path = path.to_string();
    let msbuild = o.msbuild;
    let skip_proofs = o.skip_proofs;
    let target = o.target.clone().unwrap_or("python".to_string());
    if !["python", "csharp", "rust"].contains(&target.as_str()) {
        eprintln!("error: unknown target '{}' (python, csharp or rust)", target); return 2;
    }
    let big = o.big;
    let mut lang = csharp::latest_lang_version();
    if target == "csharp" {
        if let Some(v) = &o.csharp_version {
            match csharp::parse_lang_version(&chars(v)) {
                option::Result__nat__string::Err { f0 } => { eprintln!("error: {}", text(&f0)); return 2; }
                option::Result__nat__string::Ok { f0 } => lang = f0,
            }
        }
    }
    let timeout: i64 = match o.timeout.clone().unwrap_or("10".to_string()).parse::<i64>() {
        Ok(t) => t * 1000,
        Err(_) => { eprintln!("error: --timeout takes a number of seconds"); return 2; }
    };
    if !std::path::Path::new(&path).is_file() { eprintln!("error: {} not found", path); return 2; }
    // --skip-proofs proves nothing: no solver needed
    let exe = if skip_proofs { String::new() } else { find_z3(o.z3.clone()).unwrap_or_default() };
    let log = o.smt_log.as_ref().map(|f| std::fs::File::create(f).unwrap());
    let json = o.json;
    let z3: Rc<RefCell<dyn Z3>> = Rc::new(RefCell::new(Native::new(exe.clone(), log)));
    let budget: i64 = match o.budget.clone().unwrap_or("300".to_string()).parse::<i64>() {
        Ok(b) => b,
        Err(_) => { eprintln!("error: --budget takes a number of seconds"); return 2; }
    };
    let settings = driver::Settings { budget, only: if command == "check" { o.function.clone() } else { None },
        cache: if o.reverify { None } else { proof_cache(&path) }, version: VERSION.to_string(), skip_proofs, lock: o.lock.clone(), z3_missing: !skip_proofs && exe.is_empty(), ..Default::default() };
    let r = driver::verify_with(&sources(&path), z3, timeout, o.require_contracts, &settings);
    if let Some(why) = &r.failure { eprintln!("error: {}", why); return 2; }
    remember_verdict(&path, &r, o, skip_proofs);
    let ok = r.loaded && !r.diags.iter().any(|d| d.severity == "error");
    if json {
        // Diagnostics.toJson: the diagnostics shown, as an array (the summary is not written)
        print!("{}{}", json::pretty(&json::Json::Arr(shown(&r).map(mcp::diagnostic).collect())), if cfg!(windows) { "\r\n" } else { "\n" });
    } else {
        for d in shown(&r) { if d.severity != "info" { eprintln!("{}", if msbuild { driver::build_text_of_diag(d) } else { driver::text_of_diag(d) }); } }
    }
    if !r.loaded {
        return 1;
    }
    if command == "check" {
        if !json {
            let line = mcp::with_seal_note(&r, format!("{}: {}", if ok { "verified" } else { "rejected" }, driver::summary(&r)));
            if ok { println!("{}", line); } else { eprintln!("{}", line); }
        }
        return if ok { 0 } else { 1 };
    }
    let unproved = match unproved_of(&r, o.runtime_checks) { Ok(u) => u, Err(why) => { eprintln!("{}", why); return 1; } };
    let _ = ok;
    build(&r, &path, o.out_dir.clone(), o.output_file.clone(), skip_proofs, &target, big, &unproved, json, csharp::Options {
        namespace: chars(&o.namespace.clone().unwrap_or("Quod.Generated".to_string())),
        all_requires: o.all_requires, lang, big })
}

/// Pipeline.generate's refusals of a checked program; else the functions whose contracts are checked at run
/// time (--runtime-checks): those not proved, and those that rely on them
fn unproved_of(r: &Report, runtime_checks: bool) -> Result<Vec<String>, String> {
    let errs: Vec<&Diagnostic> = r.diags.iter().filter(|d| d.severity == "error").collect();
    let failed: quodself::quod::quod_rt::Set<quodself::quod::quod_rt::Seq<char>> =
        errs.iter().filter(|d| d.kind == "proof" && !d.fn_name.is_empty()).map(|d| chars(&d.fn_name)).collect();
    let unproved: Vec<String> = if failed.is_empty() { Vec::new() }
        else { quodself::style::dependents(&r.program.as_ref().unwrap().fns, &failed).iter().map(|f| text(f)).collect() };
    if errs.iter().any(|d| d.kind == "contract") { return Err("not built: --require-contracts refuses a contract, as said above".to_string()); }
    if errs.iter().any(|d| d.kind == "completeness") {
        return Err("not built: an underspecified contract cannot be compiled (fix it, or declare the freedom with 'loose')".to_string());
    }
    if !unproved.is_empty() && !runtime_checks {
        return Err(format!("not built: {}. Fix the proofs, or build with --runtime-checks", driver::summary(r)));
    }
    let mut unproved = unproved;
    unproved.sort();
    Ok(unproved)
}

/// The code of a program and of each module it imports, as (file, module, code), the program's first (module ""):
/// Pipeline.generate, for a program that may be built, the contracts of `unproved` checked as it runs. Error: why
/// it cannot be generated.
fn generated(prog: &quodself::typed::TProgram, path: &str, target: &str, big: bool, cs: &csharp::Options, unproved: &[String]) -> Result<Vec<(String, String, String)>, String> {
    let imported: Vec<String> = codegen::imported_modules(prog).iter().map(|m| text(m)).collect();
    let base = std::path::Path::new(path).file_name().unwrap().to_string_lossy().into_owned();
    let name = base.strip_suffix(".quod").unwrap_or(&base).to_string();
    let version = chars(VERSION);
    let why = if target == "csharp" { csharp::collision(&chars(path), prog) } else { rust::collision(&chars(path), prog) };
    if !why.is_empty() { return Err(text(&why)); }
    let data = codegen::data_map(&prog.types, &quodself::quod::quod_rt::Int::from(0), &quodself::quod::quod_rt::Map::new());
    let mut files: Vec<(String, String, String)> = Vec::new();
    let mut mods = vec![(String::new(), if target == "python" { base.clone() } else { path.to_string() })];
    mods.extend(imported.iter().map(|m| (m.clone(), format!("{}.quod", m))));
    for (m, source) in mods {
        // the functions of this module checked at run time, by the names its file writes
        let short: quodself::quod::quod_rt::Set<quodself::quod::quod_rt::Seq<char>> = unproved.iter().filter_map(|f| match f.split_once('.') {
            Some((x, rest)) if x == m => Some(chars(rest)),
            None if m.is_empty() => Some(chars(f)),
            _ => None,
        }).collect();
        // a private helper that only contracts call is not in the code (unless contracts are checked as it runs)
        let view = codegen::module_view(prog, &chars(&m));
        let view = if unproved.is_empty() { codegen::without_contract_only_helpers(&view) } else { view };
        // a capability is not generated from its Quod text: in the code it is the host's
        let built = if CAPABILITIES.contains(&m.as_str()) {
            option::Result__string__string::Ok { f0: match target {
                "python" => runtimes::python(&chars(&m)),
                "csharp" => csharp::modernize(&cs.lang, &runtimes::csharp(&chars(&m), &cs.namespace)),
                _ => runtimes::rust(&chars(&m), &rust::rs_name(&chars(&name)), &version, big),
            } }
        } else { match target {
            "python" => option::Result__string__string::Ok { f0: codegen::generate(&data, &version, &chars(&source), &view, &short, cs.all_requires) },
            "csharp" => csharp::generate_in(&chars(&source), &view, prog, &short, cs, &csharp::root_names(&chars(path), prog), &version),
            _ => rust::generate_in(&chars(&source), &view, prog, &short, &chars(&m), &rust::stem(&chars(path)), big, &version),
        } };
        match built {
            option::Result__string__string::Err { f0 } => return Err(text(&f0)),
            option::Result__string__string::Ok { f0 } => {
                let file = match target {
                    "python" => format!("{}.py", if m.is_empty() { &name } else { &m }),
                    "csharp" => text(&csharp::output_file(&chars(&source))),
                    _ => text(&rust::output_file(&chars(&source))),
                };
                files.push((file, m.clone(), text(&f0)));
            }
        }
    }
    Ok(files)
}

fn build(r: &Report, path: &str, out: Option<String>, output_file: Option<String>, skip_proofs: bool, target: &str, big: bool, unproved: &[String], quiet: bool, cs: csharp::Options) -> i32 {
    let prog = r.program.as_ref().unwrap();
    let files = match generated(prog, path, target, big, &cs, unproved) { Ok(f) => f, Err(why) => { eprintln!("{}", why); return 1; } };
    let out_dir = out.unwrap_or_else(|| {
        let abs = std::path::absolute(path).unwrap();
        abs.parent().unwrap().display().to_string()
    });
    std::fs::create_dir_all(&out_dir).unwrap();
    let summary = driver::summary(r);
    // --output-file: the program's file itself, the imported modules beside it with the names of the caller's
    // convention (Quod.Build: `name.g.cs`)
    let written = output_file.clone().unwrap_or_else(|| join(&out_dir, &files[0].0));
    let written_dir = std::path::absolute(&written).unwrap().parent().unwrap().display().to_string();
    std::fs::create_dir_all(&written_dir).unwrap();
    std::fs::write(&written, &files[0].2).unwrap();
    for (file, m, code) in files.iter().skip(1) {
        let name = if output_file.is_some() { format!("{}.g.cs", m) } else { file.clone() };
        std::fs::write(join(&written_dir, &name), code).unwrap();
    }
    // --json: the diagnostics only
    if quiet { return 0; }
    if skip_proofs { println!("built {} WITHOUT PROOFS (--skip-proofs): nothing was proved this time", written); }
    else { println!("built {} ({})", written, summary); }
    // the one runtime that is not std: an HTTP client over TLS
    if target == "rust" && files.iter().any(|(_, m, _)| m == "net") {
        println!("note: net.rs needs, in the Cargo.toml of the crate: ureq = \"2\" (https through rustls)");
    }
    if !unproved.is_empty() { eprintln!("warning: not fully proved, contracts checked at run time in: {}", unproved.join(", ")); }
    0
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    // the compiler recurses deeply: a large stack, as selfquod.py gives its thread
    let code = std::thread::Builder::new().stack_size(1 << 30).spawn(move || run(a)).unwrap().join().unwrap();
    std::process::exit(code);
}
