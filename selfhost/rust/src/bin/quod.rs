// The Quod compiler written in Quod, built to Rust, on the command line: what `selfquod.py` does,
// natively. The rules of the language are all in the modules of selfhost/; this file reads the
// files, runs z3 (one process per session), prints the reports and writes the generated code.
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::rc::Rc;
use quodself::driver::{self, chars, text, Diagnostic, Report, Sources, Z3};
use quodself::{codegen, csharp, option, rust};

mod stdlib { include!(concat!(env!("OUT_DIR"), "/stdlib.rs")); }

const VERSION: &str = "1.1.0";
const CAPABILITIES: [&str; 5] = ["console", "files", "clock", "rand", "net"];
const USAGE: &str = "usage: quod check FILE [--json] [--timeout S] [--budget S] [--function NAME] [--reverify] [--z3 PATH]
           [--require-contracts] [--smt-log FILE] [--format msbuild]
       quod build FILE [-o DIR | --output-file FILE] [--skip-proofs] [--timeout S] [--budget S] [--reverify] [--z3 PATH]
           [--target python|csharp|rust] [--namespace NAME] [--csharp-version V] [--check-requires all] [--int big]
";

struct Process { _child: Child, stdin: ChildStdin, stdout: BufReader<ChildStdout> }
struct Native { exe: String, sessions: BTreeMap<usize, Process>, log: Option<std::fs::File> }

impl Z3 for Native {
    fn eval(&mut self, id: usize, commands: &str) -> String {
        let exe = self.exe.clone();
        let p = self.sessions.entry(id).or_insert_with(|| {
            let mut child = Command::new(&exe).args(["-in", "-smt2"]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("z3");
            let stdin = child.stdin.take().unwrap();
            let stdout = BufReader::new(child.stdout.take().unwrap());
            Process { _child: child, stdin, stdout }
        });
        if let Some(f) = self.log.as_mut() { f.write_all(commands.as_bytes()).unwrap(); }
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
fn sources(path: &str) -> Sources {
    let dir = dirname(path);
    let mut local = BTreeMap::new();
    for e in std::fs::read_dir(if dir.is_empty() { "." } else { &dir }).unwrap().filter_map(|e| e.ok()) {
        let f = e.file_name().to_string_lossy().into_owned();
        if let Some(m) = f.strip_suffix(".quod") {
            let p = join(&dir, &f);
            local.insert(m.to_string(), (p.clone(), read(&p)));
        }
    }
    let library = stdlib::STDLIB.iter().map(|(n, t)| (n.to_string(), t.replace("\r\n", "\n"))).collect();
    Sources { root_path: path.to_string(), root_text: read(path), local, library }
}

/// Pipeline.proofCacheOf: `.quod-cache/proofs` beside the program, the folder kept out of version control
fn proof_cache(path: &str) -> Option<String> {
    let dir = std::path::absolute(path).ok()?.parent()?.join(".quod-cache");
    if std::fs::create_dir_all(&dir).is_ok() {
        let ignore = dir.join(".gitignore");
        if !ignore.exists() { let _ = std::fs::write(&ignore, "*\n"); }
    }
    Some(dir.join("proofs").display().to_string())
}

// ---------- JSON, as Python's json.dumps(indent=1, ensure_ascii=False) ----------

enum J { S(String), I(i64), B(bool), O(Vec<(String, J)>), A(Vec<J>) }

fn quote(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o += "\\\"", '\\' => o += "\\\\", '\n' => o += "\\n", '\r' => o += "\\r", '\t' => o += "\\t",
            '\u{8}' => o += "\\b", '\u{c}' => o += "\\f",
            c if (c as u32) < 0x20 => o += &format!("\\u{:04x}", c as u32),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

fn dump(j: &J, depth: usize, o: &mut String) {
    let pad = |d: usize| " ".repeat(d);
    match j {
        J::S(s) => *o += &quote(s),
        J::I(n) => *o += &n.to_string(),
        J::B(b) => *o += if *b { "true" } else { "false" },
        J::O(kv) if kv.is_empty() => *o += "{}",
        J::A(xs) if xs.is_empty() => *o += "[]",
        J::O(kv) => {
            *o += "{\n";
            for (k, (key, v)) in kv.iter().enumerate() {
                *o += &pad(depth + 1); *o += &quote(key); *o += ": "; dump(v, depth + 1, o);
                if k + 1 < kv.len() { o.push(','); }
                o.push('\n');
            }
            *o += &pad(depth); o.push('}');
        }
        J::A(xs) => {
            *o += "[\n";
            for (k, v) in xs.iter().enumerate() {
                *o += &pad(depth + 1); dump(v, depth + 1, o);
                if k + 1 < xs.len() { o.push(','); }
                o.push('\n');
            }
            *o += &pad(depth); o.push(']');
        }
    }
}

/// A diagnostic as selfquod.py writes it: the fields in its order, the empty ones left out
fn diag_json(d: &Diagnostic) -> J {
    let s = |v: &str| J::S(v.to_string());
    let mut kv: Vec<(String, J)> = Vec::new();
    let mut put = |k: &str, v: J| kv.push((k.to_string(), v));
    if d.form == 0 {
        put("file", s(&d.file)); put("line", J::I(d.line)); put("col", J::I(d.col));
        put("kind", s(&d.kind)); put("severity", s(&d.severity)); put("message", s(&d.message));
        if !d.fn_name.is_empty() { put("fn", s(&d.fn_name)); }
        return J::O(kv);
    }
    put("file", s(&d.file)); put("fn", s(&d.fn_name)); put("line", J::I(d.line)); put("col", J::I(d.col));
    put("endLine", J::I(d.end_line)); put("endCol", J::I(d.end_col));
    put("kind", s(&d.kind)); put("status", s(&d.status)); put("severity", s(&d.severity));
    if d.form == 2 || !d.property.is_empty() { put("property", s(&d.property)); }
    if d.form == 2 {
        if !d.pairs.is_empty() {
            // a dict in Python: a name given twice keeps its first place and its last value
            let mut pairs: Vec<(String, J)> = Vec::new();
            for (n, v) in d.pairs.iter() {
                match pairs.iter_mut().find(|(k, _)| k == n) { Some(p) => p.1 = s(v), None => pairs.push((n.clone(), s(v))) }
            }
            put(if d.witness { "witness" } else { "counterexample" }, J::O(pairs));
        }
        if !d.evidence.is_empty() { put("evidence", s(&d.evidence)); }
        if !d.reason.is_empty() { put("reason", s(&d.reason)); }
    }
    put("message", s(&d.message));
    J::O(kv)
}

fn shown(r: &Report) -> impl Iterator<Item = &Diagnostic> {
    r.diags.iter().filter(|d| d.severity == "error" || !d.file.starts_with("stdlib/"))
}

// ---------- the commands ----------

fn run(a: Vec<String>) -> i32 {
    if a.len() < 2 || (a[0] != "check" && a[0] != "build") { eprint!("{}", USAGE); return 2; }
    let (command, path) = (a[0].clone(), a[1].clone());
    let opts = &a[2..];
    let opt = |name: &str| opts.iter().position(|x| x == name).and_then(|k| opts.get(k + 1)).cloned();
    let flag = |name: &str| opts.iter().any(|x| x == name);
    if flag("--skip-proofs") && command != "build" {
        eprintln!("error: --skip-proofs is for build only: a check that proves nothing would say nothing"); return 2;
    }
    let msbuild = opt("--format").as_deref() == Some("msbuild");
    let skip_proofs = flag("--skip-proofs");
    let target = opt("--target").unwrap_or("python".to_string());
    if !["python", "csharp", "rust"].contains(&target.as_str()) {
        eprintln!("error: unknown target '{}' (python, csharp or rust)", target); return 2;
    }
    let big = opt("--int").as_deref() == Some("big");
    let mut lang = csharp::latest_lang_version();
    if target == "csharp" {
        if let Some(v) = opt("--csharp-version") {
            match csharp::parse_lang_version(&chars(&v)) {
                option::Result__nat__string::Err { f0 } => { eprintln!("error: {}", text(&f0)); return 2; }
                option::Result__nat__string::Ok { f0 } => lang = f0,
            }
        }
    }
    let timeout: i64 = match opt("--timeout").unwrap_or("10".to_string()).parse::<i64>() {
        Ok(t) => t * 1000,
        Err(_) => { eprintln!("error: --timeout takes a number of seconds"); return 2; }
    };
    // --skip-proofs proves nothing: no solver needed
    let exe = if skip_proofs { String::new() } else { match find_z3(opt("--z3")) {
        Some(z) => z,
        None => { eprintln!("error: z3 not found; set QUOD_Z3, put it on the PATH, or pass --z3 PATH"); return 2; }
    } };
    let log = opt("--smt-log").map(|f| std::fs::File::create(f).unwrap());
    if !std::path::Path::new(&path).is_file() { eprintln!("error: no file {}", path); return 2; }
    let json = flag("--json");
    let z3: Rc<RefCell<dyn Z3>> = Rc::new(RefCell::new(Native { exe, sessions: BTreeMap::new(), log }));
    let budget: i64 = match opt("--budget").unwrap_or("300".to_string()).parse::<i64>() {
        Ok(b) => b,
        Err(_) => { eprintln!("error: --budget takes a number of seconds"); return 2; }
    };
    let settings = driver::Settings { budget, only: if command == "check" { opt("--function") } else { None },
        cache: if flag("--reverify") { None } else { proof_cache(&path) }, version: VERSION.to_string(), skip_proofs };
    let r = driver::verify_with(&sources(&path), z3, timeout, flag("--require-contracts"), &settings);
    if let Some(why) = &r.failure { eprintln!("error: {}", why); return 2; }
    let ok = r.loaded && !r.diags.iter().any(|d| d.severity == "error");
    if json {
        let mut out = vec![("file".to_string(), J::S(path.clone())), ("verified".to_string(), J::B(ok)),
            ("diagnostics".to_string(), J::A(shown(&r).map(diag_json).collect()))];
        if r.loaded {
            out.push(("proved".to_string(), J::I(r.proved)));
            out.push(("determined".to_string(), J::I(r.determined)));
            out.push(("withContract".to_string(), J::I(r.with_contract)));
        }
        let mut s = String::new();
        dump(&J::O(out), 0, &mut s);
        println!("{}", s);
    } else {
        for d in shown(&r) { if d.severity != "info" { eprintln!("{}", if msbuild { driver::build_text_of_diag(d) } else { driver::text_of_diag(d) }); } }
    }
    if !r.loaded {
        if !json { eprintln!("rejected: the program does not load or type-check"); }
        return 1;
    }
    if command == "check" {
        if !json {
            if ok { println!("verified: {}", driver::summary(&r)); } else { eprintln!("rejected: {}", driver::summary(&r)); }
        }
        return if ok { 0 } else { 1 };
    }
    if !ok {
        eprintln!("not built: {}. Fix the proofs, or build with quod build --runtime-checks", driver::summary(&r));
        return 1;
    }
    build(&r, &path, opt("-o"), opt("--output-file"), skip_proofs, &target, big, csharp::Options {
        namespace: chars(&opt("--namespace").unwrap_or("Quod.Generated".to_string())),
        all_requires: opt("--check-requires").as_deref() == Some("all"), lang, big })
}

fn build(r: &Report, path: &str, out: Option<String>, output_file: Option<String>, skip_proofs: bool, target: &str, big: bool, cs: csharp::Options) -> i32 {
    let prog = r.program.as_ref().unwrap();
    let imported: Vec<String> = codegen::imported_modules(prog).iter().map(|m| text(m)).collect();
    let caps: Vec<&str> = imported.iter().map(|m| m.as_str()).filter(|m| CAPABILITIES.contains(m)).collect();
    if !caps.is_empty() {
        eprintln!("not built: the runtime of {} is not written in Quod; build it with quod build", caps.join(", "));
        return 1;
    }
    let out_dir = out.unwrap_or_else(|| {
        let abs = std::path::absolute(path).unwrap();
        abs.parent().unwrap().display().to_string()
    });
    std::fs::create_dir_all(&out_dir).unwrap();
    let base = std::path::Path::new(path).file_name().unwrap().to_string_lossy().into_owned();
    let name = base.strip_suffix(".quod").unwrap_or(&base).to_string();
    let summary = driver::summary(r);
    let version = chars(VERSION);
    let mut files: Vec<(String, String)> = Vec::new();
    if target == "python" {
        let mut mods = vec![(String::new(), base.clone())];
        mods.extend(imported.iter().map(|m| (m.clone(), format!("{}.quod", m))));
        for (m, source) in mods {
            let code = codegen::module_code(prog, &chars(&m), &chars(&source), &version, &chars("proved"));
            files.push((format!("{}.py", if m.is_empty() { &name } else { &m }), text(&code)));
        }
    } else {
        let why = if target == "csharp" { csharp::collision(&chars(path), prog) } else { rust::collision(&chars(path), prog) };
        if !why.is_empty() { eprintln!("{}", text(&why)); return 1; }
        let mut mods = vec![(String::new(), path.to_string())];
        mods.extend(imported.iter().map(|m| (m.clone(), format!("{}.quod", m))));
        for (m, source) in mods {
            let built = if target == "csharp" { csharp::module_csharp(prog, &chars(path), &chars(&m), &chars(&source), &cs, &version) }
                else { rust::module_rust(prog, &chars(path), &chars(&m), &chars(&source), big, &version) };
            match built {
                option::Result__string__string::Err { f0 } => { eprintln!("{}", text(&f0)); return 1; }
                option::Result__string__string::Ok { f0 } => {
                    let file = if target == "csharp" { csharp::output_file(&chars(&source)) } else { rust::output_file(&chars(&source)) };
                    files.push((text(&file), text(&f0)));
                }
            }
        }
    }
    // --output-file: the program's file itself, the imported modules beside it with the names of the caller's
    // convention (Quod.Build: `name.g.cs`)
    let written = output_file.clone().unwrap_or_else(|| join(&out_dir, &files[0].0));
    let written_dir = std::path::absolute(&written).unwrap().parent().unwrap().display().to_string();
    std::fs::create_dir_all(&written_dir).unwrap();
    std::fs::write(&written, &files[0].1).unwrap();
    for ((file, code), m) in files.iter().zip([String::new()].iter().chain(imported.iter())).skip(1) {
        let name = if output_file.is_some() { format!("{}.g.cs", m) } else { file.clone() };
        std::fs::write(join(&written_dir, &name), code).unwrap();
    }
    if skip_proofs { println!("built {} WITHOUT PROOFS (--skip-proofs): nothing was proved this time", written); }
    else { println!("built {} ({})", written, summary); }
    0
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    // the compiler recurses deeply: a large stack, as selfquod.py gives its thread
    let code = std::thread::Builder::new().stack_size(1 << 30).spawn(move || run(a)).unwrap().join().unwrap();
    std::process::exit(code);
}
