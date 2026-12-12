// `quod mcp`: the Model Context Protocol server of Mcp.fs, on stdin/stdout. JSON-RPC 2.0, one message per
// line; the tools quod_check, quod_build, quod_run and quod_reference, with the texts and the JSON of the
// F# quod. Tool calls run one at a time on a worker thread, so that ping, tools/list and the resources are
// answered at once during a long check, and notifications/cancelled stops the call it names (its z3 is
// killed, and no response is sent). A call that gives a progressToken is told after each function.

use std::cell::RefCell;
use std::collections::HashMap;
use std::io::{BufRead, Write};
use std::process::Child;
use std::rc::Rc;
use std::sync::{atomic::{AtomicBool, Ordering}, mpsc, Arc, Mutex};

use super::json::{self, Json};
use super::{chars, codegen, contract, csharp, driver, find_z3, option, proof_cache, read, reference, sources_of, text};
use super::{Diagnostic, Native, Opts, Report, Z3, VERSION};
use quodself::eval::{self, Value};
use quodself::quod::quod_rt::{Int, Map, Seq, Set};
use quodself::typed::{self, Ty};

const PROTOCOL_VERSIONS: [&str; 3] = ["2025-06-18", "2025-03-26", "2024-11-05"];

/// The time budget of a check through the server, unless `quod mcp --budget` says otherwise
const DEFAULT_BUDGET: i64 = 60;

/// What the server was started with
struct Server { z3: Option<String>, timeout: i64, budget: i64, require_contracts: bool, lock: Option<String> }

/// What a tool call may be told from outside: its progress, and that it is cancelled
struct Call { progress: Option<Rc<dyn Fn(f64, i64, &str)>>, cancel: Arc<AtomicBool>, children: Arc<Mutex<Vec<Child>>> }

/// The result of a tool: a text for the agent, the same facts as JSON, and whether it is an error
struct ToolResult { text: String, structured: Json, is_error: bool }

/// A tool that could not do its job (Mcp.ToolError): its message
type Tool = Result<ToolResult, String>;

fn s(x: &str) -> Json { Json::Str(x.to_string()) }
fn obj(kv: Vec<(&str, Json)>) -> Json { Json::Obj(kv.into_iter().map(|(k, v)| (k.to_string(), v)).collect()) }
fn num(n: i64) -> Json { Json::Num(n.to_string()) }

fn str_arg(args: &Json, name: &str) -> Option<String> { args.get(name).and_then(|v| v.str()).map(|v| v.to_string()) }
fn int_arg(args: &Json, name: &str) -> Option<i64> { args.get(name).and_then(|v| v.int()) }
fn bool_arg(args: &Json, name: &str) -> bool { args.get(name) == Some(&Json::Bool(true)) }

/// The program of a tool call: `source` (the text) or `path` (a file). The name is what diagnostics show.
fn program(args: &Json) -> Result<(String, String), String> {
    match (str_arg(args, "source"), str_arg(args, "path")) {
        (Some(_), Some(_)) => Err("give 'source' or 'path', not both: the verdict would be on one of them only".to_string()),
        (Some(src), _) => Ok((str_arg(args, "file_name").unwrap_or("input.quod".to_string()), src)),
        (None, Some(p)) if std::path::Path::new(&p).is_file() => { let t = read(&p); Ok((p, t)) }
        (None, Some(p)) => Err(format!("file not found: {} (relative to {})", p,
            std::env::current_dir().map(|d| d.display().to_string()).unwrap_or_default())),
        (None, None) => Err("give the program as 'source' (its text) or 'path' (a file)".to_string()),
    }
}

// ---------- diagnostics ----------

/// Diagnostics.writeDiagnostic
pub(super) fn diagnostic(d: &Diagnostic) -> Json {
    let mut kv = vec![("file", s(&d.file))];
    if !d.fn_name.is_empty() { kv.push(("fn", s(&d.fn_name))); }
    kv.extend([("line", num(d.line)), ("col", num(d.col)), ("endLine", num(d.end_line)), ("endCol", num(d.end_col)),
        // the F# names: a parse error is of kind syntax, an error of loading or typing has the status error, Info is a note
        ("kind", s(if d.kind == "parse" { "syntax" } else { &d.kind })),
        ("status", s(if d.form == 0 && d.status.is_empty() { "error" } else { &d.status })),
        ("severity", s(if d.severity == "info" { "note" } else { &d.severity }))]);
    if !d.property.is_empty() { kv.push(("property", s(&d.property))); }
    if !d.pairs.is_empty() {
        let pairs = Json::Obj(d.pairs.iter().map(|(n, v)| (n.clone(), s(v))).collect());
        kv.push((if d.kind == "completeness" { "witness" } else { "counterexample" }, pairs));
    }
    if !d.evidence.is_empty() { kv.push(("evidence", s(&d.evidence))); }
    if !d.reason.is_empty() { kv.push(("reason", s(&d.reason))); }
    kv.push(("message", s(&d.message)));
    obj(kv)
}

fn shown(ds: &[Diagnostic]) -> Vec<&Diagnostic> {
    ds.iter().filter(|d| d.severity == "error" || !d.file.replace('\\', "/").starts_with("stdlib/")).collect()
}

fn diagnostics(ds: &[Diagnostic]) -> Json { Json::Arr(shown(ds).into_iter().map(diagnostic).collect()) }

/// The diagnostics as the command line prints them (notes are in the summary)
fn report_text(ds: &[Diagnostic]) -> String {
    shown(ds).into_iter().filter(|d| d.severity != "info").map(driver::text_of_diag).collect::<Vec<_>>().join("\n")
}

/// The summary line, followed by the version of quod that produced it
fn stamped(line: &str) -> String { format!("{} [quod {}]", line, VERSION) }

/// The modules a verdict rests on, and where each came from
fn modules_of(file: &str, prog: &typed::TProgram) -> Vec<(String, String)> {
    let dir = std::path::absolute(file).ok().and_then(|p| p.parent().map(|d| d.to_path_buf())).unwrap_or_default();
    codegen::imported_modules(prog).iter().map(|m| {
        let p = dir.join(format!("{}.quod", text(m)));
        (text(m), if p.is_file() { p.display().to_string() } else { "standard library".to_string() })
    }).collect()
}

fn modules_line(modules: &[(String, String)]) -> String {
    if modules.is_empty() { String::new() }
    else { format!("\nmodules: {}", modules.iter().map(|(m, from)| format!("{} ({})", m, from)).collect::<Vec<_>>().join(", ")) }
}

fn modules_json(modules: &[(String, String)]) -> Json { Json::Obj(modules.iter().map(|(m, from)| (m.clone(), s(from))).collect()) }

// ---------- checking ----------

/// Pipeline.check: the report, or the failure that stopped it (no z3, no such function)
fn verify(server: &Server, call: &Call, args: &Json, file: &str, src: &str, only: Option<String>, skip_proofs: bool) -> Result<Report, String> {
    let timeout = int_arg(args, "timeout").unwrap_or(server.timeout);
    let budget = int_arg(args, "budget").unwrap_or(server.budget);
    let exe = if skip_proofs { String::new() } else { find_z3(server.z3.clone()).unwrap_or_default() };
    let mut native = Native::new(exe.clone(), None);
    native.children = call.children.clone();
    native.cancel = Some(call.cancel.clone());
    let z3: Rc<RefCell<dyn Z3>> = Rc::new(RefCell::new(native));
    // a program given as a file: its imported modules proved earlier, and unchanged, are not proved again
    let cache = match str_arg(args, "path") { Some(p) if std::path::Path::new(&p).is_file() && !skip_proofs => proof_cache(&p), _ => None };
    let settings = driver::Settings { budget, only, cache, version: VERSION.to_string(), skip_proofs,
        progress: call.progress.clone(), cancel: Some(call.cancel.clone()), lock: server.lock.clone(), z3_missing: !skip_proofs && exe.is_empty() };
    let r = driver::verify_with(&sources_of(file, src.to_string()), z3, timeout * 1000, server.require_contracts, &settings);
    match &r.failure { Some(why) => Err(why.clone()), None => Ok(r) }
}

fn errors(r: &Report) -> Vec<&Diagnostic> { r.diags.iter().filter(|d| d.severity == "error").collect() }

/// Sealed contracts that differ are told as such, not as syntax or type errors
fn sealed_only(ds: &[Diagnostic]) -> bool { !ds.is_empty() && ds.iter().all(|d| d.status.starts_with("sealed-")) }

/// Pipeline.withSealNote: the summary line followed by what it says of the seal, if a lock applies
pub(super) fn with_seal_note(r: &Report, line: String) -> String {
    match &r.seal_note { Some(note) => format!("{}; {}", line, note), None => line }
}

fn check(server: &Server, call: &Call, args: &Json) -> Tool {
    let (file, src) = program(args)?;
    let r = verify(server, call, args, &file, &src, str_arg(args, "function"), false)?;
    if !r.loaded {
        let line = stamped(&if sealed_only(&r.diags) { format!("rejected: {} sealed contract(s) changed; nothing was proved", r.diags.len()) }
            else { format!("rejected: {} syntax or type error(s); nothing was proved", r.diags.len()) });
        return Ok(ToolResult { text: format!("{}\n{}", report_text(&r.diags), line),
            structured: obj(vec![("verified", Json::Bool(false)), ("summary", s(&line)), ("diagnostics", diagnostics(&r.diags))]), is_error: false });
    }
    let ok = errors(&r).is_empty();
    let line = stamped(&with_seal_note(&r, format!("{}: {}", if ok { "verified" } else { "rejected" }, driver::summary(&r))));
    let report = report_text(&r.diags);
    let modules = modules_of(&file, r.program.as_ref().unwrap());
    Ok(ToolResult { text: format!("{}{}", if report.is_empty() { line.clone() } else { format!("{}\n{}", report, line) }, modules_line(&modules)),
        structured: obj(vec![("verified", Json::Bool(ok)), ("summary", s(&line)), ("modules", modules_json(&modules)), ("diagnostics", diagnostics(&r.diags))]),
        is_error: false })
}

fn build(server: &Server, call: &Call, args: &Json) -> Tool {
    let target = str_arg(args, "target").unwrap_or("python".to_string());
    if !["python", "csharp", "rust"].contains(&target.as_str()) { return Err(format!("unknown target '{}' (python, csharp or rust)", target)); }
    let big = str_arg(args, "int").as_deref() == Some("big");
    let mut lang = csharp::latest_lang_version();
    if target == "csharp" {
        if let Some(v) = str_arg(args, "csharp_version") {
            match csharp::parse_lang_version(&chars(&v)) {
                option::Result__nat__string::Err { f0 } => return Err(text(&f0)),
                option::Result__nat__string::Ok { f0 } => lang = f0,
            }
        }
    }
    let cs = csharp::Options { namespace: chars(&str_arg(args, "namespace").unwrap_or("Quod.Generated".to_string())),
        all_requires: str_arg(args, "check_requires").as_deref() == Some("all"), lang, big };
    let (file, src) = program(args)?;
    let not_built = |why0: &str, ds: &[Diagnostic]| -> Tool {
        let why = stamped(why0);
        let report = report_text(ds);
        Ok(ToolResult { text: if report.is_empty() { why.clone() } else { format!("{}\n{}", report, why) },
            structured: obj(vec![("built", Json::Bool(false)), ("summary", s(&why)), ("diagnostics", diagnostics(ds))]), is_error: false })
    };
    let r = verify(server, call, args, &file, &src, None, false)?;
    if !r.loaded {
        return not_built(&format!("not built: {} {}", r.diags.len(), if sealed_only(&r.diags) { "sealed contract(s) changed" } else { "syntax or type error(s)" }), &r.diags);
    }
    let unproved = match super::unproved_of(&r, bool_arg(args, "runtime_checks")) { Ok(u) => u, Err(why) => return not_built(&why, &r.diags) };
    let prog = r.program.as_ref().unwrap();
    let files = match super::generated(prog, &file, &target, big, &cs, &unproved) { Ok(f) => f, Err(why) => return not_built(&why, &r.diags) };
    let line = stamped(&with_seal_note(&r, format!("built ({}){}", driver::summary(&r),
        if unproved.is_empty() { String::new() } else { format!("; not fully proved, contracts checked at run time in: {}", unproved.join(", ")) })));
    let code = files[0].2.clone();
    let mut parts = vec![line.clone(), code.clone()];
    parts.extend(files.iter().skip(1).map(|(_, m, t)| format!("--- module {} ---\n\n{}", m, t)));
    let modules = modules_of(&file, prog);
    Ok(ToolResult { text: parts.join("\n\n"),
        structured: obj(vec![("built", Json::Bool(true)), ("summary", s(&line)), ("language", s(&target)), ("code", s(&code)),
            ("modules", modules_json(&modules)),
            ("imported", Json::Obj(files.iter().skip(1).map(|(_, m, t)| (m.clone(), s(t))).collect())),
            ("runtime_checked", Json::Arr(unproved.iter().map(|f| s(f)).collect())), ("diagnostics", diagnostics(&r.diags))]),
        is_error: false })
}

// ---------- running one function ----------

fn is_text(xs: &Seq<Value>) -> bool { !xs.is_empty() && xs.iter().all(|x| matches!(x, Value::VChar { .. })) }

fn text_of(v: &Value) -> String {
    match v { Value::VSeq { f0 } => f0.iter().filter_map(|c| match c { Value::VChar { f0 } => char_of(f0), _ => None }).collect(), _ => String::new() }
}

fn char_of(n: &Int) -> Option<char> { n.to_string().parse::<u32>().ok().and_then(char::from_u32) }

/// Mcp.writeValue
fn value_json(v: &Value) -> Json {
    match v {
        Value::VInt { f0 } => { let t = f0.to_string(); if t.parse::<i64>().is_ok() { Json::Num(t) } else { Json::Str(t) } }
        Value::VBool { f0 } => Json::Bool(*f0),
        Value::VChar { f0 } => Json::Str(char_of(f0).map(|c| c.to_string()).unwrap_or_default()),
        Value::VData { f0, f1 } => {
            let name = text(f0);
            match (name.as_str(), f1.as_slice()) {
                ("files.Files", [Value::VMap { f0: ks, f1: vs }]) => Json::Obj(ks.iter().zip(vs.iter()).map(|(k, x)| (text_of(k), Json::Str(text_of(x)))).collect()),
                ("console.Console", [lines, _]) => value_json(lines),
                ("net.Net", [sent, _]) => value_json(sent),
                ("process.Process", [runs, started, sent, _, _]) =>
                    Json::Obj(vec![("runs".to_string(), value_json(runs)), ("started".to_string(), value_json(started)), ("sent".to_string(), value_json(sent))]),
                ("clock.Clock" | "rand.Rand", [n]) => value_json(n),
                _ => Json::Arr(std::iter::once(Json::Str(name.clone())).chain(f1.iter().map(value_json)).collect()),
            }
        }
        Value::VSeq { f0 } if is_text(f0) => Json::Str(text_of(v)),
        Value::VSeq { f0 } | Value::VTuple { f0 } | Value::VSet { f0 } => Json::Arr(f0.iter().map(value_json).collect()),
        Value::VMap { f0, f1 } => Json::Arr(f0.iter().zip(f1.iter()).map(|(k, x)| Json::Arr(vec![value_json(k), value_json(x)])).collect()),
    }
}

fn string_ty() -> Ty { Ty::TSeq { f0: std::rc::Rc::new(Ty::TChar) } }

/// Mcp.writeTyped: a string is a string, the empty one too
fn typed_json(t: &Ty, v: &Value) -> Json {
    match (t, v) {
        (Ty::TSeq { f0 }, Value::VSeq { f0: xs }) if **f0 == Ty::TChar => if xs.is_empty() { s("") } else { value_json(v) },
        (Ty::TSeq { f0 }, Value::VSeq { f0: xs }) => Json::Arr(xs.iter().map(|x| typed_json(f0, x)).collect()),
        (Ty::TTuple { f0 }, Value::VTuple { f0: xs }) if f0.len() == xs.len() => Json::Arr(f0.iter().zip(xs.iter()).map(|(t, x)| typed_json(t, x)).collect()),
        (Ty::TData { f0 }, Value::VData { f0: n, f1 }) if text(f0) == "console.Console" && n == f0 && f1.len() == 2 =>
            typed_json(&Ty::TSeq { f0: std::rc::Rc::new(string_ty()) }, &f1[0]),
        (Ty::TData { f0 }, Value::VData { f0: n, f1 }) if text(f0) == "net.Net" && n == f0 && f1.len() == 2 =>
            typed_json(&Ty::TSeq { f0: std::rc::Rc::new(Ty::TTuple { f0: vec![string_ty(), string_ty(), string_ty()].into_iter().collect() }) }, &f1[0]),
        (Ty::TData { f0 }, Value::VData { f0: n, f1 }) if text(f0) == "process.Process" && n == f0 && f1.len() == 5 => {
            let seq = |t: Ty| Ty::TSeq { f0: std::rc::Rc::new(t) };
            let tup = |ts: Vec<Ty>| Ty::TTuple { f0: ts.into_iter().collect() };
            Json::Obj(vec![
                ("runs".to_string(), typed_json(&seq(tup(vec![string_ty(), seq(string_ty()), string_ty()])), &f1[0])),
                ("started".to_string(), typed_json(&seq(tup(vec![string_ty(), seq(string_ty())])), &f1[1])),
                ("sent".to_string(), typed_json(&seq(tup(vec![Ty::TInt, string_ty()])), &f1[2])),
            ])
        }
        _ => value_json(v),
    }
}

fn value_text(v: &Value) -> String { text(&eval::value_text(&Int::from(1000000000), v)) }

/// "an int", "a nat", "a seq<int>": a type in a sentence
fn a_type(t: &Ty) -> String { let tt = text(&codegen::ty_text(t)); format!("{} {}", if tt.starts_with('i') { "an" } else { "a" }, tt) }

/// The line and column of a position of the source (1-based)
fn line_col(src: &[char], at: usize) -> (i64, i64) {
    let at = at.min(src.len());
    let line = 1 + src[..at].iter().filter(|c| **c == '\n').count() as i64;
    let start = src[..at].iter().rposition(|c| *c == '\n').map(|k| k + 1).unwrap_or(0);
    (line, (at - start) as i64 + 1)
}

/// Run one function on given arguments with the evaluator, checking every obligation on the way
fn run(server: &Server, call: &Call, args: &Json) -> Tool {
    let (file, src) = program(args)?;
    let name = str_arg(args, "function").ok_or("give the 'function' to run".to_string())?;
    let r = verify(server, call, args, &file, &src, None, true)?;
    let prog = match &r.program {
        Some(p) if r.loaded => p,
        _ => {
            let typing = r.diags.iter().any(|d| d.kind == "type");
            let what = if typing { "does not type-check" } else { "does not parse or import" };
            return Err(format!("the program {}:\n{}", what, report_text(&r.diags)));
        }
    };
    let f = match prog.fns.iter().find(|f| text(&f.name) == name) {
        Some(f) => f,
        None => return Err(format!("no function '{}' (there are: {})", name, prog.fns.iter().map(|f| text(&f.name)).collect::<Vec<_>>().join(", "))),
    };
    let given: Vec<Json> = args.get("args").map(|a| a.items().to_vec()).unwrap_or_default();
    if given.len() != f.params.len() {
        return Err(format!("'{}' takes {} argument(s): {}", name, f.params.len(),
            f.params.iter().map(|p| format!("{}: {}", text(&p.name), text(&codegen::ty_text(&p.ty)))).collect::<Vec<_>>().join(", ")));
    }
    let mut values: Vec<Value> = Vec::new();
    for (p, x) in f.params.iter().zip(given.iter()) {
        match contract::read_value(&p.ty, x) {
            Some(v) => values.push(v),
            None => return Err(format!("argument '{}' is not {}: {}", text(&p.name), a_type(&p.ty), json::compact(x))),
        }
    }
    let plain = contract::Evaluator::new(prog, false, 1000000);
    let env: Map<Seq<char>, Value> = f.params.iter().map(|p| p.name.clone()).zip(values.iter().cloned()).collect();
    let outcome = |status: &str, text: String, extra: Vec<(&str, Json)>| -> Tool {
        let mut kv = vec![("status", s(status))];
        kv.extend(extra);
        Ok(ToolResult { text, structured: obj(kv), is_error: false })
    };
    if let Some((p, v)) = f.params.iter().zip(values.iter()).find(|(p, v)| !plain.fits(&p.ty, v)) {
        return outcome("invalid-input", format!("argument '{}' = {} is not {}", text(&p.name), value_text(v), a_type(&p.ty)), vec![]);
    }
    if let Some((k, e)) = f.pre.iter().enumerate().find(|(_, e)| plain.holds(e, &env) != Some(true)) {
        return outcome("requires-false", format!("the requires #{} does not hold for these arguments: {}", k + 1, text(&quodself::typecheck::etext(&plain.cx.data, e))),
            vec![("requires", num(k as i64 + 1))]);
    }
    let checking = contract::Evaluator::new(prog, true, 1000000);
    let vs: Seq<Value> = values.iter().cloned().collect();
    let ev0 = eval::fresh();
    match eval::run(&checking.cx, &Int::from(1000000000), f, &vs, &ev0) {
        eval::R::Ok { f0: v, .. } | eval::R::Returned { f0: v, .. } => {
            let shown = if f.ret == string_ty() && matches!(&v, Value::VSeq { f0 } if f0.is_empty()) { "\"\"".to_string() } else { value_text(&v) };
            outcome("ok", format!("{} returns {}", name, shown), vec![("result", typed_json(&f.ret, &v))])
        }
        eval::R::Broken { f0: label, f1: start, .. } => {
            let label = text(&label);
            // what was broken: the clause of a postcondition, else the source line; and for a postcondition, the value returned
            let ensures = label.strip_prefix("postcondition (ensures #").and_then(|n| n.trim_end_matches(')').parse::<usize>().ok())
                .filter(|k| *k >= 1 && *k <= f.post.len());
            let returned = ensures.and_then(|_| match eval::run(&plain.cx, &Int::from(1000000000), f, &vs, &ev0) {
                eval::R::Ok { f0, .. } | eval::R::Returned { f0, .. } => Some(f0),
                _ => None,
            });
            let src_chars: Vec<char> = src.replace("\r\n", "\n").chars().collect();
            let (line, col) = line_col(&src_chars, start.to_string().parse::<usize>().unwrap_or(0));
            let what = match ensures {
                Some(k) => text(&quodself::typecheck::etext(&plain.cx.data, &f.post[k - 1])),
                None => src.replace("\r\n", "\n").split('\n').nth((line - 1) as usize).unwrap_or("").trim().to_string(),
            };
            let call_text = format!("{}({})", name, values.iter().map(value_text).collect::<Vec<_>>().join(", "));
            let t = format!("{}({},{}): {}{}{} fails: `{}`", file, line, col, call_text,
                match &returned { Some(v) => format!(" returned {}, but ", value_text(v)), None => ": ".to_string() }, label, what);
            let mut extra = vec![("property", s(&label)), ("text", s(&what))];
            if let Some(v) = &returned { extra.push(("returned", value_json(v))); }
            extra.push(("line", num(line)));
            extra.push(("col", num(col)));
            outcome("violation", t, extra)
        }
        eval::R::Cannot { f0: why, .. } => {
            let why = text(&why);
            outcome("not-evaluated", format!("could not run '{}': {}", name, why), vec![("reason", s(&why))])
        }
    }
}

fn reference_tool(args: &Json) -> Tool {
    let t = reference::text(str_arg(args, "section"))?;
    Ok(ToolResult { text: t.clone(), structured: obj(vec![("reference", s(&t))]), is_error: false })
}

// ---------- the protocol ----------

const PROGRAM_PROPERTIES: &str = concat!(
    "\"source\": {\"type\": \"string\", \"description\": \"The Quod program, as text\"},",
    "\"path\": {\"type\": \"string\", \"description\": \"Or a .quod file: an absolute path, or one relative to the server's working directory (the folder the client started it in; a file not found names it)\"},",
    "\"file_name\": {\"type\": \"string\", \"description\": \"The name shown in diagnostics when 'source' is given\"}");

const BUDGET_PROPERTIES: &str = concat!(
    "\"timeout\": {\"type\": \"integer\", \"description\": \"Seconds per proof obligation (default 10)\"},",
    "\"budget\": {\"type\": \"integer\", \"description\": \"Seconds for the whole check (default 60, 0 for none): obligations left when it is used up are reported as not attempted\"}");

/// name, description, input schema
fn tools() -> Vec<(&'static str, String, String)> {
    vec![
        ("quod_check",
         concat!("Check a Quod program: types, proofs of every contract with the z3 solver, and completeness (each contract must determine its result). ",
            "Before the solver, each function runs on small inputs: a broken obligation comes with a confirmed counterexample. ",
            "Returns the diagnostics and a summary line that starts with 'verified' or 'rejected'. Fix the program until it is verified.").to_string(),
         format!("{{\"type\": \"object\", \"properties\": {{{},{},\"function\": {{\"type\": \"string\", \"description\": \"Prove this function only (lib.f for one of module lib), the others taken as proved: quicker while working on one function of a large program. The summary says so; check the whole program at the end\"}}}}}}",
            PROGRAM_PROPERTIES, BUDGET_PROPERTIES)),
        ("quod_build",
         concat!("Check a Quod program, then generate its Python module or C# class (returned as text, no file is written). Only a verified program is built, ",
            "unless runtime_checks is true: the contracts that are not proved are then checked at run time (an underspecified contract still blocks the build).").to_string(),
         format!(concat!("{{\"type\": \"object\", \"properties\": {{{},{}",
            ",\"target\": {{\"type\": \"string\", \"enum\": [\"python\", \"csharp\", \"rust\"]}}, \"runtime_checks\": {{\"type\": \"boolean\"}}, ",
            "\"namespace\": {{\"type\": \"string\", \"description\": \"C#: the namespace of the class\"}}, ",
            "\"check_requires\": {{\"type\": \"string\", \"enum\": [\"all\"], \"description\": \"Also check the quantified requires when a public function is called\"}},",
            "\"csharp_version\": {{\"type\": \"string\", \"description\": \"The C# the generated code is written in (target csharp): 7.3 for .NET Framework 4.7.2, or 8 to 14; latest by default\"}}, ",
            "\"int\": {{\"type\": \"string\", \"enum\": [\"64\", \"big\"], \"description\": \"Quod's int in the generated code (target csharp): 64, a checked 64-bit integer whose overflow throws (default), or big, exact at any size (BigInteger)\"}}}}}}"),
            PROGRAM_PROPERTIES, BUDGET_PROPERTIES)),
        ("quod_run",
         concat!("Run one function of a Quod program on given arguments, checking every assertion, invariant, bound and contract on the way, without the solver. ",
            "Integers are JSON numbers (or strings for big ones), sequences and tuples are arrays. Returns the result, or the obligation that fails, with its text (and the value returned, for a postcondition).").to_string(),
         format!("{{\"type\": \"object\", \"properties\": {{{},\"function\": {{\"type\": \"string\"}}, \"args\": {{\"type\": \"array\", \"description\": \"One JSON value per parameter, in order\"}}}}, \"required\": [\"function\"]}}",
            PROGRAM_PROPERTIES)),
        ("quod_reference",
         concat!("The Quod language reference: syntax, types, contracts, lemmas, verification, completeness, diagnostics, command line. ",
            "Read it before writing Quod. Give a section title (e.g. 'Hints and lemmas', 'Contract style') to get only that section.").to_string(),
         "{\"type\": \"object\", \"properties\": {\"section\": {\"type\": \"string\"}}}".to_string()),
    ]
}

const INSTRUCTIONS: &str = concat!(
    "Quod is a language in which every function carries a contract that the compiler proves, and every contract must determine its result. ",
    "To write a function in Quod: read quod_reference once, write the program, call quod_check until it says 'verified' ",
    "(a counterexample shows the inputs that break the code or the contract), then quod_build to get the Python module.");

/// Handle one JSON-RPC message; the response to write, if any (notifications get none)
fn handle(server: &Server, call: &Call, line: &str) -> Option<String> {
    let response = |id: Option<&Json>, body: Vec<(&str, Json)>| -> Option<String> {
        let mut kv = vec![("jsonrpc", s("2.0")), ("id", id.cloned().unwrap_or(Json::Null))];
        kv.extend(body);
        Some(json::compact(&obj(kv)))
    };
    let error = |id: Option<&Json>, code: i64, message: &str| response(id, vec![("error", obj(vec![("code", num(code)), ("message", s(message))]))]);
    let root = match json::parse(line) { Ok(r) => r, Err(_) => return error(None, -32700, "parse error") };
    let id = root.get("id");
    let method = root.get("method").and_then(|m| m.str()).unwrap_or("").to_string();
    let params = root.get("params");
    let id = id?; // a notification (initialized, cancelled...): nothing to answer
    let result = |body: Json| response(Some(id), vec![("result", body)]);
    match method.as_str() {
        "initialize" => {
            let asked = params.and_then(|p| p.get("protocolVersion")).and_then(|v| v.str());
            let version = match asked { Some(v) if PROTOCOL_VERSIONS.contains(&v) => v, _ => PROTOCOL_VERSIONS[0] };
            result(obj(vec![("protocolVersion", s(version)),
                ("capabilities", obj(vec![("tools", obj(vec![])), ("resources", obj(vec![]))])),
                ("serverInfo", obj(vec![("name", s("quod")), ("version", s(VERSION))])),
                ("instructions", s(INSTRUCTIONS))]))
        }
        "ping" => result(obj(vec![])),
        "tools/list" => result(obj(vec![("tools", Json::Arr(tools().into_iter().map(|(n, d, schema)|
            obj(vec![("name", s(n)), ("description", Json::Str(d)), ("inputSchema", Json::Raw(schema))])).collect()))])),
        "tools/call" => {
            let name = params.and_then(|p| p.get("name")).and_then(|n| n.str()).map(|n| n.to_string());
            let empty = Json::Obj(vec![]);
            let args = match params.and_then(|p| p.get("arguments")) { Some(a @ Json::Obj(_)) => a, _ => &empty };
            let outcome = match name.as_deref() {
                Some("quod_check") => check(server, call, args),
                Some("quod_build") => build(server, call, args),
                Some("quod_run") => run(server, call, args),
                Some("quod_reference") => reference_tool(args),
                other => return error(Some(id), -32602, &format!("unknown tool: {}", other.unwrap_or("(none)"))),
            };
            let r = outcome.unwrap_or_else(|message| ToolResult { text: message.clone(), structured: obj(vec![("error", s(&message))]), is_error: true });
            result(obj(vec![("content", Json::Arr(vec![obj(vec![("type", s("text")), ("text", Json::Str(r.text))])])),
                ("structuredContent", r.structured), ("isError", Json::Bool(r.is_error))]))
        }
        "resources/list" => result(obj(vec![("resources", Json::Arr(vec![obj(vec![("uri", s("quod://reference")),
            ("name", s("Quod language reference")), ("mimeType", s("text/markdown"))])]))])),
        "resources/read" => {
            let uri = params.and_then(|p| p.get("uri")).and_then(|u| u.str());
            if uri == Some("quod://reference") {
                result(obj(vec![("contents", Json::Arr(vec![obj(vec![("uri", s("quod://reference")), ("mimeType", s("text/markdown")),
                    ("text", Json::Str(reference::text(None).unwrap_or_default()))])]))]))
            } else { error(Some(id), -32002, &format!("resource not found: {}", uri.unwrap_or("(none)"))) }
        }
        m => error(Some(id), -32601, &format!("method not found: {}", m)),
    }
}

/// Serve on stdin/stdout until stdin closes. Logs go to stderr only: stdout is the protocol.
pub fn serve(o: &Opts) -> i32 {
    let server = Server {
        z3: o.z3.clone(),
        timeout: o.timeout.as_deref().and_then(|t| t.parse().ok()).unwrap_or(10),
        budget: o.budget.as_deref().and_then(|b| b.parse().ok()).unwrap_or(DEFAULT_BUDGET),
        require_contracts: o.require_contracts,
        lock: o.lock.clone(),
    };
    let server = Arc::new(server);
    let out = Arc::new(Mutex::new(std::io::stdout()));
    let write = {
        let out = out.clone();
        move |message: &str| { let mut o = out.lock().unwrap(); let _ = o.write_all(format!("{}\n", message).as_bytes()); let _ = o.flush(); }
    };
    // tool calls not answered yet, by the JSON text of their id: to cancel them; the z3 processes of the one that runs
    let pending: Arc<Mutex<HashMap<String, Arc<AtomicBool>>>> = Arc::new(Mutex::new(HashMap::new()));
    let children: Arc<Mutex<Vec<Child>>> = Arc::new(Mutex::new(Vec::new()));
    let (calls, queue) = mpsc::channel::<(String, String, Option<Json>)>();
    let worker = {
        let (server, pending, children, write) = (server.clone(), pending.clone(), children.clone(), write.clone());
        std::thread::Builder::new().stack_size(1 << 30).spawn(move || {
            for (line, id, token) in queue {
                let flag = pending.lock().unwrap().get(&id).cloned();
                let cancel = match flag { Some(c) if !c.load(Ordering::Relaxed) => c, _ => { pending.lock().unwrap().remove(&id); continue; } };
                let progress: Option<Rc<dyn Fn(f64, i64, &str)>> = token.map(|tok| {
                    let write = write.clone();
                    Rc::new(move |d: f64, t: i64, what: &str| write(&json::compact(&obj(vec![("jsonrpc", s("2.0")), ("method", s("notifications/progress")),
                        ("params", obj(vec![("progressToken", tok.clone()), ("progress", Json::Num(format!("{}", d))), ("total", num(t)), ("message", s(what))]))]))))
                        as Rc<dyn Fn(f64, i64, &str)>
                });
                let call = Call { progress, cancel: cancel.clone(), children: children.clone() };
                let response = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| handle(&server, &call, &line))).unwrap_or_else(|_| None);
                if !cancel.load(Ordering::Relaxed) { if let Some(r) = response { write(&r); } }
                pending.lock().unwrap().remove(&id);
                // the processes of this call are done
                for mut c in children.lock().unwrap().drain(..) { let _ = c.kill(); let _ = c.wait(); }
            }
        }).unwrap()
    };
    let idle = Call { progress: None, cancel: Arc::new(AtomicBool::new(false)), children: Arc::new(Mutex::new(Vec::new())) };
    let stdin = std::io::stdin();
    for line in stdin.lock().lines() {
        let line = match line { Ok(l) => l, Err(_) => break };
        if line.trim().is_empty() { continue; }
        let root = match json::parse(&line) { Ok(r) => r, Err(_) => { if let Some(r) = handle(&server, &idle, &line) { write(&r); } continue; } };
        let method = root.get("method").and_then(|m| m.str()).unwrap_or("");
        let id = root.get("id").map(json::compact);
        let params = match root.get("params") { Some(p @ Json::Obj(_)) => Some(p), _ => None };
        let cancelled = params.and_then(|p| p.get("requestId")).map(json::compact);
        let token = params.and_then(|p| p.get("_meta")).and_then(|m| m.get("progressToken")).cloned();
        match (method, id, cancelled) {
            ("notifications/cancelled", _, Some(request)) => {
                if let Some(c) = pending.lock().unwrap().get(&request) {
                    c.store(true, Ordering::Relaxed);
                    for mut ch in children.lock().unwrap().drain(..) { let _ = ch.kill(); let _ = ch.wait(); }
                }
            }
            ("tools/call", Some(id), _) => {
                pending.lock().unwrap().insert(id.clone(), Arc::new(AtomicBool::new(false)));
                let _ = calls.send((line.clone(), id, token));
            }
            _ => { if let Some(r) = handle(&server, &idle, &line) { write(&r); } }
        }
    }
    drop(calls);
    let _ = worker.join();
    0
}
