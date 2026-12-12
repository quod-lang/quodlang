// `quod contract FILE CASES --function NAME` (Mcp.contractCases): a contract evaluated on the
// arguments and results of a JSON file, by the evaluator written in Quod (eval.quod).
use super::json::{self, Json};
use quodself::eval::{self, Value};
use quodself::quod::quod_rt::{Int, Map, Seq, Set};
use quodself::typed::{self, Ty};
use quodself::driver::chars;

fn int_of(raw: &str) -> Option<Int> {
    let t = raw.trim();
    let d = t.strip_prefix('-').unwrap_or(t);
    if d.is_empty() || !d.chars().all(|c| c.is_ascii_digit()) { return None; }
    Some(Int::parse(t))
}

pub fn text_value(s: &str) -> Value { Value::VSeq { f0: s.chars().map(|c| Value::VChar { f0: Int::from(c as i64) }).collect() } }

pub fn data(name: &str, fields: Vec<Value>) -> Value { Value::VData { f0: chars(name), f1: fields.into_iter().collect() } }

fn seq_of(t: Ty) -> Ty { Ty::TSeq { f0: std::rc::Rc::new(t) } }

/// Mcp.readValue: a JSON value as a value of type t, the capabilities given as their models
pub fn read_value(t: &Ty, e: &Json) -> Option<Value> {
    let text = || seq_of(Ty::TChar);
    match (t, e) {
        (Ty::TInt | Ty::TNat | Ty::TI32 | Ty::TI64, Json::Num(n)) => int_of(n).map(|n| Value::VInt { f0: n }),
        (Ty::TInt | Ty::TNat | Ty::TI32 | Ty::TI64, Json::Str(s)) => int_of(s).map(|n| Value::VInt { f0: n }),
        (Ty::TChar, Json::Str(s)) => { let cs: Vec<char> = s.chars().collect(); if cs.len() == 1 { Some(Value::VChar { f0: Int::from(cs[0] as i64) }) } else { None } }
        (Ty::TSeq { f0 }, Json::Str(s)) if **f0 == Ty::TChar => Some(text_value(s)),
        (Ty::TData { f0 }, Json::Arr(_)) if f0.iter().collect::<String>() == "console.Console" =>
            read_value(&seq_of(text()), e).map(|lines| data("console.Console", vec![lines, Value::VSeq { f0: Seq::new() }])),
        (Ty::TData { f0 }, Json::Arr(_)) if f0.iter().collect::<String>() == "net.Net" =>
            read_value(&seq_of(Ty::TTuple { f0: vec![Ty::TInt, text()].into_iter().collect() }), e)
                .map(|replies| data("net.Net", vec![Value::VSeq { f0: Seq::new() }, replies])),
        // a Process is given as what it will get: {"replies": [[0, "output", "error output"]], "answers": [[1, "a line"]]}
        // (both optional): quod_run never runs a program
        (Ty::TData { f0 }, Json::Obj(kv)) if f0.iter().collect::<String>() == "process.Process" => {
            if kv.iter().any(|(k, _)| k != "replies" && k != "answers") { return None; }
            let part = |key: &str, t: Ty| match kv.iter().find(|(k, _)| k == key) { Some((_, x)) => read_value(&t, x), None => Some(Value::VSeq { f0: Seq::new() }) };
            let replies = part("replies", seq_of(Ty::TTuple { f0: vec![Ty::TInt, text(), text()].into_iter().collect() }))?;
            let answers = part("answers", seq_of(Ty::TTuple { f0: vec![Ty::TInt, text()].into_iter().collect() }))?;
            let empty = || Value::VSeq { f0: Seq::new() };
            Some(data("process.Process", vec![empty(), empty(), empty(), replies, answers]))
        }
        (Ty::TData { f0 }, Json::Num(n)) if ["clock.Clock", "rand.Rand"].contains(&f0.iter().collect::<String>().as_str()) =>
            int_of(n).map(|n| data(&f0.iter().collect::<String>(), vec![Value::VInt { f0: n }])),
        (Ty::TData { f0 }, Json::Obj(kv)) if f0.iter().collect::<String>() == "files.Files" => {
            let mut m = Value::VMap { f0: Seq::new(), f1: Seq::new() };
            for (k, v) in kv {
                match v { Json::Str(s) => m = eval::put_entry(&m, &text_value(k), &text_value(s)), _ => return None }
            }
            Some(data("files.Files", vec![m]))
        }
        (Ty::TData { f0 }, Json::Obj(_)) if f0.iter().collect::<String>() == "console.Console" => {
            let lines = |name: &str| match e.get(name) { Some(x) => read_value(&seq_of(text()), x), None => Some(Value::VSeq { f0: Seq::new() }) };
            match (lines("written"), lines("input")) { (Some(w), Some(i)) => Some(data("console.Console", vec![w, i])), _ => None }
        }
        (Ty::TBool, Json::Bool(b)) => Some(Value::VBool { f0: *b }),
        (Ty::TSeq { f0 }, Json::Arr(xs)) => xs.iter().map(|x| read_value(f0, x)).collect::<Option<Seq<Value>>>().map(|f0| Value::VSeq { f0 }),
        (Ty::TSet { f0 }, Json::Arr(xs)) => {
            let items = xs.iter().map(|x| read_value(f0, x)).collect::<Option<Vec<Value>>>()?;
            Some(Value::VSet { f0: items.iter().fold(Seq::new(), |acc, x| eval::add_element(&acc, x)) })
        }
        (Ty::TMap { f0, f1 }, Json::Arr(xs)) => {
            let pair = Ty::TTuple { f0: vec![(**f0).clone(), (**f1).clone()].into_iter().collect() };
            let mut m = Value::VMap { f0: Seq::new(), f1: Seq::new() };
            for x in xs {
                if x.items().len() != 2 { return None; }
                match read_value(&pair, x)? { Value::VTuple { f0: kv } => m = eval::put_entry(&m, &kv[0], &kv[1]), _ => return None }
            }
            Some(m)
        }
        (Ty::TTuple { f0 }, Json::Arr(xs)) if xs.len() == f0.len() =>
            f0.iter().zip(xs).map(|(t, x)| read_value(t, x)).collect::<Option<Seq<Value>>>().map(|f0| Value::VTuple { f0 }),
        _ => None,
    }
}

/// The evaluator on one program, as Eval.Evaluator(fns): not checking, to evaluate contracts
pub struct Evaluator { pub cx: eval::Cx }

impl Evaluator {
    pub fn new(prog: &typed::TProgram, checking: bool, limit: i64) -> Evaluator {
        let data: Map<Seq<char>, typed::Data> = prog.types.iter().map(|d| (d.name.clone(), d.clone())).collect();
        let fns: Map<Seq<char>, typed::TFn> = prog.fns.iter().map(|f| (f.name.clone(), f.clone())).collect();
        Evaluator { cx: eval::Cx { data, fns, checking, depth: Int::from(0), running: Seq::new(), limit: Int::from(limit) } }
    }
    pub fn fits(&self, t: &Ty, v: &Value) -> bool { eval::fits(&self.cx.data, &Int::from(1000000000), t, v) }
    /// Eval.Holds: true or false, or None when it cannot be computed
    pub fn holds(&self, e: &typed::TExpr, env: &Map<Seq<char>, Value>) -> Option<bool> {
        match eval::expr(&self.cx, &Int::from(1000000000), e, env, &eval::fresh()) {
            eval::R::Ok { f0: Value::VBool { f0 }, .. } => Some(f0),
            _ => None,
        }
    }
}

pub fn cases(prog: &typed::TProgram, fname: &str, cases_json: &str) -> Result<String, String> {
    let f = prog.fns.iter().find(|f| f.name.iter().collect::<String>() == fname).ok_or_else(|| format!("no function '{}'", fname))?;
    let ev = Evaluator::new(prog, false, 1000000);
    let doc = json::parse(cases_json).map_err(|e| format!("the cases are not JSON: {}", e))?;
    let verdict = |clauses: &Seq<typed::TExpr>, env: &Map<Seq<char>, Value>| -> Option<bool> {
        let holds: Vec<Option<bool>> = clauses.iter().map(|e| ev.holds(e, env)).collect();
        if holds.contains(&Some(false)) { Some(false) } else if holds.contains(&None) { None } else { Some(true) }
    };
    let b = |v: Option<bool>| match v { Some(x) => Json::Bool(x), None => Json::Null };
    let mut out = Vec::new();
    for case in doc.items() {
        let given = case.get("args").map(|a| a.items().to_vec()).unwrap_or_default();
        let args: Vec<(Seq<char>, Option<Value>)> = f.params.iter().zip(given.iter()).map(|(p, a)| (p.name.clone(), read_value(&p.ty, a))).collect();
        if args.len() != f.params.len() { return Err("a case does not give one argument per parameter".to_string()); }
        if args.iter().any(|(_, a)| a.is_none()) {
            out.push(Json::Obj(vec![("error".to_string(), Json::Str("an argument does not fit its type".to_string()))]));
            continue;
        }
        let env: Map<Seq<char>, Value> = args.iter().map(|(n, a)| (n.clone(), a.clone().unwrap())).collect();
        let fits = f.params.iter().zip(args.iter()).all(|(p, (_, a))| ev.fits(&p.ty, a.as_ref().unwrap()));
        let requires = if fits { verdict(&f.pre, &env) } else { Some(false) };
        let mut results = Vec::new();
        for r in case.get("results").map(|r| r.items().to_vec()).unwrap_or_default() {
            match read_value(&f.ret, &r) {
                Some(v) if ev.fits(&f.ret, &v) => {
                    let mut env2 = env.clone();
                    env2.insert(chars("result"), v);
                    results.push(b(verdict(&f.post, &env2)));
                }
                _ => results.push(Json::Bool(false)),
            }
        }
        out.push(Json::Obj(vec![("requires".to_string(), b(requires)), ("results".to_string(), Json::Arr(results))]));
    }
    Ok(json::compact(&Json::Arr(out)))
}
