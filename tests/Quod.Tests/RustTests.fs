module Quod.Tests.RustTests

open System
open System.Diagnostics
open System.IO
open Xunit
open Quod.Typed
open Quod.Eval
open Quod.Tests.CodegenTests

let private repoRoot =
    let rec up (d: DirectoryInfo) =
        if Directory.Exists(Path.Combine(d.FullName, "bench", "quod")) then d.FullName else up d.Parent
    up (DirectoryInfo AppContext.BaseDirectory)

let private typedOf (src: string) =
    let typed, errs = Quod.Typecheck.check "p.quod" (Quod.Parser.parseProgram "p.quod" src)
    Assert.True(errs.IsEmpty, "type errors: " + String.concat " | " (errs |> List.map (fun d -> d.Message)))
    typed

/// cargo, from the PATH or from where rustup puts it.
let private cargo =
    let home = Path.Combine(Environment.GetFolderPath Environment.SpecialFolder.UserProfile, ".cargo", "bin", (if OperatingSystem.IsWindows() then "cargo.exe" else "cargo"))
    if File.Exists home then home else "cargo"

/// The types the random inputs are drawn from (see randomValue).
let rec private drawable (t: Ty) =
    match t with
    | TyInt | TyNat | TyBool -> true
    | TySeq TyChar -> false
    | TySeq e | TySet e -> drawable e
    | TyMap(k, v) -> drawable k && drawable v
    | TyTuple ts -> List.forall drawable ts
    | _ -> false

/// `big`: the module whose Int an int literal is (--int big).
let rec private rsLiteralIn (big: string option) (t: Ty) (v: Value) =
    let rsLiteral = rsLiteralIn big
    match t, v with
    | (TyInt | TyNat), VInt n when big.IsSome -> big.Value + "::Int::from(" + n.ToString() + ")"
    | _, VInt n -> if n.Sign < 0 then "(" + n.ToString() + ")" else n.ToString()
    | _, VBool b -> if b then "true" else "false"
    | TySeq e, VSeq xs -> "vec![" + (xs |> List.map (rsLiteral e) |> String.concat ", ") + "].into_iter().collect::<_>()"
    | TySet e, VSet xs -> "[" + (xs |> List.map (rsLiteral e) |> String.concat ", ") + "].into_iter().collect::<_>()"
    | TyMap(k, x), VMap entries ->
        "[" + (entries |> List.map (fun (a, b) -> "(" + rsLiteral k a + ", " + rsLiteral x b + ")") |> String.concat ", ") + "].into_iter().collect::<_>()"
    | TyTuple ts, VTuple xs -> "(" + (List.map2 rsLiteral ts xs |> String.concat ", ") + (if ts.Length = 1 then ",)" else ")")
    | _ -> failwith "a value that does not fit its type"

let private rsLiteral = rsLiteralIn None

/// An argument: an int is passed as it is, or borrowed when it is an Int.
let private rsArgument (big: string option) (t: Ty) (v: Value) =
    (match t with
     | TyInt | TyNat when big.IsNone -> ""
     | TyBool -> ""
     | _ -> "&") + rsLiteralIn big t v

/// Rust code giving the text Quod's valueText gives, for `x`, a `&T`. Data types through `show_<module>_<type>`.
let rec private rsShow (m: string) (t: Ty) (x: string) : string =
    match t with
    | TyInt | TyNat | TyI32 | TyI64 | TyBool -> "format!(\"{}\", " + x + ")"
    | TyChar -> "show_char(*" + x + ")"
    | TySeq TyChar -> "show_str(" + x + ")"
    | TySeq e -> "format!(\"[{}]\", (" + x + ").iter().map(|e| " + rsShow m e "e" + ").collect::<Vec<_>>().join(\", \"))"
    | TySet e -> "format!(\"{{{}}}\", (" + x + ").iter().map(|e| " + rsShow m e "e" + ").collect::<Vec<_>>().join(\", \"))"
    | TyMap(k, v) -> "format!(\"{{{}}}\", (" + x + ").iter().map(|(k, v)| format!(\"{}: {}\", " + rsShow m k "k" + ", " + rsShow m v "v" + ")).collect::<Vec<_>>().join(\", \"))"
    | TyTuple ts ->
        "format!(\"(" + (ts |> List.map (fun _ -> "{}") |> String.concat ", ") + ")\", "
        + (ts |> List.mapi (fun k c -> rsShow m c ("&(" + x + ")." + string k)) |> String.concat ", ") + ")"
    | TyData d -> "show_" + m + "_" + d.DataName.Replace(".", "__") + "(" + x + ")"
    | TyError -> "String::new()"

/// The show function of each data type of module m.
let private showFns (m: string) (types: DataDecl list) =
    [ for d in types ->
        // a type of an imported module is in the Rust module of that name
        let owner = match Quod.Modules.split d.DataName with Some o, _ -> o | None, _ -> m
        let name = owner + "::" + Quod.CodegenRust.rsName (shortName d.DataName)
        let arm (c: DataCase) =
            let case = shortName c.CaseName
            let path = if d.IsStruct then name else name + "::" + Quod.CodegenRust.rsName case
            let binders = c.Fields |> List.mapi (fun k (f, _) -> Quod.CodegenRust.rsName f + ": b" + string k)
            let pattern = if d.IsStruct || not c.Fields.IsEmpty then path + " { " + String.concat ", " binders + (if binders.IsEmpty then "" else ", ") + ".. }" else path
            let text =
                if c.Fields.IsEmpty then "\"" + c.CaseName + "\".to_string()"
                else
                    "format!(\"" + c.CaseName + "(" + (c.Fields |> List.map (fun _ -> "{}") |> String.concat ", ") + ")\", "
                    + (c.Fields |> List.mapi (fun k (_, ft) -> rsShow m ft ("&*b" + string k)) |> String.concat ", ") + ")"
            pattern + " => " + text
        "fn show_" + m + "_" + d.DataName.Replace(".", "__") + "(v: &" + name + ") -> String {\n    match v {\n        "
        + (d.DataCases |> List.map arm |> String.concat ",\n        ") + ",\n    }\n}\n" ]

let private runnerHead =
    "fn char_text(c: char) -> String { let v = c as u32; if v < 32 || v == 127 { format!(\"\\\\u{{{:X}}}\", v) } else { c.to_string() } }\n"
    + "fn show_char(c: char) -> String { format!(\"'{}'\", char_text(c)) }\n"
    + "fn show_str(s: &Vec<char>) -> String { if s.is_empty() { \"[]\".to_string() } else { format!(\"\\\"{}\\\"\", s.iter().map(|c| char_text(*c)).collect::<String>()) } }\n"
    + "fn case(label: &str, f: impl FnOnce() -> String + std::panic::UnwindSafe) {\n"
    + "    let text = match std::panic::catch_unwind(f) { Ok(t) => t, Err(_) => \"!\".to_string() };\n"
    + "    println!(\"{}\\t{}\", label, text);\n}\n\n"
    // a panic shows its message
    + "fn case_msg(label: &str, f: impl FnOnce() -> String + std::panic::UnwindSafe) {\n"
    + "    let text = match std::panic::catch_unwind(f) { Ok(t) => t, Err(e) => format!(\"!{}\", e.downcast_ref::<String>().cloned().or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default()) };\n"
    + "    println!(\"{}\t{}\", label, text);\n}\n\n"

/// Build the generated modules and the calls into one crate, and run it: label -> what it printed.
let private buildAndRun (modules: (string * string) list) (shows: string list) (calls: string list) : Map<string, string> =
    let dir = Directory.CreateTempSubdirectory("quod-rs-").FullName
    try
        Directory.CreateDirectory(Path.Combine(dir, "src")) |> ignore
        // the network needs an HTTP client over TLS: built once, in a target directory kept between runs
        let network = modules |> List.exists (fun (n, _) -> n = "net")
        let target = if network then Path.Combine(Path.GetTempPath(), "quod-rs-target-ureq") else Path.Combine(dir, "target")
        File.WriteAllText(Path.Combine(dir, "Cargo.toml"), "[package]\nname = \"t\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[workspace]\n" + (if network then "\n[dependencies]\nureq = \"2\"\n" else ""))
        for name, code in modules do File.WriteAllText(Path.Combine(dir, "src", name + ".rs"), code)
        let main =
            "#![allow(unused, unused_parens, non_snake_case)]\n\n"
            + (modules |> List.map (fun (n, _) -> "mod " + n + ";\n") |> String.concat "") + "\n" + runnerHead + String.concat "\n" shows
            + "\nfn main() {\n    std::panic::set_hook(Box::new(|_| {}));\n"
            + "    std::thread::Builder::new().stack_size(256 << 20).spawn(|| {\n"
            + String.concat "\n" calls + "\n    }).unwrap().join().unwrap();\n}\n"
        File.WriteAllText(Path.Combine(dir, "src", "main.rs"), main)
        let run (exe: string) (args: string) =
            let psi = ProcessStartInfo(exe, args, WorkingDirectory = dir, RedirectStandardOutput = true, RedirectStandardError = true, UseShellExecute = false, StandardOutputEncoding = Text.Encoding.UTF8)
            psi.Environment.["CARGO_TARGET_DIR"] <- target
            psi.Environment.["RUSTFLAGS"] <- "-D warnings"
            use p = Process.Start psi
            let err = p.StandardError.ReadToEndAsync()
            let out = p.StandardOutput.ReadToEnd()
            p.WaitForExit()
            p.ExitCode, out, err.Result
        let code, _, log = run cargo "build --quiet"
        Assert.True((code = 0), "the generated Rust does not compile:\n" + log)
        let exe = Path.Combine(target, "debug", (if OperatingSystem.IsWindows() then "t.exe" else "t"))
        let code, out, err = run exe ""
        Assert.True((code = 0), "the program failed:\n" + out + err)
        out.Replace("\r\n", "\n").Split('\n', StringSplitOptions.RemoveEmptyEntries)
        |> Array.map (fun l -> let k = l.IndexOf '\t' in l.Substring(0, k), l.Substring(k + 1))
        |> Map.ofArray
    finally
        try Directory.Delete(dir, true) with _ -> ()

/// What the Rust backend must get right beyond the programs of the repository: structs, enums (one holds
/// itself), strings, maps, sets, i64, a tail call made a loop, tuples, a quantified requires.
let private features =
    """
struct Point {
  x: int,
  y: int,
}

enum Shape {
  Circle(int),
  Rect(Point, Point),
  Empty,
}

enum Tree {
  Leaf,
  Node(Tree, int, Tree),
}

fn area(s: Shape) -> int {
  match s {
    Circle(r) => 3 * r * r,
    Rect(a, b) => (b.x - a.x) * (b.y - a.y),
    Empty => 0,
  }
}

fn shape_of(n: int) -> Shape {
  if n < 0 { Empty } else if n % 2 == 0 { Circle(n) } else { Rect(Point(n, 0), Point(0, n)) }
}

fn areas(n: int) -> (seq<int>, Shape) { ([area(Circle(n)), area(Rect(Point(0, 0), Point(n, n + 1))), area(shape_of(n))], shape_of(n)) }

fn insert(t: Tree, v: int) -> Tree
  decreases t
{
  match t {
    Leaf => Node(Leaf, v, Leaf),
    Node(l, x, r) => if v < x { Node(insert(l, v), x, r) } else { Node(l, x, insert(r, v)) },
  }
}

fn total(t: Tree) -> int
  decreases t
{
  match t {
    Leaf => 0,
    Node(l, x, r) => total(l) + x + total(r),
  }
}

fn tree_of(xs: seq<int>) -> Tree {
  let mut t: Tree = Leaf;
  let mut i = 0;
  while i < len(xs)
    invariant 0 <= i && i <= len(xs)
    decreases len(xs) - i
  {
    t = insert(t, xs[i]);
    i = i + 1;
  }
  return t;
}

fn tree_sum(xs: seq<int>) -> (int, Tree) { (total(tree_of(xs)), tree_of(xs)) }

fn letters(n: nat) -> string
  requires n <= 20
{
  let mut s = "";
  let mut i = 0;
  while i < n
    invariant 0 <= i && i <= n
    decreases n - i
  {
    s = s + [char_of(97 + i)];
    i = i + 1;
  }
  return s;
}

fn codes(n: nat) -> seq<nat>
  requires n <= 20
{
  let s = letters(n);
  let mut r: seq<nat> = [];
  let mut i = 0;
  while i < len(s)
    invariant 0 <= i && i <= len(s)
    decreases len(s) - i
  {
    r = r + [code(s[i])];
    i = i + 1;
  }
  return r;
}

fn quoted(n: nat) -> string requires n <= 5 { "<\"" + letters(n) + "\">" }

fn counts(xs: seq<int>) -> map<int, nat> {
  let mut m: map<int, nat> = map_of([]);
  let mut i = 0;
  while i < len(xs)
    invariant 0 <= i && i <= len(xs)
    decreases len(xs) - i
  {
    m = put(m, xs[i], if xs[i] in m { m[xs[i]] + 1 } else { 1 });
    i = i + 1;
  }
  return m;
}

fn without(m: map<int, int>, k: int) -> map<int, int> { remove(m, k) }

fn set_ops(a: set<int>, b: set<int>) -> (seq<int>, seq<int>, seq<int>, bool) {
  (sorted(union(a, b)), sorted(inter(a, b)), sorted(diff(a, b)), subset(a, b))
}

fn grow(s: set<int>, x: int) -> set<int> { remove(add(s, x), x + 1) }

fn wide(n: int) -> i64
  requires -1000 <= n && n <= 1000
{
  to_i64(n) * to_i64(n) - to_i64(n) / 7
}

fn count_down(n: nat, acc: int) -> int
  decreases n
{
  if n == 0 { acc } else { count_down(n - 1, acc + n) }
}

fn swap(p: (int, seq<int>)) -> (seq<int>, int) { (p.1, p.0) }

fn first_pos(xs: seq<int>) -> int
  requires forall i in 0..len(xs): xs[i] != 0
  requires exists i in 0..len(xs): xs[i] > 0
{
  let mut i = 0;
  while i < len(xs) && xs[i] <= 0
    invariant 0 <= i && i <= len(xs)
    decreases len(xs) - i
  {
    i = i + 1;
  }
  return i;
}
"""

/// The programs of the repository and the features above, on random inputs that satisfy the requires: the
/// same results as the evaluator.
let private repositoryPrograms (big: bool) =
    let bench = [ "binary_search"; "bounded_queue"; "max_subarray"; "merge_intervals"; "rle_encode"; "rotate" ]
    let programs =
        [ for t in bench -> File.ReadAllText(Path.Combine(repoRoot, "bench", "quod", t, "solution.quod"))
          yield File.ReadAllText(Path.Combine(repoRoot, "examples", "binary_search.quod"))
          yield File.ReadAllText(Path.Combine(repoRoot, "examples", "prefix_sums.quod"))
          yield
              "fn nested(a: seq<(int, seq<int>)>, b: seq<(int, seq<int>)>) -> bool { a == b }\n"
              + "fn arith(a: int, b: int) -> (int, int) requires b != 0 { (a / b, a % b) }\n"
              + "fn slices(xs: seq<int>, k: nat) -> seq<int> requires k <= len(xs) { xs[k..] + xs[..k] }\n"
              + "fn build(n: nat) -> seq<int> { let mut r: seq<int> = []; let mut i = 0; while i < n invariant 0 <= i && i <= n decreases n - i { r = r + [i]; i = i + 1; } return r; }\n"
          yield features ]
    let rnd = Random 20261210
    let modules = ResizeArray()
    let shows = ResizeArray()
    let calls = ResizeArray()
    let expected = ResizeArray()
    for i, src in List.indexed programs do
        let typed = typedOf src
        let m = "p" + string i
        match Quod.CodegenRust.generateWith "p.quod" typed Set.empty big with
        | Ok code -> modules.Add((m, code))
        | Result.Error why -> failwith why
        shows.AddRange(showFns m typed.Types)
        let ev = Evaluator(typed.Fns |> List.map (fun f -> f.Name, f) |> Map.ofList)
        for f in typed.Fns |> List.filter (fun f -> not f.IsLemma && not f.IsPrivate && f.Params |> List.forall (fun p -> drawable p.Ty)) do
            let mutable found, tries = 0, 0
            while found < 15 && tries < 3000 do
                tries <- tries + 1
                let args = f.Params |> List.map (fun p -> randomValue rnd p.Ty)
                let env = List.map2 (fun (p: TParam) a -> p.Name, a) f.Params args |> Map.ofList
                if f.Requires |> List.forall (fun r -> ev.Holds(r, env) = Some true) then
                    found <- found + 1
                    match (try Some(ev.Run(f, args)) with _ -> None) with
                    | Some value ->
                        let label = m + "." + f.Name + "." + string found
                        let literals =
                            List.map2 (fun (p: TParam) a -> rsArgument (if big then Some m else None) p.Ty a) f.Params args
                            |> String.concat ", "
                        let call = m + "::" + Quod.CodegenRust.rsName f.Name + "(" + literals + ")"
                        calls.Add("        case(\"" + label + "\", || " + rsShow m f.Ret ("&" + call) + ");")
                        expected.Add((label, valueText value))
                    | None -> ()
    Assert.True(expected.Count > 150, "too few cases: " + string expected.Count)
    let got = buildAndRun (List.ofSeq modules) (List.ofSeq shows) (List.ofSeq calls)
    for label, value in expected do
        Assert.Equal(label + " = " + value, label + " = " + (match got.TryFind label with Some v -> v | None -> "<missing>"))

[<Fact>]
let ``the programs of the repository run in Rust as in the evaluator`` () = repositoryPrograms false

// --int big: the same results, Quod's int being the runtime's own exact Int
[<Fact>]
let ``they run the same with big integers`` () = repositoryPrograms true

/// Past 64 bits: the Int of the runtime against the evaluator's integers, on values that overflow an i64.
[<Fact>]
let ``with big integers, an int is exact beyond an i64`` () =
    let src =
        "fn sq(x: int) -> int { x * x }
"
        + "fn big() -> int { 100000000000000000000 }
"
        + "fn arith(a: int, b: int) -> (int, int, int, int) requires b != 0 { (a * a * a * a * a, (a * a * a * a * a) / b, (a * a * a * a * a) % b, -(a * a * a * a * a) - b) }
"
        + "fn pow2(n: nat) -> int decreases n { if n == 0 { 1 } else { 2 * pow2(n - 1) } }
"
        + "fn narrow(x: int) -> i64 requires -5 <= x && x <= 5 { to_i64(x * 1000000000000) }
"
        + "fn cmp(n: nat) -> bool { pow2(n) > 9223372036854775807 }
"
    let typed = typedOf src
    let code = match Quod.CodegenRust.generateWith "p.quod" typed Set.empty true with Ok c -> c | Result.Error why -> failwith why
    let ev = Evaluator(typed.Fns |> List.map (fun f -> f.Name, f) |> Map.ofList)
    let cases =
        [ "sq", [ VInt(bigint 4000000000L) ]
          "sq", [ VInt(bigint -9223372036854775807L) ]
          "big", []
          "arith", [ VInt(bigint 12345L); VInt(bigint 7L) ]
          "arith", [ VInt(bigint -98765L); VInt(bigint -13L) ]
          "arith", [ VInt(bigint 98765L); VInt(bigint -1000000007L) ]
          "arith", [ VInt(bigint -3L); VInt(bigint 2L) ]
          "pow2", [ VInt(bigint 63) ]
          "pow2", [ VInt(bigint 64) ]
          "pow2", [ VInt(bigint 130) ]
          "narrow", [ VInt(bigint -5) ]
          "cmp", [ VInt(bigint 62) ]
          "cmp", [ VInt(bigint 63) ] ]
    let calls = ResizeArray()
    let expected = ResizeArray()
    for k, (name, args) in List.indexed cases do
        let f = typed.Fns |> List.find (fun f -> f.Name = name)
        let label = name + "." + string k
        let literals = List.map2 (fun (p: TParam) a -> rsArgument (Some "p0") p.Ty a) f.Params args |> String.concat ", "
        calls.Add("        case(\"" + label + "\", || " + rsShow "p0" f.Ret ("&p0::" + name + "(" + literals + ")") + ");")
        expected.Add((label, valueText (ev.Run(f, args))))
    let got = buildAndRun [ "p0", code ] [] (List.ofSeq calls)
    for label, value in expected do
        Assert.Equal(label + " = " + value, label + " = " + (match got.TryFind label with Some v -> v | None -> "<missing>"))

[<Fact>]
let ``a match on a struct, and the fields a tail call reads, compile in Rust`` () =
    // two defects found by building the compiler in Quod to Rust (11 December 2026): `P::P { .. }`
    // for a struct, and `&i64` where a Copy field of a case was read
    let src =
        "struct P {\n  a: int,\n  b: bool,\n}\n\nenum Walk {\n  Stop(int),\n  Step(Walk, int, bool),\n}\n\n"
        + "fn pick(p: P) -> int {\n  match p {\n    P(a, b) => if b { a } else { 0 - a },\n  }\n}\n\n"
        + "fn last(w: Walk, acc: int) -> int\n  decreases w\n{\n  match w {\n    Stop(n) => acc + n,\n"
        + "    Step(next, k, on) => if on { last(next, acc + k) } else { last(next, acc) },\n  }\n}\n"
    let typed = typedOf src
    let code = match Quod.CodegenRust.generateWith "p.quod" typed Set.empty false with Ok c -> c | Result.Error why -> failwith why
    let calls =
        [ "        case(\"pick\", || p0::pick(&p0::P { a: 7, b: false }).to_string());"
          "        case(\"last\", || p0::last(&p0::Walk::Step { f0: std::rc::Rc::new(p0::Walk::Step { f0: std::rc::Rc::new(p0::Walk::Stop { f0: 100 }), f1: 20, f2: false }), f1: 3, f2: true }, 0).to_string());" ]
    let got = buildAndRun [ "p0", code ] [] calls
    Assert.Equal("-7", got.["pick"])
    Assert.Equal("103", got.["last"])

[<Fact>]
let ``what Rust cannot build yet is refused by Quod, with the reason`` () =
    let refused (src: string) =
        match Quod.CodegenRust.generate "p.quod" (typedOf src) Set.empty with
        | Ok _ -> failwith "built"
        | Result.Error why -> why
    Assert.Contains("--int big", refused "fn f() -> int { 100000000000000000000 }")


let private geoModule =
    """struct Point {
  x: int,
  y: int,
}

fn manhattan(a: Point, b: Point) -> nat {
  let dx = if a.x >= b.x { a.x - b.x } else { b.x - a.x };
  let dy = if a.y >= b.y { a.y - b.y } else { b.y - a.y };
  dx + dy
}
"""

let private appModule =
    """import option
import strings
import maps
import geo

fn safe_div(a: int, b: int) -> option.Option<int> {
  if b == 0 { option.None } else { option.Some(a / b) }
}

fn div_or(a: int, b: int, d: int) -> int { option.value_or(safe_div(a, b), d) }

fn words(n: nat) -> seq<string> requires n <= 9 { strings.split(strings.trim("  a,bb,,c  "), ',') }

fn number(n: int) -> string { strings.int_to_string(n) }

fn tally(xs: seq<int>) -> map<int, nat> {
  let mut m: map<int, nat> = map_of([]);
  let mut i = 0;
  while i < len(xs)
    invariant 0 <= i && i <= len(xs)
    decreases len(xs) - i
  {
    m = maps.count_up(m, xs[i]);
    i = i + 1;
  }
  return m;
}

fn far(a: int, b: int) -> (nat, geo.Point) { (geo.manhattan(geo.Point(a, b), geo.Point(b, a)), geo.Point(a, b)) }

fn maybe_point(a: int) -> option.Option<geo.Point> { if a > 0 { option.Some(geo.Point(a, a)) } else { option.None } }
"""

/// A program of modules: the standard library (option, strings, maps: generic functions and types) and a module
/// of its own, whose struct the root builds and returns inside a copy of a generic of another module.
let private withImports (big: bool) =
    let dir = Directory.CreateTempSubdirectory("quod-rs-mod-").FullName
    try
        File.WriteAllText(Path.Combine(dir, "geo.quod"), geoModule)
        let file = Path.Combine(dir, "app.quod")
        File.WriteAllText(file, appModule)
        // the proofs are not what this test is about: generated as `build --skip-proofs` does
        match Quod.Pipeline.check file appModule { Quod.Pipeline.defaultSettings with AlreadyProved = true } with
        | Quod.Pipeline.Checked(typed, r) ->
            let generated =
                match Quod.Pipeline.generate (Quod.Pipeline.Rust big) file typed r false with
                | Ok g -> g
                | Result.Error why -> failwith why
            let modules = ("app", generated.Code) :: generated.Imported
            Assert.Equal<string list>([ "app"; "geo"; "maps"; "option"; "strings" ], modules |> List.map fst |> List.sort)
            let rnd = Random 20261210
            let ev = Evaluator(typed.Fns |> List.map (fun f -> f.Name, f) |> Map.ofList)
            let calls = ResizeArray()
            let expected = ResizeArray()
            for f in typed.Fns |> List.filter (fun f -> not (f.Name.Contains '.') && f.Params |> List.forall (fun p -> drawable p.Ty)) do
                let mutable found, tries = 0, 0
                while found < 10 && tries < 2000 do
                    tries <- tries + 1
                    let args = f.Params |> List.map (fun p -> randomValue rnd p.Ty)
                    let env = List.map2 (fun (p: TParam) a -> p.Name, a) f.Params args |> Map.ofList
                    if f.Requires |> List.forall (fun r -> ev.Holds(r, env) = Some true) then
                        found <- found + 1
                        match (try Some(ev.Run(f, args)) with _ -> None) with
                        | Some value ->
                            let label = f.Name + "." + string found
                            let literals =
                                List.map2 (fun (p: TParam) a -> rsArgument (if big then Some "app" else None) p.Ty a) f.Params args
                                |> String.concat ", "
                            let call = "&app::" + Quod.CodegenRust.rsName f.Name + "(" + literals + ")"
                            calls.Add("        case(\"" + label + "\", || " + rsShow "app" f.Ret call + ");")
                            expected.Add((label, valueText value))
                        | None -> ()
            Assert.True(expected.Count >= 50, "too few cases: " + string expected.Count)
            let got = buildAndRun modules (showFns "app" typed.Types) (List.ofSeq calls)
            for label, value in expected do
                Assert.Equal(label + " = " + value, label + " = " + (match got.TryFind label with Some v -> v | None -> "<missing>"))
        | other -> failwithf "%A" other
    finally
        try Directory.Delete(dir, true) with _ -> ()

[<Fact>]
let ``a program with imports runs in Rust as in the evaluator`` () = withImports false

// one Int for the whole program: the modules use the runtime of the root file
[<Fact>]
let ``a program with imports runs the same with big integers`` () = withImports true

/// A server of this machine that answers `count` requests with what it read (a 302 for /moved); its port.
let private serve =
    """
fn serve(count: usize) -> u16 {
    use std::io::{Read, Write};
    let l = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let port = l.local_addr().unwrap().port();
    std::thread::spawn(move || {
        for _ in 0..count {
            let (mut s, _) = l.accept().unwrap();
            let mut head = Vec::new();
            let mut one = [0u8; 1];
            while !head.ends_with(b"\r\n\r\n") { if s.read(&mut one).unwrap() == 0 { break; } head.push(one[0]); }
            let head = String::from_utf8_lossy(&head).to_string();
            let len = head.lines().find_map(|l| { let (k, v) = l.split_once(':')?; if k.eq_ignore_ascii_case("content-length") { v.trim().parse::<usize>().ok() } else { None } }).unwrap_or(0);
            let mut body = vec![0u8; len];
            s.read_exact(&mut body).unwrap();
            let text = format!("{}{}", head, String::from_utf8(body).unwrap());
            let status = if head.starts_with("GET /moved") { "302 Found\r\nLocation: /elsewhere" } else { "201 Created" };
            let reply = format!("HTTP/1.1 {}\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}", status, text.len(), text);
            s.write_all(reply.as_bytes()).unwrap();
        }
    });
    port
}
"""

/// The examples that use the console, the files, the clock and randomness, as one program: each `main` named after
/// its file.
let private capabilityProgram () =
    let root = Path.Combine(__SOURCE_DIRECTORY__, "..", "..", "examples")
    let parts =
        [ "console/hello"; "console/echo"; "files/backup"; "console/dice"; "net/fetch" ]
        |> List.map (fun p -> Path.GetFileName p, File.ReadAllLines(Path.Combine(root, p + ".quod")))
    let imports = parts |> List.collect (fun (_, lines) -> lines |> Array.filter (fun l -> l.StartsWith "import ") |> List.ofArray) |> List.distinct
    let bodies =
        parts |> List.map (fun (name, lines) ->
            lines |> Array.filter (fun l -> not (l.StartsWith "import ")) |> String.concat "\n" |> fun t -> t.Replace("fn main(", "fn " + name + "("))
    String.concat "\n" imports + "\n\n" + String.concat "\n\n" bodies + "\n"

let private withCapabilities (big: bool) =
    let dir = Directory.CreateTempSubdirectory("quod-rs-cap-").FullName
    try
        let file = Path.Combine(dir, "app.quod")
        let src = capabilityProgram ()
        File.WriteAllText(file, src)
        match Quod.Pipeline.check file src { Quod.Pipeline.defaultSettings with AlreadyProved = true } with
        | Quod.Pipeline.Checked(typed, r) ->
            let generated =
                match Quod.Pipeline.generate (Quod.Pipeline.Rust big) file typed r false with
                | Ok g -> g
                | Result.Error why -> failwith why
            let modules = ("app", generated.Code) :: generated.Imported
            Assert.Equal<string list>([ "app"; "clock"; "console"; "files"; "net"; "option"; "rand"; "strings" ], modules |> List.map fst |> List.sort)
            let int (n: int) = if big then "&app::Int::from(" + string n + ")" else string n
            let calls =
                [ "        let out = std::rc::Rc::new(std::cell::RefCell::new(Vec::<u8>::new()));"
                  "        let input = std::rc::Rc::new(std::cell::RefCell::new(std::io::Cursor::new(b\"first line\\r\\nsecond\\n\".to_vec())));"
                  "        let c = console::Console::with(out.clone(), input.clone());"
                  "        let c = app::hello(&c);"
                  "        let c = app::echo(&c);"
                  "        let c = app::echo(&c);"
                  "        let c = app::echo(&c);"
                  "        let dir = std::env::temp_dir().join(format!(\"quod-rs-files-{}\", std::process::id()));"
                  "        std::fs::create_dir_all(&dir).unwrap();"
                  "        let f = files::Files::new(&dir);"
                  "        let (c, f) = app::backup(&c, &f);"
                  "        std::fs::write(dir.join(\"notes.txt\"), \"a\\r\\nb \\u{e9}\").unwrap();"
                  "        let (c, f) = app::backup(&c, &f);"
                  "        let bak = std::fs::read_to_string(dir.join(\"notes.bak\")).unwrap().replace('\\r', \"<cr>\").replace('\\n', \"<lf>\");"
                  "        case(\"bak\", move || bak);"
                  "        case(\"absent\", || format!(\"{:?}\", files::read_file(&f, &\"none.txt\".chars().collect()).1));"
                  "        case(\"parent\", || format!(\"{:?}\", files::read_file(&f, &\"../x\".chars().collect()).1));"
                  "        case(\"rooted\", || format!(\"{:?}\", files::read_file(&f, &\"/x\".chars().collect()).1));"
                  "        case(\"empty\", || format!(\"{:?}\", files::read_file(&f, &\"\".chars().collect()).1));"
                  "        case(\"inside\", || format!(\"{:?}\", files::read_file(&f, &\"sub/../notes.txt\".chars().collect()).1));"
                  "        let f = files::delete_file(&f, &\"notes.bak\".chars().collect());"
                  "        let gone = (!dir.join(\"notes.bak\").exists()).to_string();"
                  "        case(\"deleted\", move || gone);"
                  "        std::fs::remove_dir_all(&dir).unwrap();"
                  "        let r = rand::Rand::seeded(7);"
                  "        let k = clock::Clock::new();"
                  "        let (c, r, k) = app::dice(&c, &r, &k);"
                  "        let n = net::Net::with_send(&[\"example.com\"], std::rc::Rc::new(|m: &str, u: &str, _: &[String], _: Option<&str>| (200, format!(\"{} {}\", m, u))));"
                  "        let (c, n) = app::fetch(&c, &n);"
                  "        let text = String::from_utf8(out.borrow().clone()).unwrap().replace('\\n', \"|\");"
                  "        case(\"console\", move || text);"
                  "        let mut seen = [0u32; 6];"
                  "        for _ in 0..6000 { let d = rand::below(&r, " + int 6 + ").1.to_string().parse::<usize>().unwrap(); seen[d] += 1; }"
                  "        let spread = seen.iter().all(|&n| n > 800 && n < 1200).to_string();"
                  "        case(\"spread\", move || spread);"
                  "        let huge = (0..200).all(|_| { let d: i64 = rand::below(&r, " + int Int32.MaxValue + ").1.to_string().parse().unwrap(); d >= 0 && d < 2147483647 }).to_string();"
                  "        case(\"huge\", move || huge);"
                  "        let back = std::rc::Rc::new(std::cell::Cell::new(100i64));"
                  "        let b2 = back.clone();"
                  "        let k = clock::Clock::with(std::rc::Rc::new(move || { let v = b2.get(); b2.set(v - 30); v }), std::rc::Rc::new(|| 1_800_000_000));"
                  "        let a = clock::ticks(&k).1.to_string(); let b = clock::ticks(&k).1.to_string(); let u = clock::unix(&k).1.to_string();"
                  "        let ticks = format!(\"{} {} {}\", a, b, u);"
                  "        case(\"ticks\", move || ticks);"
                  "        let now = clock::unix(&clock::Clock::new()).1.to_string().parse::<i64>().unwrap() > 1_700_000_000;"
                  "        case(\"now\", move || now.to_string());"
                  "        let port = serve(3);"
                  "        let base = format!(\"http://127.0.0.1:{}\", port);"
                  "        fn s<T: std::iter::FromIterator<char>>(t: &str) -> T { t.chars().collect() }"
                  "        let n = net::Net::new(&[\"127.0.0.1\"]).with_headers(\"127.0.0.1\", &[\"Authorization: secret\"]);"
                  "        let (n, st, body) = net::get(&n, &s(&(base.clone() + \"/a?x=1\")), &[s(\"X-A: 1\"), s(\"authorization: mine\")].into_iter().collect::<_>());"
                  "        let got = format!(\"{} {}\", st, body.iter().collect::<String>().replace(\"\\r\\n\", \"|\"));"
                  "        case(\"get\", move || got);"
                  "        let (n, st, body) = net::post(&n, &s(&(base.clone() + \"/p\")), &[].into_iter().collect::<_>(), &s(\"h\\u{e9}llo\"));"
                  "        let got = format!(\"{} {}\", st, body.iter().collect::<String>().replace(\"\\r\\n\", \"|\"));"
                  "        case(\"post\", move || got);"
                  "        let (n, st, _) = net::get(&n, &s(&(base.clone() + \"/moved\")), &[].into_iter().collect::<_>());"
                  "        let moved = st.to_string();"
                  "        case(\"moved\", move || moved);"
                  "        let closed = { let l = std::net::TcpListener::bind(\"127.0.0.1:0\").unwrap(); l.local_addr().unwrap().port() };"
                  "        let (n, st, why) = net::get(&n, &s(&format!(\"http://127.0.0.1:{}/\", closed)), &[].into_iter().collect::<_>());"
                  "        let failed = format!(\"{} {}\", st, !why.is_empty());"
                  "        case(\"failed\", move || failed);"
                  "        let nn = net::Net::new(&[\"127.0.0.1\"]);"
                  "        let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| net::get(&nn, &s(\"http://example.com/\"), &[].into_iter().collect::<_>()))).is_err();"
                  "        let ftp = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| net::get(&nn, &s(\"ftp://127.0.0.1/\"), &[].into_iter().collect::<_>()))).is_err();"
                  "        let open = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| net::get(&net::Net::new(&[\"example.com\"]).with_headers(\"example.com\", &[\"A: b\"]), &s(\"http://example.com/\"), &[].into_iter().collect::<_>()))).is_err();"
                  "        let odd = net::get(&net::Net::with_send(&[\"x.test\"], std::rc::Rc::new(|_: &str, _: &str, _: &[String], _: Option<&str>| (42, String::new()))), &s(\"https://X.test/\"), &[].into_iter().collect::<_>()).1.to_string();"
                  "        let guards = format!(\"{} {} {} {}\", refused, ftp, open, odd);"
                  "        case(\"guards\", move || guards);" ]
            let got = buildAndRun modules [ serve ] calls
            let get label = match got.TryFind label with Some v -> v | None -> "<missing>"
            let console = get "console"
            Assert.StartsWith("Hello from Quod|this line was proved|you said: first line|you said: second|nothing to read|no notes.txt|copied notes.txt|you rolled ", console)
            Assert.Matches(@"\|you rolled [1-6]\|in [0-9]+ ms\|status 200\|$", console)
            Assert.Equal("a<cr><lf>b \u00e9", get "bak")
            Assert.Equal("None", get "absent")
            Assert.Equal("!", get "parent")
            Assert.Equal("!", get "rooted")
            Assert.Equal("!", get "empty")
            Assert.StartsWith("Some", get "inside")
            Assert.Equal("true", get "deleted")
            Assert.Equal("true", get "spread")
            Assert.Equal("true", get "huge")
            // the clock given goes back: the readings do not
            Assert.Equal("100 100 1800000000", get "ticks")
            Assert.Equal("true", get "now")
            // the network: a server of this machine echoes the request it read
            let getReply = get "get"
            Assert.StartsWith("201 GET /a?x=1 HTTP/1.1|", getReply)
            Assert.Contains("|X-A: 1|", getReply)
            Assert.Contains("|Authorization: secret|", getReply)
            Assert.DoesNotContain("mine", getReply)
            Assert.StartsWith("201 POST /p HTTP/1.1|", get "post")
            Assert.EndsWith("||h\u00e9llo", get "post")
            Assert.Equal("302", get "moved")
            Assert.Equal("0 true", get "failed")
            Assert.Equal("true true true 0", get "guards")
        | other -> failwithf "%A" other
    finally
        try Directory.Delete(dir, true) with _ -> ()

// the console, the files, the clock and randomness: written by hand for Rust, as for Python and C#
[<Fact>]
let ``the capabilities run in Rust`` () = withCapabilities false

[<Fact>]
let ``the capabilities run in Rust with big integers`` () = withCapabilities true

/// --runtime-checks: what was not proved is checked as it runs, with the messages of Python and C#.
let private runtimeChecks (big: bool) =
    let src =
        "fn dec(x: int) -> int ensures result > x { x - 1 }\n"
        + "fn top(xs: seq<int>) -> int requires exists i in 0..len(xs): xs[i] > 0 ensures forall i in 0..len(xs): xs[i] <= result { xs[0] }\n"
        + "fn sum_to(n: nat) -> int ensures result == n * (n + 1) / 2 {\n"
        + "  let mut i = 0; let mut s = 0;\n"
        + "  while i < n invariant 0 <= i <= n invariant s == i * (i + 1) / 2 decreases n - i { i = i + 1; s = s + 1; }\n"
        + "  return s; }\n"
        + "fn last(xs: seq<int>) -> int { xs[len(xs) - 1] }\n"
        + "fn grow(x: i32) -> i32 { x + 1 }\n"
        + "fn down(x: int) -> nat { x - 1 }\n"
        + "fn narrow(x: int) -> i32 { to_i32(x) }\n"
        + "fn positive(x: int) -> int { assert x > 0; x }\n"
    let typed = typedOf src
    let checks = typed.Fns |> List.map (fun f -> f.Name) |> Set.ofList
    let code = match Quod.CodegenRust.generateWith "p.quod" typed checks big with Ok c -> c | Result.Error why -> failwith why
    Assert.Contains("WARNING: not fully proved (--runtime-checks)", code)
    let i (n: int64) = if big then "p0::Int::from(" + string n + ")" else string n
    let r (n: int64) = if big then "&" + i n else i n
    let call label (text: string) = "        case_msg(\"" + label + "\", || format!(\"{:?}\", " + text + "));"
    let calls =
        [ call "dec" ("p0::quod_f_dec(" + r 3L + ")")
          call "top.ok" ("p0::quod_f_top(&[" + i 3L + ", " + i -1L + "].into_iter().collect::<_>())")
          call "top.ensures" ("p0::quod_f_top(&[" + i -2L + ", " + i 5L + "].into_iter().collect::<_>())")
          call "top.requires" ("p0::quod_f_top(&[" + i -1L + ", " + i -2L + "].into_iter().collect::<_>())")
          call "sum.1" ("p0::quod_f_sum_to(" + r 1L + ")")
          call "sum.2" ("p0::quod_f_sum_to(" + r 2L + ")")
          call "last" ("p0::quod_f_last(&[].into_iter().collect::<_>())")
          call "grow" "p0::quod_f_grow(i32::MAX)"
          call "down" ("p0::quod_f_down(" + r 0L + ")")
          call "narrow" ("p0::quod_f_narrow(" + r (1L <<< 40) + ")")
          call "narrow.ok" ("p0::quod_f_narrow(" + r -7L + ")")
          call "positive" ("p0::quod_f_positive(" + r 0L + ")") ]
    let got = buildAndRun [ "p0", code ] [] calls
    let get label = match got.TryFind label with Some v -> v | None -> "<missing>"
    let tail = " does not hold (not proved by quod: checked at run time)"
    Assert.Equal("!dec: postcondition `result > x`" + tail + "; x = 3, result = 2", get "dec")
    Assert.Equal("3", get "top.ok")
    Assert.Equal("!top: postcondition `forall i in 0..len(xs): xs[i] <= result`" + tail + "; xs = [-2, 5], result = -2", get "top.ensures")
    Assert.Equal("!top: precondition `exists i in 0..len(xs): xs[i] > 0`" + tail + "; xs = [-1, -2]", get "top.requires")
    Assert.Equal("1", get "sum.1")
    Assert.Equal("!sum_to: invariant `s == i * (i + 1) / 2`" + tail + "; n = 2", get "sum.2")
    Assert.StartsWith("!", get "last")
    Assert.Equal("!i32 overflow, or a division by zero (not proved by quod: checked at run time)", get "grow")
    Assert.Equal("!-1 is not a nat (not proved by quod: checked at run time)", get "down")
    Assert.Equal("!the value does not fit i32 (not proved by quod: checked at run time)", get "narrow")
    Assert.Equal("-7", get "narrow.ok")
    Assert.Equal("!positive: assertion `x > 0`" + tail + "; x = 0", get "positive")

[<Fact>]
let ``what is not proved is checked at run time in Rust`` () = runtimeChecks false

[<Fact>]
let ``what is not proved is checked at run time in Rust, with big integers`` () = runtimeChecks true
