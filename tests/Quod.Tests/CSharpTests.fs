module Quod.Tests.CSharpTests

open System
open System.Diagnostics
open System.IO
open System.Numerics
open System.Text
open Xunit
open Quod.Typed
open Quod.Eval
open Quod.CodegenCSharp
open Quod.Tests.CodegenTests

let private repoRoot =
    let rec up (d: DirectoryInfo) =
        if Directory.Exists(Path.Combine(d.FullName, "bench", "quod")) then d.FullName else up d.Parent
    up (DirectoryInfo AppContext.BaseDirectory)

let private typedOf (src: string) =
    let typed, errs = Quod.Typecheck.check "p.quod" (Quod.Parser.parseProgram "p.quod" src)
    Assert.True(errs.IsEmpty, "type errors: " + String.concat " | " (errs |> List.map (fun d -> d.Message)))
    typed

let rec private csLiteral (t: Ty) (v: Value) =
    match t, v with
    | _, VInt n -> "(" + n.ToString() + "L)"
    | _, VBool b -> if b then "true" else "false"
    | TySeq e, VSeq xs -> "new " + csType e + "[] { " + (xs |> List.map (csLiteral e) |> String.concat ", ") + " }"
    | TyTuple ts, VTuple xs -> "(" + (List.map2 csLiteral ts xs |> String.concat ", ") + ")"
    | _ -> failwith "a value that does not fit its type"

let private runner =
    "using System;\nusing System.Collections;\nusing System.Collections.Generic;\nusing System.Numerics;\nusing System.Runtime.CompilerServices;\n\n"
    + "static class Runner\n{\n"
    + "    static string Show(object v)\n    {\n"
    + "        if (v is bool) return (bool)v ? \"true\" : \"false\";\n"
    + "        if (v is ITuple) { var t = (ITuple)v; var ps = new string[t.Length]; for (int i = 0; i < t.Length; i++) ps[i] = Show(t[i]); return \"(\" + string.Join(\", \", ps) + \")\"; }\n"
    + "        if (v is IEnumerable) { var ps = new System.Collections.Generic.List<string>(); foreach (var x in (IEnumerable)v) ps.Add(Show(x)); return \"[\" + string.Join(\", \", ps) + \"]\"; }\n"
    + "        return v.ToString();\n    }\n\n"
    + "    static void Case(string label, Func<object> f)\n    {\n"
    + "        string text;\n"
    + "        try { text = Show(f()); } catch (Exception e) { text = \"!\" + e.GetType().Name; }\n"
    + "        Console.WriteLine(label + \"\\t\" + text);\n    }\n\n"
    + "    static void Main()\n    {\n"

/// Compile the generated classes and the calls into one program, and run it: label -> what it printed.
let private buildAndRunFull (langVersion: string) (defines: string) (framework: string) (sources: (string * string) list) (calls: string list) : Map<string, string> =
    let dir = Directory.CreateTempSubdirectory("quod-cs-").FullName
    try
        // C# 7.3 is what .NET Framework has: by default the code must compile with it on every target
        File.WriteAllText(
            Path.Combine(dir, "T.csproj"),
            "<Project Sdk=\"Microsoft.NET.Sdk\">\n  <PropertyGroup><OutputType>Exe</OutputType><TargetFramework>" + framework
            + "</TargetFramework><LangVersion>" + langVersion + "</LangVersion><TreatWarningsAsErrors>true</TreatWarningsAsErrors>"
            + "<InvariantGlobalization>true</InvariantGlobalization><EnableDefaultCompileItems>true</EnableDefaultCompileItems>"
            + "<DefineConstants>$(DefineConstants);" + defines + "</DefineConstants></PropertyGroup>\n"
            + (if framework = "net472" then "  <ItemGroup><Reference Include=\"System.Numerics\" /></ItemGroup>\n" else "")
            + "</Project>\n")
        for name, code in sources do File.WriteAllText(Path.Combine(dir, name), code)
        File.WriteAllText(Path.Combine(dir, "Runner.cs"), runner + String.concat "\n" calls + "\n    }\n}\n")
        let run (exe: string) (args: string) =
            let psi = ProcessStartInfo(exe, args, WorkingDirectory = dir, RedirectStandardOutput = true, RedirectStandardError = true, UseShellExecute = false)
            psi.Environment.["DOTNET_CLI_UI_LANGUAGE"] <- "en"
            use p = Process.Start psi
            let err = p.StandardError.ReadToEndAsync()
            let out = p.StandardOutput.ReadToEnd()
            p.WaitForExit()
            p.ExitCode, out + err.Result
        let code, log = run "dotnet" "build -c Release --nologo -v q -o out"
        Assert.True((code = 0), "the generated C# does not compile:\n" + log)
        let exe = Path.Combine(dir, "out", (if OperatingSystem.IsWindows() then "T.exe" else "T"))
        let code, out = run exe ""
        Assert.True((code = 0), "the program failed:\n" + out)
        out.Replace("\r\n", "\n").Split('\n', StringSplitOptions.RemoveEmptyEntries)
        |> Array.map (fun l -> let k = l.IndexOf '\t' in l.Substring(0, k), l.Substring(k + 1))
        |> Map.ofArray
    finally
        try Directory.Delete(dir, true) with _ -> ()

let private buildAndRunWith = buildAndRunFull "7.3"

let private buildAndRun = buildAndRunWith ""

let private generatedFull (big: bool) (lang: int) (index: int) (src: string) (checks: Set<string>) (allRequires: bool) =
    let options = { Namespace = "T" + string index; CheckAllRequires = allRequires; LangVersion = lang; BigIntegers = big }
    match generate "p.quod" (typedOf src) checks options with
    | Ok code -> "P" + string index + ".g.cs", code
    | Result.Error why -> failwith why

let private generatedAt = generatedFull false

let private generated = generatedAt 703

let private generatedBig = generatedFull true 1400

/// The programs of the repository: inputs drawn as for Python, results compared with the evaluator.
let private repoPrograms =
    lazy
        (let bench = [ "binary_search"; "bounded_queue"; "max_subarray"; "merge_intervals"; "rle_encode"; "rotate" ]
         [ for t in bench -> File.ReadAllText(Path.Combine(repoRoot, "bench", "quod", t, "solution.quod"))
           yield File.ReadAllText(Path.Combine(repoRoot, "examples", "binary_search.quod"))
           yield File.ReadAllText(Path.Combine(repoRoot, "examples", "prefix_sums.quod"))
           // what the checks of the language need to get right, whatever the programs above do
           yield
               "fn nested(a: seq<(int, seq<int>)>, b: seq<(int, seq<int>)>) -> bool { a == b }\n"
               + "fn arith(a: int, b: int) -> (int, int) requires b != 0 { (a / b, a % b) }\n"
               + "fn slices(xs: seq<int>, k: nat) -> seq<int> requires k <= len(xs) { xs[k..] + xs[..k] }\n"
               + "fn build(n: nat) -> seq<int> { let mut r: seq<int> = []; let mut i = 0; while i < n invariant 0 <= i && i <= n decreases n - i { r = r + [i]; i = i + 1; } return r; }\n" ])

let private differentialFull (big: bool) (langText: string) (lang: int) (framework: string) =
    let rnd = Random 20261104
    let sources = ResizeArray()
    let calls = ResizeArray()
    let expected = ResizeArray()
    for i, src in List.indexed repoPrograms.Value do
        let typed = typedOf src
        sources.Add(generatedFull big lang i src Set.empty false)
        let ev = Evaluator(typed.Fns |> List.map (fun f -> f.Name, f) |> Map.ofList)
        for f in typed.Fns |> List.filter (fun f -> not f.IsLemma) do
            let mutable found, tries = 0, 0
            while found < 15 && tries < 3000 do
                tries <- tries + 1
                let args = f.Params |> List.map (fun p -> randomValue rnd p.Ty)
                let env = List.map2 (fun (p: TParam) a -> p.Name, a) f.Params args |> Map.ofList
                if f.Requires |> List.forall (fun r -> ev.Holds(r, env) = Some true) then
                    found <- found + 1
                    let result = try Some(ev.Run(f, args)) with _ -> None
                    match result with
                    | Some value ->
                        let label = "p" + string i + "." + f.Name + "." + string found
                        let literals = List.map2 (fun (p: TParam) a -> csLiteral p.Ty a) f.Params args |> String.concat ", "
                        calls.Add("        Case(\"" + label + "\", () => T" + string i + ".P." + pascal f.Name + "(" + literals + "));")
                        expected.Add((label, valueText value))
                    | None -> ()
    Assert.True(expected.Count > 100, "too few cases: " + string expected.Count)
    let got = buildAndRunFull langText "" framework (List.ofSeq sources) (List.ofSeq calls)
    for label, value in expected do
        Assert.Equal(value, got.[label])

let private differentialAt = differentialFull false

let private differentialOn = differentialAt "7.3" 703

[<Fact>]
let ``the programs of the repository run in C# as in the evaluator`` () = differentialOn "net10.0"

// 0.9: the same programs, in the style of C# 8 (nullable reference types) and of the newest C# (file-scoped namespace)
[<Fact>]
let ``they run the same in the style of C# 8`` () = differentialAt "8.0" 800 "net10.0"

[<Fact>]
let ``they run the same in the style of the newest C#`` () = differentialAt "14.0" 1400 "net10.0"

// 1.1: with --int big, the same results, Quod's int being a BigInteger
[<Fact>]
let ``they run the same with big integers`` () = differentialFull true "14.0" 1400 "net10.0"

[<Fact>]
let ``they do on .NET Framework 4.7.2 too, where it can be built`` () =
    let pack = @"C:\Program Files (x86)\Reference Assemblies\Microsoft\Framework\.NETFramework\v4.7.2"
    if OperatingSystem.IsWindows() && Directory.Exists pack then differentialOn "net472"

let private traps =
    lazy
        (let unchecked' =
            "fn class(string: int, params: int) -> int { let object = string + params; return object; }\n"
            + "fn scopes(c: bool) -> int { if c { let x = 1; } let x = 2; return x; }\n"
            + "fn forall_then_let(xs: seq<int>) -> int requires forall i in 0..len(xs): xs[i] > 0 { let i = 7; return i; }\n"
            + "fn empty_tuples() -> seq<(int, int)> { [] }\n"
            + "fn nested_empty(xs: seq<seq<int>>) -> seq<seq<int>> { [[]] + xs }\n"
            + "fn len_of(xs: seq<int>) -> int { len(xs) }\n"
            + "fn empty_arg() -> int { len_of([]) }\n"
            + "fn huge() -> int { 9223372036854775807 }\n"
            + "fn beyond() -> int { huge() + 1 }\n"
            + "fn down(n: nat) -> int decreases n { if n == 0 { 0 } else { 1 + down(n - 1) } }\n"
            + "fn need(x: int) -> int requires x > 0 { x }\n"
            + "fn sorted_only(xs: seq<int>) -> int requires forall i in 0..len(xs) - 1: xs[i] <= xs[i + 1] { len(xs) }\n"
            + "fn eq_seq(a: seq<int>, b: seq<int>) -> bool { a == b }\n"
            + "fn back(n: nat) -> int { n - 1 }\n"
            + "fn nats(xs: seq<nat>) -> int { len(xs) }\n"
            + "fn nested_ints(xs: seq<(int, seq<int>)>) -> seq<(int, seq<int>)> { xs + xs[..1] }\n"
            + "fn search(xs: seq<int>, x: int) -> int { let mut i = 0; while i < len(xs) invariant 0 <= i && i <= len(xs) decreases len(xs) - i { if xs[i] == x { return i; } i = i + 1; } return -1; }\n"
         let checked' = "fn wrong(x: int) -> int ensures result > x { return x; }\nfn out_of_bounds(xs: seq<int>) -> int { return xs[3]; }\n"
         let big n = "(" + string n + "L)"
         let arr (xs: int list) = "new long[] { " + (xs |> List.map big |> String.concat ", ") + " }"
         buildAndRun "net10.0"
             [ generated 0 unchecked' Set.empty false
               generated 1 checked' (set [ "wrong"; "out_of_bounds" ]) false
               generated 2 unchecked' Set.empty true ]
             [ "        Case(\"keywords\", () => T0.P.Class(" + big 2 + ", " + big 3 + "));"
               "        Case(\"scopes\", () => T0.P.Scopes(true));"
               "        Case(\"lambda then let\", () => T2.P.ForallThenLet(" + arr [ 1 ] + "));"
               "        Case(\"empty tuples\", () => T0.P.EmptyTuples());"
               "        Case(\"nested empty\", () => T0.P.NestedEmpty(new System.Collections.Generic.IReadOnlyList<long>[] { " + arr [ 1 ] + " }));"
               "        Case(\"empty arg\", () => T0.P.EmptyArg());"
               "        Case(\"huge\", () => T0.P.Huge());"
               "        Case(\"beyond\", () => T0.P.Beyond());"
               "        Case(\"deep\", () => T0.P.Down(" + big 100000000 + "));"
               "        Case(\"requires\", () => T0.P.Need(" + big -1 + "));"
               "        Case(\"null\", () => T0.P.LenOf((IReadOnlyList<long>)null));"
               "        Case(\"null ints\", () => T0.P.LenOf((IReadOnlyList<int>)null));"
               "        Case(\"ints\", () => T0.P.LenOf(new int[] { 1, 2, 3 }));"
               "        Case(\"negative nat\", () => T0.P.Back(" + big -5 + "));"
               "        Case(\"negative in a list, left\", () => T0.P.Nats(" + arr [ -3 ] + "));"
               "        Case(\"negative in a list, checked\", () => T2.P.Nats(" + arr [ -3 ] + "));"
               "        Case(\"longs\", () => T0.P.LenOf(new List<long> { 1L, 2L }));"
               "        Case(\"nested ints\", () => T0.P.NestedInts(new (int, IReadOnlyList<int>)[] { (1, new int[] { 2, 3 }), (4, new int[0]) }));"
               "        Case(\"sorted ints\", () => T0.P.Search(new int[] { 1, 3, 5 }, 3));"
               "        Case(\"quantified left\", () => T0.P.SortedOnly(" + arr [ 2; 1 ] + "));"
               "        Case(\"quantified checked\", () => T2.P.SortedOnly(" + arr [ 2; 1 ] + "));"
               "        Case(\"same content\", () => T0.P.EqSeq(" + arr [ 1; 2 ] + ", " + arr [ 1; 2 ] + "));"
               "        Case(\"other content\", () => T0.P.EqSeq(" + arr [ 1; 2 ] + ", " + arr [ 1; 3 ] + "));"
               "        Case(\"unproved\", () => T1.P.Wrong(" + big 1 + "));"
               "        Case(\"bounds\", () => T1.P.OutOfBounds(" + arr [ 1 ] + "));" ])

[<Theory>]
[<InlineData("keywords", "5")>]
[<InlineData("scopes", "2")>]
[<InlineData("lambda then let", "7")>]
[<InlineData("empty tuples", "[]")>]
[<InlineData("nested empty", "[[], [1]]")>]
[<InlineData("empty arg", "0")>]
[<InlineData("huge", "9223372036854775807")>]
// a long in checked: the proved result, or an exception, where Python is exact
[<InlineData("beyond", "!OverflowException")>]
[<InlineData("deep", "!InsufficientExecutionStackException")>]
[<InlineData("requires", "!ArgumentException")>]
[<InlineData("null", "!ArgumentNullException")>]
[<InlineData("null ints", "!ArgumentNullException")>]
[<InlineData("ints", "3")>]
[<InlineData("negative nat", "!ArgumentException")>]
[<InlineData("negative in a list, left", "1")>]
[<InlineData("negative in a list, checked", "!ArgumentException")>]
[<InlineData("longs", "2")>]
[<InlineData("nested ints", "[(1, [2, 3]), (4, []), (1, [2, 3])]")>]
[<InlineData("sorted ints", "1")>]
[<InlineData("quantified left", "2")>]
[<InlineData("quantified checked", "!ArgumentException")>]
[<InlineData("same content", "true")>]
[<InlineData("other content", "false")>]
[<InlineData("unproved", "!QuodContractException")>]
[<InlineData("bounds", "!ArgumentOutOfRangeException")>]
let ``what differs from Python`` (label: string, expected: string) =
    // an array raises IndexOutOfRangeException where a List raises ArgumentOutOfRangeException
    let got = traps.Value.[label]
    if label = "bounds" then Assert.Contains("OutOfRange", got) else Assert.Equal(expected, got)

[<Fact>]
let ``the calling project can turn on the quantified requires with a symbol`` () =
    let src = "fn sorted_only(xs: seq<int>) -> int requires forall i in 0..len(xs) - 1: xs[i] <= xs[i + 1] { len(xs) }"
    let got =
        buildAndRunWith "QUOD_CHECK_REQUIRES" "net10.0" [ generated 0 src Set.empty false ]
            [ "        Case(\"bad\", () => T0.P.SortedOnly(new int[] { 2, 1 }));"
              "        Case(\"good\", () => T0.P.SortedOnly(new int[] { 1, 2 }));" ]
    Assert.Equal("!ArgumentException", got.["bad"])
    Assert.Equal("2", got.["good"])

[<Fact>]
let ``a check at the boundary reads as C#, without a double negation`` () =
    match generate "p.quod" (typedOf "fn f(b: int) -> int requires b != 0 { 1 / b }") Set.empty defaultOptions with
    | Ok code ->
        Assert.Contains("if ((b == 0L)) throw new ArgumentException", code)
        Assert.DoesNotContain("!(!", code)
    | Result.Error why -> failwith why

[<Fact>]
let ``an int is a long, computed in checked`` () =
    match generate "p.quod" (typedOf "fn f(x: int) -> int ensures result == x + 2 { x + 2 }") Set.empty defaultOptions with
    | Ok code ->
        Assert.DoesNotContain("BigInteger", code)
        Assert.DoesNotContain("System.Numerics", code)
        Assert.Contains("public static long F(long x)", code)
        Assert.Contains("return checked(x + 2L);", code)
    | Result.Error why -> failwith why

[<Fact>]
let ``a literal beyond long is refused with a message of Quod`` () =
    match generate "p.quod" (typedOf "fn f() -> int { 9223372036854775808 }") Set.empty defaultOptions with
    | Result.Error why -> Assert.Contains("does not fit a long", why)
    | Ok _ -> failwith "generated"

[<Fact>]
let ``the Euclidean division and remainder do not throw where the result fits a long`` () =
    let src = "fn m(a: int, b: int) -> int requires b != 0 { a % b }
fn d(a: int, b: int) -> int requires b != 0 { a / b }"
    let min' = "(-9223372036854775807L - 1L)"
    let got =
        buildAndRunWith "" "net10.0" [ generated 0 src Set.empty false ]
            [ "        Case(\"mod\", () => T0.P.M(-1L, " + min' + "));"
              "        Case(\"div min\", () => T0.P.D(" + min' + ", 3L));"
              "        Case(\"div by min\", () => T0.P.D(-7L, " + min' + "));"
              "        Case(\"div minus one\", () => T0.P.D(" + min' + ", -1L));" ]
    Assert.Equal("9223372036854775807", got.["mod"])
    Assert.Equal("-3074457345618258603", got.["div min"])
    Assert.Equal("1", got.["div by min"])
    Assert.Equal("!OverflowException", got.["div minus one"])

[<Fact>]
let ``two functions with the same public name are refused`` () =
    match generate "p.quod" (typedOf "fn foo_bar() -> int { 1 } fn fooBar() -> int { 2 }") Set.empty defaultOptions with
    | Result.Error why -> Assert.Contains("FooBar", why)
    | Ok _ -> failwith "generated"

[<Fact>]
let ``a function named like its file does not name the class`` () =
    match generate "rotate.quod" (typedOf "fn rotate() -> int { 1 }") Set.empty defaultOptions with
    | Ok code ->
        Assert.Contains("class RotateModule", code)
        Assert.Contains("public static long Rotate()", code)
    | Result.Error why -> failwith why

[<Fact>]
let ``a namespace that is not one is refused`` () =
    match generate "p.quod" (typedOf "fn f() -> int { 1 }") Set.empty { defaultOptions with Namespace = "a b" } with
    | Result.Error why -> Assert.Contains("namespace", why)
    | Ok _ -> failwith "generated"

[<Fact>]
let ``the comment of a public method says which requires it leaves to the caller`` () =
    let src = "fn f(xs: seq<int>, n: int) -> int requires n > 0 requires forall i in 0..len(xs): xs[i] > 0 ensures result == n { n }"
    match generate "p.quod" (typedOf src) Set.empty defaultOptions with
    | Ok code ->
        Assert.Contains("requires n &gt; 0 (checked)", code)
        Assert.Contains("NOT CHECKED, the caller's duty, unless QUOD_CHECK_REQUIRES is defined: requires forall", code)
    | Result.Error why -> failwith why

[<Fact>]
let ``maps and sets run in C# as in Python`` () =
    let src =
        "fn lookup(m: map<string, nat>, k: string) -> nat requires k in m { m[k] }
"
        + "fn bumped(m: map<int, nat>, k: int, j: int) -> nat requires j in put(m, k, if k in m { m[k] + 1 } else { 1 }) { put(m, k, if k in m { m[k] + 1 } else { 1 })[j] }
"
        + "fn size_of(s: set<int>) -> nat { len(s) }
"
        + "fn domain_size(m: map<int, int>) -> nat { len(keys(m)) }
"
        + "fn both_size(a: set<int>, b: set<int>) -> nat { len(union(a, b)) }
"
        + "fn common_size(a: set<int>, b: set<int>) -> nat { len(inter(a, b)) }
"
        + "fn has_str(s: set<string>, x: string) -> bool { x in add(s, \"b\") }
"
        + "fn same(a: map<int, int>, b: map<int, int>) -> bool { a == b }
"
        + "fn small_size() -> nat { len(map_of([(\"a\", 1), (\"b\", 2), (\"a\", 3)])) }
"
        + "fn dropped(m: map<int, int>, k: int) -> bool { !(k in remove(m, k)) }
"
    let dict (pairs: (string * int) list) = "new Dictionary<string, long> { " + (pairs |> List.map (fun (k, v) -> "{ \"" + k + "\", " + string v + "L }") |> String.concat ", ") + " }"
    let idict (pairs: (int * int) list) = "new Dictionary<long, long> { " + (pairs |> List.map (fun (k, v) -> "{ " + string k + "L, " + string v + "L }") |> String.concat ", ") + " }"
    let iset (xs: int list) = "new HashSet<long> { " + (xs |> List.map (fun x -> string x + "L") |> String.concat ", ") + " }"
    let got =
        buildAndRunWith "" "net10.0" [ generated 0 src Set.empty false ]
            [ "        Case(\"lookup\", () => T0.P.Lookup(" + dict [ "a", 3; "b", 4 ] + ", \"b\"));"
              "        Case(\"lookup absent\", () => T0.P.Lookup(" + dict [ "a", 3 ] + ", \"z\"));"
              "        Case(\"bumped\", () => T0.P.Bumped(" + idict [ 1, 2 ] + ", 1L, 1L));"
              "        Case(\"bumped new\", () => T0.P.Bumped(" + idict [ 1, 2 ] + ", 5L, 5L));"
              "        Case(\"size\", () => T0.P.SizeOf(" + iset [ 1; 2; 3 ] + "));"
              "        Case(\"domain\", () => T0.P.DomainSize(" + idict [ 1, 2; 3, 4 ] + "));"
              "        Case(\"union\", () => T0.P.BothSize(" + iset [ 1; 2 ] + ", " + iset [ 2; 3 ] + "));"
              "        Case(\"inter\", () => T0.P.CommonSize(" + iset [ 1; 2 ] + ", " + iset [ 2; 3 ] + "));"
              "        Case(\"has string\", () => T0.P.HasStr(new HashSet<string> { \"a\" }, \"b\"));"
              "        Case(\"same\", () => T0.P.Same(" + idict [ 1, 2; 3, 4 ] + ", " + idict [ 3, 4; 1, 2 ] + "));"
              "        Case(\"not same\", () => T0.P.Same(" + idict [ 1, 2 ] + ", " + idict [ 1, 3 ] + "));"
              "        Case(\"small\", () => T0.P.SmallSize());"
              "        Case(\"dropped\", () => T0.P.Dropped(" + idict [ 1, 2 ] + ", 1L));" ]
    Assert.Equal("4", got.["lookup"])
    Assert.StartsWith("!", got.["lookup absent"])
    Assert.Equal("3", got.["bumped"])
    Assert.Equal("1", got.["bumped new"])
    Assert.Equal("3", got.["size"])
    Assert.Equal("2", got.["domain"])
    Assert.Equal("3", got.["union"])
    Assert.Equal("1", got.["inter"])
    Assert.Equal("true", got.["has string"])
    Assert.Equal("true", got.["same"])
    Assert.Equal("false", got.["not same"])
    Assert.Equal("2", got.["small"])
    Assert.Equal("true", got.["dropped"])

[<Fact>]
let ``what C# cannot hold yet is refused by Quod`` () =
    match generate "p.quod" (typedOf "fn f(m: map<int, seq<string>>) -> nat { len(m) }") Set.empty defaultOptions with
    | Result.Error why -> Assert.Contains("not generated for C#", why)
    | Ok _ -> failwith "generated"
    // since 1.1 a struct may hold a map or a set (see the test of Reg)
    match generate "p.quod" (typedOf "struct Box { items: set<int> }
fn f(b: Box) -> nat { len(b.items) }") Set.empty defaultOptions with
    | Ok code -> Assert.Contains("public HashSet<long> Items { get { return new HashSet<long>(_f0); } }", code)
    | Result.Error why -> failwith why

[<Fact>]
let ``sorted runs in C#, in the order of scalar values for strings`` () =
    let src =
        "fn first_int(s: set<int>) -> int requires len(s) > 0 { sorted(s)[0] }\n"
        + "fn last_key(m: map<int, int>) -> int requires len(m) > 0 { sorted_keys(m)[len(m) - 1] }\n"
        + "fn count_sorted(s: set<string>) -> nat { len(sorted(s)) }\n"
        + "fn first_code(s: set<string>) -> nat requires len(s) > 0 && len(sorted(s)[0]) > 0 { code(sorted(s)[0][0]) }\n"
    let got =
        buildAndRunWith "" "net10.0" [ generated 0 src Set.empty false ]
            [ "        Case(\"first\", () => T0.P.FirstInt(new HashSet<long> { 5L, -2L, 9L }));"
              "        Case(\"last key\", () => T0.P.LastKey(new Dictionary<long, long> { { 4L, 1L }, { 7L, 2L }, { 1L, 3L } }));"
              "        Case(\"count\", () => T0.P.CountSorted(new HashSet<string> { \"b\", \"a\", \"c\" }));"
              // U+FF5E (one UTF-16 unit) comes before U+1F600 (two) by scalar value, and after it in UTF-16 order
              "        Case(\"first by scalar\", () => T0.P.FirstCode(new HashSet<string> { \"\\uFF5E\", \"\\uD83D\\uDE00\" }));" ]
    Assert.Equal("-2", got.["first"])
    Assert.Equal("7", got.["last key"])
    Assert.Equal("3", got.["count"])
    Assert.Equal("65374", got.["first by scalar"])

[<Fact>]
let ``tuples and structs as keys run in C#`` () =
    let src =
        "struct Pt { x: int, y: int }\n"
        + "fn cell(m: map<Pt, int>, p: Pt) -> int requires p in m { m[p] }\n"
        + "fn cells(s: set<Pt>) -> nat { len(add(s, Pt(1, 2))) }\n"
        + "fn pairs(s: set<(int, int)>) -> int requires len(s) > 0 { sorted(s)[0].1 }\n"
        + "fn seen(s: set<(int, int)>, x: int, y: int) -> bool { (x, y) in s }\n"
    let got =
        buildAndRunWith "" "net10.0" [ generated 0 src Set.empty false ]
            [ "        Case(\"cell\", () => T0.P.Cell(new Dictionary<T0.P.Pt, long> { { new T0.P.Pt(1L, 2L), 7L } }, new T0.P.Pt(1L, 2L)));"
              "        Case(\"cells\", () => T0.P.Cells(new HashSet<T0.P.Pt> { new T0.P.Pt(1L, 2L), new T0.P.Pt(3L, 4L) }));"
              "        Case(\"pairs\", () => T0.P.Pairs(new HashSet<(long, long)> { (2L, 1L), (1L, 9L), (1L, 3L) }));"
              "        Case(\"seen\", () => T0.P.Seen(new HashSet<(long, long)> { (2L, 1L) }, 2L, 1L));" ]
    Assert.Equal("7", got.["cell"])
    Assert.Equal("2", got.["cells"])
    Assert.Equal("3", got.["pairs"])
    Assert.Equal("true", got.["seen"])

[<Fact>]
let ``a null map or set is an ArgumentNullException`` () =
    let src = "fn size_of(m: map<int, int>, s: set<int>) -> nat { len(m) + len(s) }\n"
    let got =
        buildAndRunWith "" "net10.0" [ generated 0 src Set.empty false ]
            [ "        Case(\"null map\", () => T0.P.SizeOf(null, new HashSet<long>()));"
              "        Case(\"null set\", () => T0.P.SizeOf(new Dictionary<long, long>(), null));" ]
    Assert.Equal("!ArgumentNullException", got.["null map"])
    Assert.Equal("!ArgumentNullException", got.["null set"])

[<Fact>]
let ``a map with string values runs in C# as in Python`` () =
    let src =
        "fn greeting(m: map<string, string>, k: string, d: string) -> string { if k in m { m[k] } else { d } }\n"
        + "fn size_after(m: map<string, string>, k: string, v: string) -> nat { len(put(m, k, v)) }\n"
        + "fn value_after(m: map<string, string>, k: string, v: string) -> string { put(m, k, v)[k] }\n"
        + "fn value_len(m: map<string, string>, k: string) -> nat requires k in m { len(m[k]) }\n"
        + "fn same(a: map<string, string>, b: map<string, string>) -> bool { a == b }\n"
        + "fn literal_len() -> nat { len(map_of([(\"a\", \"xyz\"), (\"b\", \"\")])[\"a\"]) }\n"
        + "fn numbered(n: nat) -> map<nat, string> {\n  let mut m: map<nat, string> = map_of([]);\n  let mut i: nat = 0;\n  while i < n invariant 0 <= i && i <= n decreases n - i { m = put(m, i, \"line\"); i = i + 1; }\n  m\n}\n"
        + "fn numbered_size(n: nat) -> nat { len(numbered(n)) }\n"
        + "fn nested(m: map<string, set<string>>, k: string) -> bool { k in m }\n"
    // the runner shows a string as a list of its characters
    let shown (text: string) = "[" + String.Join(", ", text |> Seq.map string) + "]"
    let dict (pairs: (string * string) list) = "new Dictionary<string, string> { " + (pairs |> List.map (fun (k, v) -> "{ \"" + k + "\", \"" + v + "\" }") |> String.concat ", ") + " }"
    let got =
        buildAndRunWith "" "net10.0" [ generated 0 src Set.empty false ]
            [ "        Case(\"greeting\", () => T0.P.Greeting(" + dict [ "a", "hi" ] + ", \"a\", \"none\"));"
              "        Case(\"greeting absent\", () => T0.P.Greeting(" + dict [ "a", "hi" ] + ", \"z\", \"none\"));"
              "        Case(\"size after new\", () => T0.P.SizeAfter(" + dict [ "a", "hi" ] + ", \"b\", \"x\"));"
              "        Case(\"size after replace\", () => T0.P.SizeAfter(" + dict [ "a", "hi" ] + ", \"a\", \"x\"));"
              "        Case(\"value after\", () => T0.P.ValueAfter(" + dict [ "a", "hi" ] + ", \"a\", \"\\u00e9x\"));"
              "        Case(\"value len\", () => T0.P.ValueLen(" + dict [ "a", "\\u00e9\\u65e5" ] + ", \"a\"));"
              "        Case(\"same\", () => T0.P.Same(" + dict [ "a", "x"; "b", "y" ] + ", " + dict [ "b", "y"; "a", "x" ] + "));"
              "        Case(\"not same\", () => T0.P.Same(" + dict [ "a", "x" ] + ", " + dict [ "a", "z" ] + "));"
              "        Case(\"literal\", () => T0.P.LiteralLen());"
              "        Case(\"numbered\", () => T0.P.NumberedSize(4L));"
              "        Case(\"null\", () => T0.P.Greeting(null, \"a\", \"d\"));" ]
    Assert.Equal(shown "hi", got.["greeting"])
    Assert.Equal(shown "none", got.["greeting absent"])
    Assert.Equal("2", got.["size after new"])
    Assert.Equal("1", got.["size after replace"])
    Assert.Equal(shown "éx", got.["value after"])
    Assert.Equal("2", got.["value len"])
    Assert.Equal("true", got.["same"])
    Assert.Equal("false", got.["not same"])
    Assert.Equal("3", got.["literal"])
    Assert.Equal("4", got.["numbered"])
    Assert.Equal("!ArgumentNullException", got.["null"])

[<Fact>]
let ``a map with lists of numbers as values runs in C# as in Python`` () =
    let src =
        "fn first_of(m: map<string, seq<int>>, k: string) -> int requires k in m && len(m[k]) > 0 { m[k][0] }\n"
        + "fn count_of(m: map<string, seq<int>>, k: string) -> nat requires k in m { len(m[k]) }\n"
        + "fn push(m: map<string, seq<int>>, k: string, x: int) -> nat { len(put(m, k, (if k in m { m[k] } else { [] }) + [x])[k]) }\n"
        + "fn same(a: map<string, seq<int>>, b: map<string, seq<int>>) -> bool { a == b }\n"
        + "fn grouped(n: nat) -> map<nat, seq<nat>> {\n  let mut m: map<nat, seq<nat>> = map_of([]);\n  let mut i: nat = 0;\n  while i < n invariant 0 <= i && i <= n decreases n - i { m = put(m, i, [i, i]); i = i + 1; }\n  m\n}\n"
        + "fn grouped_total(n: nat) -> nat { len(grouped(n)) }\n"
    let dict (pairs: (string * int list) list) =
        "new Dictionary<string, IReadOnlyList<long>> { "
        + (pairs |> List.map (fun (k, v) -> "{ \"" + k + "\", new long[] { " + (v |> List.map (fun x -> string x + "L") |> String.concat ", ") + " } }") |> String.concat ", ") + " }"
    let got =
        buildAndRunWith "" "net10.0" [ generated 0 src Set.empty false ]
            [ "        Case(\"first\", () => T0.P.FirstOf(" + dict [ "a", [ 7; 8 ] ] + ", \"a\"));"
              "        Case(\"count\", () => T0.P.CountOf(" + dict [ "a", [ 7; 8; 9 ] ] + ", \"a\"));"
              "        Case(\"push new\", () => T0.P.Push(" + dict [ "a", [ 1 ] ] + ", \"b\", 5L));"
              "        Case(\"push old\", () => T0.P.Push(" + dict [ "a", [ 1 ] ] + ", \"a\", 5L));"
              "        Case(\"same\", () => T0.P.Same(" + dict [ "a", [ 1; 2 ] ] + ", " + dict [ "a", [ 1; 2 ] ] + "));"
              "        Case(\"not same\", () => T0.P.Same(" + dict [ "a", [ 1; 2 ] ] + ", " + dict [ "a", [ 1; 3 ] ] + "));"
              "        Case(\"grouped\", () => T0.P.GroupedTotal(3L));" ]
    Assert.Equal("7", got.["first"])
    Assert.Equal("3", got.["count"])
    Assert.Equal("1", got.["push new"])
    Assert.Equal("2", got.["push old"])
    Assert.Equal("true", got.["same"])
    Assert.Equal("false", got.["not same"])
    Assert.Equal("3", got.["grouped"])

// --- the C# version (0.9): what the generated code looks like, by version ---------------------------

[<Fact>]
let ``a C# version is read as the command line, MSBuild and a project say it`` () =
    let read t = match parseLangVersion t with Ok v -> v | Result.Error why -> failwith why
    Assert.Equal(703, read "7.3")
    Assert.Equal(800, read "8")
    Assert.Equal(800, read "8.0")
    Assert.Equal(1200, read "12.0")
    Assert.Equal(latestLangVersion, read "latest")
    Assert.Equal(latestLangVersion, read "default")
    Assert.Equal(latestLangVersion, read "preview")
    // a version the generator does not know yet is written as the newest it knows
    Assert.Equal(latestLangVersion, read "99")
    for bad in [ "7.2"; "7"; "6"; "abc"; ""; "8.x" ] do
        Assert.True((match parseLangVersion bad with Result.Error _ -> true | Ok _ -> false), bad)

[<Fact>]
let ``the nullable annotations come with C# 8, the namespace of the file with C# 10`` () =
    let text (lang: int) =
        match generate "p.quod" (typedOf "fn f(x: int) -> int ensures result == x + 1 { x + 1 }") Set.empty { defaultOptions with Namespace = "N"; LangVersion = lang } with
        | Ok code -> code
        | Result.Error why -> failwith why
    let old, eight, ten = text 703, text 800, text 1000
    Assert.DoesNotContain("#nullable", old)
    Assert.Contains("namespace N\n{\n", old)
    Assert.Contains("#nullable enable", eight)
    Assert.Contains("namespace N\n{\n", eight)
    Assert.Contains("#nullable enable", ten)
    Assert.Contains("namespace N;\n", ten)
    Assert.DoesNotContain("\n{\n    public static class", ten)
    Assert.Contains("\npublic static class P\n{\n", ten)
    // the default is the newest
    Assert.Equal(text latestLangVersion, (match generate "p.quod" (typedOf "fn f(x: int) -> int ensures result == x + 1 { x + 1 }") Set.empty { defaultOptions with Namespace = "N" } with Ok c -> c | Result.Error w -> failwith w))

// --- recursive types (0.14) --------------------------------------------------------------------

[<Fact>]
let ``a type that holds itself is a C# class that holds itself, equal by value`` () =
    let src =
        "enum Tree { Leaf, Node(Tree, int, Tree) }\n"
        + "struct Rose { value: int, kids: seq<Rose> }\n"
        + "fn sum(t: Tree) -> int decreases t { match t { Leaf => 0, Node(l, v, r) => sum(l) + v + sum(r) } }\n"
        + "fn build(n: nat) -> Tree decreases n { if n == 0 { Leaf } else { Node(build(n - 1), n, Leaf) } }\n"
        + "fn total(r: Rose) -> int decreases r { r.value + forest(r, 0) }\n"
        + "fn forest(r: Rose, i: nat) -> int requires i <= len(r.kids) decreases r, len(r.kids) - i { if i == len(r.kids) { 0 } else { total(r.kids[i]) + forest(r, i + 1) } }\n"
        + "fn demo() -> int { sum(build(100)) }\n"
        + "fn rose_demo() -> int { total(Rose(1, [Rose(2, []), Rose(3, [Rose(4, [])])])) }\n"
        + "fn same() -> bool { build(3) == build(3) && build(3) != build(4) }\n"
    let got =
        buildAndRun "net10.0" [ generated 0 src Set.empty false ]
            [ "        Case(\"demo\", () => T0.P.Demo());"
              "        Case(\"rose\", () => T0.P.RoseDemo());"
              "        Case(\"same\", () => T0.P.Same());" ]
    Assert.Equal("5050", got.["demo"])
    Assert.Equal("10", got.["rose"])
    Assert.Equal("true", got.["same"])

// --- the match statement (0.15) ----------------------------------------------------------------

[<Fact>]
let ``a match statement is a chain of ifs in C#, and runs`` () =
    let src =
        "enum Tree { Leaf, Node(Tree, int, Tree) }\n"
        + "fn build(n: nat) -> Tree decreases n { if n == 0 { Leaf } else { Node(build(n - 1), n, Leaf) } }\n"
        + "fn largest(t: Tree) -> int decreases t {\n  match t {\n    Leaf => {\n      0\n    }\n    Node(l, v, r) => {\n      let a = largest(l);\n      let b = largest(r);\n      let m = if a > b { a } else { b };\n      if v > m { v } else { m }\n    }\n  }\n}\n"
        + "fn root_or(t: Tree, d: int) -> int ensures result == (match t { Leaf => d, Node(_, v, _) => v }) {\n  match t {\n    Node(_, v, _) => {\n      return v;\n    }\n    _ => {\n      return d;\n    }\n  }\n}\n"
        + "fn demo() -> int { largest(build(20)) * 100 + root_or(build(3), 7) * 10 + root_or(Leaf, 7) }\n"
    let got = buildAndRun "net10.0" [ generated 0 src Set.empty false ] [ "        Case(\"demo\", () => T0.P.Demo());" ]
    Assert.Equal("2037", got.["demo"])

[<Fact>]
let ``a match statement of a single case returns from its block in C#`` () =
    let src = "enum Box { B(int) }\nfn get(b: Box) -> int ensures result == (match b { B(x) => x }) {\n  match b {\n    B(x) => {\n      return x;\n    }\n  }\n}\nfn demo() -> int { get(B(42)) }\n"
    let got = buildAndRun "net10.0" [ generated 0 src Set.empty false ] [ "        Case(\"demo\", () => T0.P.Demo());" ]
    Assert.Equal("42", got.["demo"])

// --- struct update (1.0) ----------------------------------------------------------------------

[<Fact>]
let ``a struct update builds a new value in C#, a computed one read once`` () =
    let src =
        "struct Pt { x: int, y: nat, name: string }\n"
        + "fn origin() -> Pt { Pt(0, 0, \"o\") }\n"
        + "fn shift(p: Pt, d: int) -> Pt ensures result.x == p.x + d { p with { x: p.x + d } }\n"
        + "fn demo() -> int { let a = shift(origin(), 5); let b = origin() with { y: 2 }; a.x * 10 + b.y }\n"
    let got = buildAndRun "net10.0" [ generated 0 src Set.empty false ] [ "        Case(\"demo\", () => T0.P.Demo());" ]
    Assert.Equal("52", got.["demo"])

// 1.1: Quod's int as a BigInteger (--int big): exact at any size, for a program whose values pass a long
[<Fact>]
let ``with big integers, an int is exact beyond a long`` () =
    let src = "fn sq(x: int) -> int ensures result == x * x { x * x }
fn big() -> int { 123456789012345678901234567890 }
fn m(a: int, b: int) -> int requires b != 0 { a % b }
fn d(a: int, b: int) -> int requires b != 0 { a / b }
fn narrow(x: int) -> i64 requires -9223372036854775808 <= x && x <= 9223372036854775807 { to_i64(x) }
fn total(xs: seq<int>) -> int { let mut s = 0; let mut i = 0; while i < len(xs) invariant 0 <= i && i <= len(xs) decreases len(xs) - i { s = s + xs[i]; i = i + 1; } return s; }"
    let name, code = generatedBig 0 src Set.empty false
    Assert.Contains("using System.Numerics;", code)
    Assert.Contains("public static BigInteger Sq(BigInteger x)", code)
    let got =
        buildAndRunFull "14.0" "" "net10.0" [ name, code ]
            [ "        Case(\"sq\", () => T0.P.Sq(10000000000L));"
              "        Case(\"big\", () => T0.P.Big());"
              "        Case(\"mod\", () => T0.P.M(-7L, 3L));"
              "        Case(\"div\", () => T0.P.D(BigInteger.Parse(\"-100000000000000000000\"), 3L));"
              "        Case(\"narrow\", () => T0.P.Narrow(-9223372036854775807L - 1L));"
              "        Case(\"total\", () => T0.P.Total(new BigInteger[] { long.MaxValue, long.MaxValue, 2 }));" ]
    Assert.Equal("100000000000000000000", got.["sq"])
    Assert.Equal("123456789012345678901234567890", got.["big"])
    Assert.Equal("2", got.["mod"])
    Assert.Equal("-33333333333333333334", got.["div"])
    Assert.Equal("-9223372036854775808", got.["narrow"])
    Assert.Equal("18446744073709551616", got.["total"])

// 1.1: a struct may hold a map or a set: compared by content, and copied as it comes in and goes out
[<Fact>]
let ``a struct holding a map and a set compares them by content and keeps its own copy`` () =
    let src = "struct Reg { names: map<string, int>, tags: set<int> }
fn make(m: map<string, int>, s: set<int>) -> Reg { Reg(m, s) }
fn has(r: Reg, k: string) -> bool { k in r.names }
fn tagged(r: Reg, x: int) -> bool { x in r.tags }
fn names_of(r: Reg) -> map<string, int> { r.names }"
    let got =
        buildAndRun "net10.0" [ generated 0 src Set.empty false ]
            [ "        var d = new Dictionary<string, long> { { \"a\", 1L } };"
              "        var s = new HashSet<long> { 1L };"
              "        var r1 = T0.P.Make(d, s);"
              "        var r2 = T0.P.Make(new Dictionary<string, long> { { \"a\", 1L } }, new HashSet<long> { 1L });"
              "        Case(\"equal\", () => r1.Equals(r2) && r1 == r2 && r1.GetHashCode() == r2.GetHashCode());"
              "        Case(\"other\", () => r1.Equals(T0.P.Make(new Dictionary<string, long> { { \"a\", 2L } }, new HashSet<long> { 1L })));"
              "        d[\"b\"] = 2L; s.Add(5L);"
              "        Case(\"kept\", () => T0.P.Has(r1, \"b\") || T0.P.Tagged(r1, 5L));"
              "        ((Dictionary<string, long>)r1.Names)[\"c\"] = 3L; r1.Tags.Add(6L);"
              "        Case(\"read\", () => T0.P.Has(r1, \"c\") || T0.P.Tagged(r1, 6L));"
              "        ((Dictionary<string, long>)T0.P.NamesOf(r1))[\"e\"] = 4L;"
              "        Case(\"returned\", () => T0.P.Has(r1, \"e\"));"
              "        var set1 = new HashSet<T0.P.Reg> { r1 };"
              "        Case(\"in a set\", () => set1.Contains(r2));" ]
    Assert.Equal("true", got.["equal"])
    Assert.Equal("false", got.["other"])
    Assert.Equal("false", got.["kept"])
    Assert.Equal("false", got.["read"])
    Assert.Equal("false", got.["returned"])
    Assert.Equal("true", got.["in a set"])
