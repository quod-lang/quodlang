module Quod.Tests.MatchStatementTests

open System
open System.IO
open Xunit
open Quod.Tests.VerifyTests

// --- the match statement (0.15): cases that are blocks ------------------------------------------

let private tree = "enum Tree {\n  Leaf,\n  Node(Tree, int, Tree),\n}\n\n"

let private sumMirror =
    "fn sum(t: Tree) -> int\n  decreases t\n{\n  match t {\n    Leaf => 0,\n    Node(l, v, r) => sum(l) + v + sum(r),\n  }\n}\n\n"
    + "fn mirror(t: Tree) -> Tree\n  decreases t\n{\n  match t {\n    Leaf => Leaf,\n    Node(l, v, r) => Node(mirror(r), v, mirror(l)),\n  }\n}\n\n"

let private largest =
    "fn largest(t: Tree) -> int\n  decreases t\n{\n  match t {\n    Leaf => {\n      0\n    }\n"
    + "    Node(l, v, r) => {\n      let a = largest(l);\n      let b = largest(r);\n      let m = if a > b { a } else { b };\n      if v > m { v } else { m }\n    }\n  }\n}\n\n"

let private rootOr =
    "fn root_or(t: Tree, d: int) -> int\n  ensures result == (match mirror(t) { Leaf => d, Node(_, v, _) => v })\n{\n"
    + "  match mirror(t) {\n    Node(_, v, _) => {\n      return v;\n    }\n    _ => {\n      return d;\n    }\n  }\n}\n\n"

let private typeErrors (src: string) =
    let _, errs = Quod.Typecheck.check "test.quod" (Quod.Parser.parseProgram "test.quod" src)
    errs |> List.map (fun d -> d.Message)

[<Fact>]
let ``a lemma by induction splits its cases with a match statement`` () =
    let src =
        tree + sumMirror
        + "lemma mirror_sum(t: Tree)\n  decreases t\n  ensures sum(mirror(t)) == sum(t)\n{\n  match t {\n    Leaf => {}\n    Node(l, _, r) => {\n      mirror_sum(l);\n      mirror_sum(r);\n    }\n  }\n}\n\n"
        + "fn total(t: Tree) -> int\n  ensures result == sum(t)\n{\n  mirror_sum(t);\n  sum(mirror(t))\n}\n"
    assertProved src

[<Fact>]
let ``cases end with a value or a return, change a local, and a computed value is matched once`` () =
    let src =
        tree + sumMirror + rootOr
        + "fn positive_root(t: Tree) -> int\n  ensures result >= 0\n{\n  let mut s = 0;\n  match t {\n    Node(_, v, _) => {\n      if v > 0 { s = v; }\n    }\n    _ => {}\n  }\n  s\n}\n"
    assertProved src

[<Fact>]
let ``a match statement names every case once, '_' last, and a name per field`` () =
    let enumT = "enum T { A, B(int), C(int, int) }\n"
    let fnOf (arms: string) = enumT + "fn f(t: T) -> int\n  ensures result >= 0\n{\n  match t {\n" + arms + "  }\n}\n"
    Assert.Contains("this 'match' forgets the case(s) 'C'", typeErrors (fnOf "    A => { return 0; }\n    B(x) => { return 1; }\n"))
    Assert.Contains("'_' comes last: it covers every case not named before it", typeErrors (fnOf "    _ => { return 0; }\n    A => { return 1; }\n"))
    Assert.Contains("the case 'B' has 1 field(s), 2 named", typeErrors (fnOf "    A => { return 0; }\n    B(x, y) => { return 1; }\n    C(x, y) => { return 2; }\n"))
    Assert.Contains("the case 'A' appears twice in this 'match'", typeErrors (fnOf "    A => { return 0; }\n    A => { return 1; }\n    _ => { return 2; }\n"))
    Assert.Contains("'T' has no case 'D'", typeErrors (fnOf "    D => { return 0; }\n    _ => { return 2; }\n"))
    Assert.Contains("'match' needs an enum, this is int", typeErrors "fn g(n: int) -> int {\n  match n {\n    A => { return 0; }\n  }\n  0\n}\n")
    // a single case, and a block for each case once the first is a block
    assertProved "enum Box { B(int) }\nfn get(b: Box) -> int\n  ensures result == (match b { B(x) => x })\n{\n  match b {\n    B(x) => {\n      return x;\n    }\n  }\n}\n"
    let e = Assert.ThrowsAny<exn>(fun () -> typeErrors (fnOf "    A => { return 0; }\n    _ => 1,\n") |> ignore)
    Assert.NotNull e

[<Fact>]
let ``a match statement prints back as written, and runs in Python`` () =
    let src = tree + sumMirror + largest + rootOr
    let printed = Quod.Printer.programText (Quod.Parser.parseProgram "test.quod" src)
    Assert.Contains("  match mirror(t) {\n    Node(_, v, _) => {\n      return v;\n    }\n    _ => {\n      return d;\n    }\n  }\n", printed)
    let dir = Path.Combine(Path.GetTempPath(), "quod-ms-" + Guid.NewGuid().ToString "N")
    Directory.CreateDirectory dir |> ignore
    try
        let path = Path.Combine(dir, "main.quod")
        File.WriteAllText(path, src)
        match Quod.Pipeline.check path src { Quod.Pipeline.defaultSettings with Z3 = Some z3Path } with
        | Quod.Pipeline.Checked(typed, r) ->
            match Quod.Pipeline.generate (Quod.Pipeline.Python false) path typed r false with
            | Ok g ->
                File.WriteAllText(Path.Combine(dir, "main.py"), g.Code)
                let run = "import main as m; t = m.Node(m.Node(m.Leaf(), 5, m.Leaf()), 2, m.Node(m.Leaf(), 9, m.Leaf())); print(m.largest(t), m.root_or(t, -1), m.root_or(m.Leaf(), -1))"
                let psi = Diagnostics.ProcessStartInfo("python", "-c \"" + run + "\"")
                psi.WorkingDirectory <- dir
                psi.RedirectStandardOutput <- true
                psi.RedirectStandardError <- true
                psi.UseShellExecute <- false
                use p = Diagnostics.Process.Start psi
                let out = p.StandardOutput.ReadToEnd() + p.StandardError.ReadToEnd()
                p.WaitForExit()
                Assert.Equal("9 2 -1", out.Trim())
            | Result.Error why -> failwith why
        | other -> failwithf "not checked: %s" (other.GetType().Name)
    finally
        Directory.Delete(dir, true)
