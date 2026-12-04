module Quod.Tests.RecursiveTypeTests

open System
open System.IO
open Xunit
open Quod.Diagnostics
open Quod.Typed
open Quod.Tests.VerifyTests

// --- recursive types (0.14): a type that holds itself, and a measure that is a value ----------------

let private tree = "enum Tree {\n  Leaf,\n  Node(Tree, int, Tree),\n}\n\n"

let private sum =
    "fn sum(t: Tree) -> int\n  decreases t\n{\n  match t {\n    Leaf => 0,\n    Node(l, v, r) => sum(l) + v + sum(r),\n  }\n}\n\n"

let private typeErrors (src: string) =
    let _, errs = Quod.Typecheck.check "test.quod" (Quod.Parser.parseProgram "test.quod" src)
    errs |> List.map (fun d -> d.Message)

let private rose =
    "struct Rose {\n  value: int,\n  kids: seq<Rose>,\n}\n\n"
    + "fn total(r: Rose) -> int\n  decreases r\n{\n  r.value + forest(r, 0)\n}\n\n"
    + "fn forest(r: Rose, i: nat) -> int\n  requires i <= len(r.kids)\n  decreases r, len(r.kids) - i\n{\n"
    + "  if i == len(r.kids) { 0 } else { total(r.kids[i]) + forest(r, i + 1) }\n}\n\n"

[<Fact>]
let ``a tree is a type that holds itself, and a recursion on a part of it decreases`` () =
    let src =
        tree + sum
        + "fn mirror(t: Tree) -> Tree\n  decreases t\n{\n  match t {\n    Leaf => Leaf,\n    Node(l, v, r) => Node(mirror(r), v, mirror(l)),\n  }\n}\n\n"
        + "fn left(t: Tree) -> Tree { match t { Leaf => Leaf, Node(l, _, _) => l } }\n"
        + "fn right(t: Tree) -> Tree { match t { Leaf => Leaf, Node(_, _, r) => r } }\n\n"
        + "lemma mirror_sum(t: Tree)\n  decreases t\n  ensures sum(mirror(t)) == sum(t)\n{\n  if t != Leaf {\n    mirror_sum(left(t));\n    mirror_sum(right(t));\n  }\n}\n\n"
        + "fn total(t: Tree) -> int\n  ensures result == sum(t)\n{\n  mirror_sum(t);\n  sum(mirror(t))\n}\n"
    assertProved src

[<Fact>]
let ``a call on the whole value, or on a value built again, does not decrease`` () =
    let again = tree + "fn bad(t: Tree) -> int\n  decreases t\n{\n  match t { Leaf => 0, Node(l, v, r) => bad(Node(l, v, r)) }\n}\n"
    Assert.Contains(verify again, fun d -> d.Message.Contains "recursive call decreases the measure")

[<Fact>]
let ``a measure in parts: a tree whose children are a sequence is walked by index`` () =
    assertProved (rose + "fn sample() -> int\n  ensures result == 10\n{\n  total(Rose(1, [Rose(2, []), Rose(3, [Rose(4, [])])]))\n}\n")
    // the second part grows: refused
    let wrong = rose.Replace("decreases r, len(r.kids) - i", "decreases r, i")
    Assert.Contains(verify wrong, fun d -> d.Message.Contains "recursive call decreases the measure")

[<Fact>]
let ``types that hold each other, and a generic type that holds itself, are proved`` () =
    let src =
        "enum Expr {\n  Num(int),\n  Add(Expr, Expr),\n  Block(seq<Stmt>, Expr),\n}\n\nenum Stmt {\n  Print(Expr),\n  Twice(Stmt),\n}\n\n"
        + "enum List<T> {\n  Nil,\n  Cons(T, List<T>),\n}\n\n"
        + "fn eval(e: Expr) -> int\n  decreases e\n{\n  match e {\n    Num(n) => n,\n    Add(a, b) => eval(a) + eval(b),\n    Block(_, last) => eval(last),\n  }\n}\n\n"
        + "fn length(xs: List<int>) -> nat\n  decreases xs\n{\n  match xs {\n    Nil => 0,\n    Cons(_, rest) => 1 + length(rest),\n  }\n}\n\n"
        + "fn upto(n: nat) -> List<int>\n  decreases n\n{\n  if n == 0 { Nil } else { Cons(n, upto(n - 1)) }\n}\n\n"
        + "lemma upto_length(n: nat)\n  decreases n\n  ensures length(upto(n)) == n\n{\n  if n > 0 { upto_length(n - 1); }\n}\n\n"
        + "fn sample() -> int\n  ensures result == 42\n{\n  eval(Add(Num(2), Block([Print(Num(1))], Num(40))))\n}\n"
    assertProved src

[<Fact>]
let ``a type without a value that ends, and a generic type that would need copies without end, are refused`` () =
    let errs = typeErrors "enum E {\n  A(E),\n  B(int, E),\n}\n\nstruct S {\n  next: S,\n}\n\nfn f(e: E) -> int { 0 }\n"
    Assert.Contains(errs, fun m -> m.Contains "the enum 'E' has no value that ends: each of its cases holds itself")
    Assert.Contains(errs, fun m -> m.Contains "the struct 'S' has no value that ends: it holds itself in a field")
    let deep = typeErrors "enum Deep<T> {\n  End,\n  More(Deep<seq<T>>),\n}\n\nfn f(d: Deep<int>) -> int { 0 }\n"
    Assert.Contains(deep, fun m -> m.Contains "would need copies without end")
    // a tree through a sequence ends: the sequence can be empty
    Assert.Empty(typeErrors "struct Node {\n  kids: seq<Node>,\n}\n\nfn f(n: Node) -> nat { len(n.kids) }\n")

[<Fact>]
let ``a loop's measure is one measure, and a decreases in parts is read back as written`` () =
    let loop = "fn f(n: nat) -> nat {\n  let mut i = 0;\n  while i < n\n    invariant i <= n\n    decreases n - i, 0\n  {\n    i = i + 1;\n  }\n  i\n}\n"
    Assert.Contains(typeErrors loop, fun m -> m.Contains "a loop's 'decreases' is one measure")
    let typed, _ = Quod.Typecheck.check "test.quod" (Quod.Parser.parseProgram "test.quod" rose)
    let forest = typed.Fns |> List.find (fun f -> f.Name = "forest")
    Assert.Equal("(r, len(r.kids) - i)", Quod.Printer.exprText (toSyntax forest.Decreases.Value))

[<Fact>]
let ``the evaluator measures a value by its size, and runs a long list`` () =
    Assert.Equal(3, Quod.Eval.sizeOf (Quod.Eval.VData("Node", [ Quod.Eval.VData("Leaf", []); Quod.Eval.VInt 1I; Quod.Eval.VData("Leaf", []) ])))
    Assert.True(Quod.Eval.measureBelow (Quod.Eval.VTuple [ Quod.Eval.VInt 3I; Quod.Eval.VInt 9I ]) (Quod.Eval.VTuple [ Quod.Eval.VInt 4I; Quod.Eval.VInt 0I ]))
    Assert.True(Quod.Eval.measureBelow (Quod.Eval.VTuple [ Quod.Eval.VInt 4I; Quod.Eval.VInt 0I ]) (Quod.Eval.VInt 4I))
    Assert.False(Quod.Eval.measureBelow (Quod.Eval.VInt 4I) (Quod.Eval.VTuple [ Quod.Eval.VInt 4I; Quod.Eval.VInt 0I ]))
    let src =
        "enum List {\n  Nil,\n  Cons(int, List),\n}\n\n"
        + "fn length(xs: List) -> nat\n  decreases xs\n{\n  match xs {\n    Nil => 0,\n    Cons(_, rest) => 1 + length(rest),\n  }\n}\n\n"
        + "fn upto(n: nat) -> List\n  decreases n\n{\n  if n == 0 { Nil } else { Cons(n, upto(n - 1)) }\n}\n"
    let typed, errs = Quod.Typecheck.check "test.quod" (Quod.Parser.parseProgram "test.quod" src)
    Assert.Empty errs
    let fns = typed.Fns |> List.map (fun f -> f.Name, f) |> Map.ofList
    let result =
        Quod.Eval.withBigStack (fun () ->
            let ev = Quod.Eval.Evaluator(fns, false, true)
            let xs = ev.Run(fns.["upto"], [ Quod.Eval.VInt 5000I ])
            ev.Run(fns.["length"], [ xs ]))
    Assert.Equal(Quod.Eval.VInt 5000I, result)

[<Fact>]
let ``in Python, a type that holds itself or a later type is annotated by its text, and runs`` () =
    let dir = Path.Combine(Path.GetTempPath(), "quod-rec-" + Guid.NewGuid().ToString "N")
    Directory.CreateDirectory dir |> ignore
    try
        let src = tree + sum + rose
        let path = Path.Combine(dir, "main.quod")
        File.WriteAllText(path, src)
        match Quod.Pipeline.check path src { Quod.Pipeline.defaultSettings with Z3 = Some z3Path } with
        | Quod.Pipeline.Checked(typed, r) ->
            match Quod.Pipeline.generate (Quod.Pipeline.Python false) path typed r false with
            | Ok g ->
                Assert.Contains("kids: \"list[Rose]\"", g.Code)
                Assert.Contains("f0: \"Tree\"", g.Code)
                File.WriteAllText(Path.Combine(dir, "main.py"), g.Code)
                let run = "import main as m; t = m.Node(m.Node(m.Leaf(), 1, m.Leaf()), 2, m.Leaf()); print(m.sum(t), m.total(m.Rose(1, [m.Rose(2, []), m.Rose(3, [])])))"
                let psi = Diagnostics.ProcessStartInfo("python", "-c \"" + run + "\"")
                psi.WorkingDirectory <- dir
                psi.RedirectStandardOutput <- true
                psi.RedirectStandardError <- true
                psi.UseShellExecute <- false
                use p = Diagnostics.Process.Start psi
                let out = p.StandardOutput.ReadToEnd() + p.StandardError.ReadToEnd()
                p.WaitForExit()
                Assert.Equal("3 6", out.Trim())
            | Result.Error why -> failwith why
        | other -> failwithf "not checked: %s" (other.GetType().Name)
    finally
        Directory.Delete(dir, true)
