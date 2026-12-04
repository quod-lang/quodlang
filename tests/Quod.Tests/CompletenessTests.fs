module Quod.Tests.CompletenessTests

open Xunit
open Quod.Diagnostics
open Quod.Tests.VerifyTests

/// The completeness verdict of the single function `f` in `src` (whose proofs must pass).
let verdict (src: string) : Diagnostic option =
    let ds = verifyAll src
    let proofs = ds |> List.filter (fun d -> d.Kind = "proof")
    Assert.True(proofs.IsEmpty, "proofs should pass: " + String.concat " | " (proofs |> List.map toText))
    ds |> List.tryFind (fun d -> d.Kind = "completeness")

let assertDetermined (src: string) =
    match verdict src with
    | None -> ()
    | Some d -> failwith ("expected a determined contract, got: " + toText d)

/// Underspecified, with a witness that names result_a and result_b; returns the witness.
let assertUnderspecified (src: string) : Map<string, string> =
    match verdict src with
    | Some d when d.Status = "underspecified" ->
        Assert.Equal(Error, d.Severity)
        let w = Map.ofList d.Counterexample
        Assert.True(w.ContainsKey "result_a" && w.ContainsKey "result_b")
        Assert.NotEqual<string>(w.["result_a"], w.["result_b"])
        w
    | other -> failwith ("expected an underspecified contract, got: " + (other |> Option.map toText |> Option.defaultValue "determined"))

[<Fact>]
let ``complete contracts are determined`` () =
    assertDetermined "fn inc(x: int) -> int ensures result == x + 1 { x + 1 }"
    assertDetermined "fn max_of(a: int, b: int) -> int ensures result >= a && result >= b ensures result == a || result == b { if a >= b { a } else { b } }"
    assertDetermined "fn abs(x: int) -> int ensures result >= 0 ensures result == x || result == -x { if x < 0 { -x } else { x } }"
    assertDetermined "fn swap(p: (int, int)) -> (int, int) ensures result == (p.1, p.0) { (p.1, p.0) }"

[<Fact>]
let ``a lower bound alone is underspecified, with a confirmed witness`` () =
    let w = assertUnderspecified "fn f(x: int) -> int ensures result > x { x + 1 }"
    Assert.True(w.ContainsKey "x")

[<Fact>]
let ``clamp without its out-of-range cases is underspecified`` () =
    assertUnderspecified
        "fn clamp(x: int, lo: int, hi: int) -> int requires lo <= hi ensures lo <= result <= hi ensures lo <= x <= hi ==> result == x { if x < lo { lo } else { if x > hi { hi } else { x } } }"
    |> ignore

[<Fact>]
let ``a contract on the length only is underspecified (the lru_cache case)`` () =
    assertUnderspecified "fn f(xs: seq<int>) -> seq<int> ensures len(result) == len(xs) { xs }" |> ignore

[<Fact>]
let ``an upper bound over a sequence is underspecified`` () =
    assertUnderspecified
        "fn ub(xs: seq<int>) -> int requires len(xs) > 0 ensures forall i in 0..len(xs): xs[i] <= result { let mut m = xs[0]; let mut i = 1; while i < len(xs) invariant 1 <= i <= len(xs) invariant forall j in 0..i: xs[j] <= m decreases len(xs) - i { if xs[i] > m { m = xs[i]; } i = i + 1; } return m; }"
    |> ignore

let firstIndex (looseClause: string) =
    "fn find(xs: seq<int>, v: int) -> int\n"
    + "  ensures -1 <= result < len(xs)\n"
    + "  ensures result >= 0 ==> xs[result] == v\n"
    + "  ensures result == -1 ==> forall i in 0..len(xs): xs[i] != v\n"
    + looseClause
    + "{ let mut i = 0; while i < len(xs) invariant 0 <= i <= len(xs) invariant forall j in 0..i: xs[j] != v decreases len(xs) - i { if xs[i] == v { return i; } i = i + 1; } return -1; }"

[<Fact>]
let ``any matching index: underspecified without loose`` () =
    let w = assertUnderspecified (firstIndex "")
    Assert.True(w.ContainsKey "xs" && w.ContainsKey "v")

[<Fact>]
let ``any matching index: determined once the freedom is declared`` () =
    assertDetermined (firstIndex "  loose (r1, r2) => (r1 == -1) == (r2 == -1)\n")

[<Fact>]
let ``a loose relation that is too narrow is reported`` () =
    match verdict (firstIndex "  loose (r1, r2) => r1 == r2 || r1 == -1\n") with
    | Some d ->
        Assert.Equal("underspecified", d.Status)
        Assert.Contains("'loose' relation does not allow", d.Message)
    | None -> failwith "expected a violated loose relation"

[<Fact>]
let ``functions without ensures are not checked`` () =
    Assert.True((verdict "fn f(x: int) -> int { x }").IsNone)

[<Fact>]
let ``an underspecified contract is an error, an inconclusive one only a warning`` () =
    let ds = verifyAll "fn f(x: int) -> int ensures result > x { x + 1 }"
    Assert.True(ds |> List.exists (fun d -> d.Kind = "completeness" && d.Severity = Error))

[<Fact>]
let ``a sequence built by a loop is determined (extensional equality)`` () =
    assertDetermined
        ("fn rev(xs: seq<int>) -> seq<int> ensures len(result) == len(xs) ensures forall i in 0..len(xs): result[i] == xs[len(xs) - 1 - i] {\n"
         + "  let mut r: seq<int> = []; let mut i = 0;\n"
         + "  while i < len(xs) invariant 0 <= i <= len(xs) invariant len(r) == i invariant forall j in 0..i: r[j] == xs[len(xs) - 1 - j] decreases len(xs) - i\n"
         + "  { r = r + [xs[len(xs) - 1 - i]]; i = i + 1; }\n"
         + "  return r; }")
[<Fact>]
let ``a weak contract of a statement function over tuples is caught (Haiku's merge_intervals)`` () =
    // No expression function, so no concrete sequence for Z3 to build a model from: the witness
    // comes from the concrete search (small inputs and results, checked by the evaluator).
    let w =
        assertUnderspecified
            ("fn merge(iv: seq<(int, int)>) -> seq<(int, int)>\n"
             + "  requires forall j in 0..len(iv): iv[j].0 <= iv[j].1\n"
             + "  ensures forall k in 0..len(result) - 1: result[k].1 < result[k + 1].0\n"
             + "{ let r: seq<(int, int)> = []; return r; }")
    Assert.True(w.ContainsKey "iv")

[<Fact; Trait("Category", "Slow")>]
let ``duplicates without loose: the witness of a statement binary search`` () =
    let w =
        assertUnderspecified
            ("fn find(xs: seq<int>, t: int) -> int\n"
             + "  requires forall i in 0..len(xs) - 1: xs[i] <= xs[i + 1]\n"
             + "  ensures (0 <= result < len(xs) && xs[result] == t) || (result == -1 && forall i in 0..len(xs): xs[i] != t)\n"
             + "{ let mut i = 0; while i < len(xs) invariant 0 <= i <= len(xs) invariant forall j in 0..i: xs[j] != t decreases len(xs) - i\n"
             + "  { if xs[i] == t { return i; } i = i + 1; } return -1; }")
    Assert.True(w.ContainsKey "xs")

[<Fact>]
let ``a loose relation that accepts any two results is reported`` () =
    let ds = verifyAll "fn f(x: int) -> int ensures result > x loose (a, b) => true { x + 1 }"
    Assert.True(ds |> List.exists (fun d -> d.Status = "loose-accepts-all" && d.Severity = Warning))
    let legit = verifyAll (firstIndex "  loose (r1, r2) => (r1 == -1) == (r2 == -1)\n")
    Assert.False(legit |> List.exists (fun d -> d.Status = "loose-accepts-all"))
[<Fact>]
let ``a loose relation whose parts each concern one result relates nothing, and is reported`` () =
    // the first-user test of 0.1.0: some index of a maximum, with a loose as empty as `true`
    let someMax (loose: string) =
        "fn some_max(xs: seq<int>) -> nat requires len(xs) > 0\n"
        + "  ensures result < len(xs) ensures forall i in 0..len(xs): xs[i] <= xs[result]\n" + loose
        + "{ let mut best = 0; let mut k = 1;\n"
        + "  while k < len(xs) invariant 1 <= k <= len(xs) invariant 0 <= best < k invariant forall i in 0..k: xs[i] <= xs[best] decreases len(xs) - k\n"
        + "  { if xs[k] >= xs[best] { best = k; } k = k + 1; }\n"
        + "  return best; }"
    let empty = verifyAll (someMax "  loose (a, b) => a < len(xs) && b < len(xs)\n")
    let d = empty |> List.find (fun d -> d.Status = "loose-accepts-all")
    Assert.Contains("does not relate the two results", d.Message)
    // what two indices of a maximum have in common: a relation, not reported
    let related = verifyAll (someMax "  loose (a, b) => xs[a] == xs[b]\n")
    Assert.False(related |> List.exists (fun d -> d.Status = "loose-accepts-all"))

[<Fact>]
let ``the first index of a maximum is determined, in two clauses or in one`` () =
    // first-user test of 0.1.0: undecided until the quantifiers of the ensures were instantiated
    // at both results in the completeness query
    let argmax (ensures: string) =
        "fn argmax(xs: seq<int>) -> nat requires len(xs) > 0 ensures result < len(xs)\n" + ensures
        + "{ let mut best = 0; let mut k = 1;\n"
        + "  while k < len(xs) invariant 1 <= k <= len(xs) invariant 0 <= best < k invariant forall i in 0..k: xs[i] <= xs[best]\n"
        + "    invariant forall i in 0..best: xs[i] < xs[best] decreases len(xs) - k\n"
        + "  { if xs[k] > xs[best] { best = k; } k = k + 1; }\n"
        + "  return best; }"
    assertDetermined (argmax "  ensures forall i in 0..len(xs): xs[i] <= xs[result]\n  ensures forall i in 0..result: xs[i] < xs[result]\n")
    assertDetermined (argmax "  ensures forall i in 0..len(xs): xs[i] < xs[result] || (xs[i] == xs[result] && result <= i)\n")

[<Fact>]
let ``a weak contract on a map result gets two maps as the witness`` () =
    let src = "fn bump(m: map<int, nat>, k: int) -> map<int, nat> ensures k in result { put(m, k, 1) }"
    let typed, errs = Quod.Typecheck.check "test.quod" (Quod.Parser.parseProgram "test.quod" src)
    Assert.True(errs.IsEmpty)
    use z3 = new Quod.Smt.Session(Quod.Tests.VerifyTests.z3Path, 10000, None)
    let ds = (Quod.Vcgen.verify "test.quod" typed z3 0).Diagnostics
    Assert.True(ds |> List.exists (fun d -> d.Kind = "completeness" && d.Status = "underspecified"), "expected an underspecified contract")

[<Fact>]
let ``a map contract that fixes the result is determined`` () =
    let src =
        "fn bump(m: map<int, nat>, k: int) -> map<int, nat>\n"
        + "  ensures k in result\n"
        + "  ensures result[k] == (if k in m { m[k] + 1 } else { 1 })\n"
        + "  ensures forall j in keys(result): j == k || j in m\n"
        + "  ensures forall j in keys(m): j != k ==> j in result && result[j] == m[j]\n"
        + "{ put(m, k, if k in m { m[k] + 1 } else { 1 }) }\n"
    let typed, errs = Quod.Typecheck.check "test.quod" (Quod.Parser.parseProgram "test.quod" src)
    Assert.True(errs.IsEmpty)
    use z3 = new Quod.Smt.Session(Quod.Tests.VerifyTests.z3Path, 10000, None)
    let ds = (Quod.Vcgen.verify "test.quod" typed z3 0).Diagnostics
    Assert.True(ds |> List.forall (fun d -> d.Severity <> Quod.Diagnostics.Severity.Error), String.concat " | " (ds |> List.map Quod.Diagnostics.toText))
    Assert.True(ds |> List.forall (fun d -> d.Kind <> "completeness"))

// --- property (0.15.1): a fact about the definition of an expression function -------------------

let private skip =
    "fn skip(s: seq<int>, i: nat) -> nat\n  requires i <= len(s)\n  property i <= result && result <= len(s)\n  decreases len(s) - i\n{\n  if i < len(s) && s[i] == 0 { skip(s, i + 1) } else { i }\n}\n\n"

[<Fact>]
let ``a property is proved, callers know it, and the completeness check leaves it alone`` () =
    // `count` terminates only because callers know where `skip` stops: an ensures saying so would be underspecified
    let src =
        skip
        + "fn count(s: seq<int>, i: nat) -> nat\n  requires i <= len(s)\n  decreases len(s) - i\n{\n"
        + "  if i == len(s) { 0 } else if skip(s, i) > i { 1 + count(s, skip(s, i)) } else { count(s, i + 1) }\n}\n"
    assertProved src
    Assert.True(verifyAll src |> List.forall (fun d -> d.Kind <> "completeness"))
    // the same fact as an ensures is a contract, and one that does not determine the result
    assertUnderspecified (skip.Replace("property", "ensures")) |> ignore

[<Fact>]
let ``a false property is refuted, and only an expression function has properties`` () =
    assertRefuted "property #1" "fn f(x: int) -> int\n  property result > x\n{\n  x\n}\n" |> ignore
    let typeErrors (src: string) =
        let _, errs = Quod.Typecheck.check "test.quod" (Quod.Parser.parseProgram "test.quod" src)
        errs |> List.map (fun d -> d.Message) |> String.concat " | "
    Assert.Contains("a function with statements is known by its contract only", typeErrors "fn g(x: int) -> int\n  property result > x\n{\n  return x + 1;\n}\n")
    Assert.Contains("a lemma states what it proves with 'ensures'", typeErrors "lemma l(x: int)\n  property x == x\n{\n}\n")
    // a word, not a keyword: a variable may still be called `property`
    assertProved "fn h(property: int) -> int\n  ensures result == property + 1\n{\n  property + 1\n}\n"
    let printed = Quod.Printer.programText (Quod.Parser.parseProgram "test.quod" skip)
    Assert.Contains("  property i <= result && result <= len(s)\n", printed)
