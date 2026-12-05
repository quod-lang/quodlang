module Quod.Tests.StructUpdateTests

open System
open System.IO
open Xunit
open Quod.Tests.VerifyTests

// --- struct update (1.0): `p with { x: 1 }` --------------------------------------------------------

let private point = "struct P {\n  x: int,\n  y: nat,\n  name: string,\n}\n\n"

let private shifts =
    "fn shift(p: P, d: int) -> P\n  ensures result.x == p.x + d && result.y == p.y && result.name == p.name\n{\n  p with { x: p.x + d }\n}\n\n"
    + "fn origin() -> P\n  ensures result == P(0, 0, \"o\")\n{\n  P(0, 0, \"o\")\n}\n\n"
    + "fn renamed(n: string) -> P\n  ensures result.name == n && result.x == 0 && result.y == 2\n{\n  origin() with { name: n, y: 2, }\n}\n\n"

let private typeErrors (src: string) =
    let _, errs = Quod.Typecheck.check "test.quod" (Quod.Parser.parseProgram "test.quod" src)
    errs |> List.map (fun d -> d.Message)

[<Fact>]
let ``a struct update keeps the other fields, and is proved like the constructor`` () =
    assertProved (point + shifts)
    // in a contract too, and a variable or function may still be named `with`
    assertProved (point + "fn both(p: P) -> P\n  ensures result == p with { y: 3, x: 1 }\n{\n  P(1, 3, p.name)\n}\n\n"
                  + "fn with(p: P) -> int\n  ensures result == p.x\n{\n  p.x\n}\n\nfn g(with: P) -> int\n  ensures result == with.x\n{\n  with(with)\n}\n")

[<Fact>]
let ``a struct update checks its fields, and a nat field still needs a proof`` () =
    let fnOf (body: string) = point + "fn f(p: P) -> P\n  ensures result.x == p.x\n{\n  " + body + "\n}\n"
    Assert.Contains("'P' has no field 'z'", typeErrors (fnOf "p with { z: 1 }"))
    Assert.Contains("the field 'x' appears twice in this 'with'", typeErrors (fnOf "p with { x: 1, x: 2 }"))
    Assert.Contains("the field 'x' of 'P' has type bool, but int is expected", typeErrors (fnOf "p with { x: true }"))
    Assert.Contains("'with' needs a struct, this is E", typeErrors ("enum E { A, B(int) }\nfn f(e: E) -> E {\n  e with { x: 1 }\n}\n"))
    match (try typeErrors (fnOf "p with { }") |> ignore; None with Quod.Diagnostics.QuodError d -> Some d.Message) with
    | Some m -> Assert.Contains("a field name in 'with { ... }'", m)
    | None -> failwith "an empty 'with' was accepted"
    assertRefuted "value is a nat" (fnOf "p with { y: p.x }") |> ignore

[<Fact>]
let ``a struct update prints back as written, and runs in Python with a computed value read once`` () =
    let src = point + shifts
    let printed = Quod.Printer.programText (Quod.Parser.parseProgram "test.quod" src)
    Assert.Contains("origin() with { name: n, y: 2 }", printed)
    Assert.Equal(printed, Quod.Printer.programText (Quod.Parser.parseProgram "test.quod" printed))
    let dir = Path.Combine(Path.GetTempPath(), "quod-su-" + Guid.NewGuid().ToString "N")
    Directory.CreateDirectory dir |> ignore
    try
        let path = Path.Combine(dir, "main.quod")
        File.WriteAllText(path, src)
        match Quod.Pipeline.check path src { Quod.Pipeline.defaultSettings with Z3 = Some z3Path } with
        | Quod.Pipeline.Checked(typed, r) ->
            match Quod.Pipeline.generate (Quod.Pipeline.Python false) path typed r false with
            | Ok g ->
                Assert.Contains("_quod_c_P((p.x + d), p.y, p.name)", g.Code)
                File.WriteAllText(Path.Combine(dir, "main.py"), g.Code)
                let run = "import main as m; a = m.renamed('a'); b = m.shift(m.origin(), 5); print(a.x, a.y, a.name, b.x, b.y, b.name)"
                let psi = Diagnostics.ProcessStartInfo("python", "-c \"" + run + "\"")
                psi.WorkingDirectory <- dir
                psi.RedirectStandardOutput <- true
                psi.RedirectStandardError <- true
                psi.UseShellExecute <- false
                use p = Diagnostics.Process.Start psi
                let out = p.StandardOutput.ReadToEnd() + p.StandardError.ReadToEnd()
                p.WaitForExit()
                Assert.Equal("0 2 a 5 0 o", out.Trim())
            | Result.Error why -> failwith why
        | other -> failwithf "not checked: %s" (other.GetType().Name)
    finally
        Directory.Delete(dir, true)
