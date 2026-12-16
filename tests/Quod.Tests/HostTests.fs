/// What the host gives to a program, and what a run says. A group of its own: the groups run at the same time.
module Quod.Tests.HostTests

open System
open System.IO
open Xunit
open Quod.Diagnostics
open Quod.Pipeline
open Quod.Tests.VerifyTests
open Quod.Tests.CapabilityTests
open Quod.Tests.NetTests

[<Fact>]
let ``hash.sha256 is SHA-256 in the generated Python and in quod run, its model the same`` () =
    let program = "import hash\n\nfn key(s: string) -> string {\n  hash.sha256(s)\n}\n"
    let expected (s: string) =
        Convert.ToHexString(Security.Cryptography.SHA256.HashData(Text.UTF8Encoding(false).GetBytes s))
    withMain program (fun dir outcome ->
        match outcome with
        | Checked(typed, r) ->
            match generate (Python false) (Path.Combine(dir, "main.quod")) typed r false with
            | Result.Error why -> failwith why
            | Ok g ->
                File.WriteAllText(Path.Combine(dir, "main.py"), g.Code)
                for m, text in g.Imported do File.WriteAllText(Path.Combine(dir, m + ".py"), text)
                File.WriteAllText(Path.Combine(dir, "driver.py"), "import main\nprint(main.key('abc'), main.key('\\u00e9\\U0001F600'))\n")
                let psi = Diagnostics.ProcessStartInfo("python", "-X utf8 driver.py")
                psi.WorkingDirectory <- dir
                psi.RedirectStandardOutput <- true
                psi.UseShellExecute <- false
                use p = Diagnostics.Process.Start psi
                let out = p.StandardOutput.ReadToEnd().Replace("\r", "")
                p.WaitForExit()
                Assert.Equal(expected "abc" + " " + expected "é😀" + "\n", out)
            let fns = typed.Fns |> List.map (fun f -> f.Name, f) |> Map.ofList
            let chars (s: string) = Quod.Eval.VSeq [ for r in s.EnumerateRunes() -> Quod.Eval.VChar r.Value ]
            Assert.Equal(chars (expected "abc"), Quod.Eval.Evaluator(fns).Run(fns.["key"], [ chars "abc" ]))
            // the model, run bit by bit, says the same
            Assert.Equal(chars (expected ""), Quod.Eval.Evaluator(fns).Run(fns.["hash.hex_words"], [ Quod.Eval.Evaluator(fns).Run(fns.["hash.digest"], [ Quod.Eval.Evaluator(fns).Run(fns.["hash.padded"], [ Quod.Eval.VSeq [] ]) ]); Quod.Eval.VInt 0I ]))
        | other -> failwithf "%A" other)

[<Fact>]
let ``the generated Python sends to the hosts it was given only, and keeps the status the proofs rely on`` () =
    withMain oneGet (fun dir outcome ->
        match outcome with
        | Checked(typed, r) ->
            let file = Path.Combine(dir, "main.quod")
            match generate (Python false) file typed r false with
            | Result.Error why -> failwith why
            | Ok g ->
                File.WriteAllText(Path.Combine(dir, "main.py"), g.Code)
                for m, text in g.Imported do File.WriteAllText(Path.Combine(dir, m + ".py"), text)
                let script =
                    String.concat "\n"
                        [ "import net, main"
                          "seen = []"
                          "ok = net.Net(['a.io'], send=lambda m, u, h, b: (seen.append((m, u, h, b)) or (404, 'nope')))"
                          "main.one(ok)"
                          "print(seen)"
                          "wild = net.Net(['a.io'], send=lambda m, u, h, b: (999, 'x'))"
                          "print(net.get(wild, 'http://a.io/x', [])[1:])"
                          "down = net.Net(['a.io'], send=lambda m, u, h, b: (0, 'no such host'))"
                          "print(net.get(down, 'http://a.io/x', [])[1:])"
                          "try:"
                          "    main.one(net.Net(['b.io']))"
                          "except ValueError:"
                          "    print('refused')"
                          "try:"
                          "    net.get(ok, 'file:///etc/passwd', [])"
                          "except ValueError:"
                          "    print('not http')" ]
                File.WriteAllText(Path.Combine(dir, "check.py"), script)
                let psi = Diagnostics.ProcessStartInfo("python", "check.py")
                psi.WorkingDirectory <- dir
                psi.RedirectStandardOutput <- true
                psi.RedirectStandardError <- true
                psi.UseShellExecute <- false
                use p = Diagnostics.Process.Start psi
                let out = p.StandardOutput.ReadToEnd() + p.StandardError.ReadToEnd()
                p.WaitForExit()
                Assert.Equal("[('GET', 'http://a.io/x', [], None)]\n(0, 'status 999 is not an HTTP status')\n(0, 'no such host')\nrefused\nnot http", out.Trim().Replace("\r\n", "\n"))
            match generate (CSharp Quod.CodegenCSharp.defaultOptions) file typed r false with
            | Result.Error why -> failwith why
            | Ok g ->
                let runtime = g.Imported |> List.find (fun (m, _) -> m = "net") |> snd
                Assert.Contains("public Net(IEnumerable<string> allowedHosts)", runtime)
                Assert.Contains("AllowAutoRedirect = false", runtime)
                Assert.Contains("NetModule._quod_pub_get(", g.Code)
        | other -> failwithf "%A" other)

// --- 0.10.1: what the blind trial of the network found ----------------------------------------------------

[<Fact>]
let ``a run says each line as it is said, so a run that stops has shown what it wrote`` () =
    let src =
        "import console\nimport net\n\nfn main(c: console.Console, n: net.Net) -> (console.Console, net.Net) {\n"
        + "  let a = console.say(c, \"first\");\n  let r = net.get(n, \"http://nowhere.example/\", []);\n  (console.say(a, \"second\"), r.0)\n}\n"
    withMain src (fun _ outcome ->
        match outcome with
        | Checked(typed, _) ->
            let fns = typed.Fns |> List.map (fun f -> f.Name, f) |> Map.ofList
            let said = ResizeArray<string>()
            Quod.Eval.onSay <- said.Add
            Quod.Eval.allowedHosts <- []
            try
                let start = [ Quod.Eval.VData("console.Console", [ Quod.Eval.VSeq []; Quod.Eval.VSeq [] ]); Quod.Eval.VData("net.Net", [ Quod.Eval.VSeq []; Quod.Eval.VSeq [] ]) ]
                // the host is not allowed: the run stops, after the first line
                Assert.Throws<Quod.Eval.CannotEvaluate>(fun () -> Quod.Eval.Evaluator(fns, false, true).Run(fns.["main"], start) |> ignore) |> ignore
                Assert.Equal<string list>([ "first" ], List.ofSeq said)
            finally
                Quod.Eval.onSay <- ignore
        | other -> failwithf "%A" other)

[<Fact>]
let ``a character that is not closed gives one message, not one for every clause after it`` () =
    // the line break inside the character literal is the mistake of the trial: '\n' written as a real new line
    let src = "fn f(x: int) -> int\n  requires x >= 0\n  ensures result == x\n{\n  let c = '\n';\n  x\n}\n\nfn g(x: int) -> int\n  requires x >= 0\n  ensures result == x\n{\n  x\n}\n"
    match check "p.quod" src settings with
    | Rejected ds -> Assert.Equal(1, ds.Length)
    | other -> failwithf "%A" other

[<Fact>]
let ``the generated clients reach localhost by its IPv4 address`` () =
    // a connection refused on ::1 takes about 2 s on Windows, for every request
    Assert.Contains("127.0.0.1", Quod.Capabilities.pythonNetRuntime)
    Assert.Contains("127.0.0.1", Quod.Capabilities.csharpNetRuntime "N")

// --- 0.11: the secrets of the host ----------------------------------------------------------------------------

let private env (pairs: (string * string) list) (name: string) = pairs |> List.tryFind (fun (k, _) -> k = name) |> Option.map snd

[<Fact>]
let ``the host adds its headers to the requests to its host, reads its variables, and sets what the program set`` () =
    let configured = [ ("api.example.com", "Authorization: Bearer ${API_TOKEN}"); ("api.example.com", "X-Team: ${TEAM}-blue") ]
    let lines = Quod.Eval.hostHeaderLines (env [ "API_TOKEN", "s3cret"; "TEAM", "red" ]) "api.example.com" "https" [ "Accept: text/plain"; "authorization: from the program" ] configured
    Assert.Equal<string list>([ "Accept: text/plain"; "Authorization: Bearer s3cret"; "X-Team: red-blue" ], lines)
    // another host gets nothing of it
    Assert.Equal<string list>([ "Accept: text/plain" ], Quod.Eval.hostHeaderLines (env []) "other.example.com" "https" [ "Accept: text/plain" ] configured)

[<Fact>]
let ``a secret goes over https only, or to a server of the machine, and a variable that is missing stops the request`` () =
    let configured = [ ("api.example.com", "Authorization: Bearer ${API_TOKEN}"); ("localhost", "Authorization: Bearer ${API_TOKEN}") ]
    let stops (f: unit -> string list) (expected: string) =
        let e = Assert.Throws<Quod.Eval.CannotEvaluate>(fun () -> f () |> ignore)
        Assert.Contains(expected, e.Data0)
    stops (fun () -> Quod.Eval.hostHeaderLines (env [ "API_TOKEN", "x" ]) "api.example.com" "http" [] configured) "https only"
    stops (fun () -> Quod.Eval.hostHeaderLines (env []) "api.example.com" "https" [] configured) "'API_TOKEN'"
    // a server of this machine may use http
    Assert.Equal<string list>([ "Authorization: Bearer x" ], Quod.Eval.hostHeaderLines (env [ "API_TOKEN", "x" ]) "localhost" "http" [] configured)

let private runPythonCheck (dir: string) (script: string) =
    File.WriteAllText(Path.Combine(dir, "check.py"), script)
    let psi = Diagnostics.ProcessStartInfo("python", "check.py")
    psi.WorkingDirectory <- dir
    psi.RedirectStandardOutput <- true
    psi.RedirectStandardError <- true
    psi.UseShellExecute <- false
    use p = Diagnostics.Process.Start psi
    let out = p.StandardOutput.ReadToEnd() + p.StandardError.ReadToEnd()
    p.WaitForExit()
    out.Trim().Replace("\r\n", "\n")

[<Fact>]
let ``the generated Python adds the headers of the host to its requests, and not over plain http`` () =
    let program =
        "import net\n\nfn one(n: net.Net) -> net.Net\n  ensures net.sent(result) == net.sent(n) + [(\"GET\", \"http://localhost:8765/x\", \"\")]\n  loose (a, b) => true\n"
        + "{\n  let r = net.get(n, \"http://localhost:8765/x\", [\"Accept: text/plain\", \"authorization: from the program\"]);\n  r.0\n}\n\n"
        + "fn far(n: net.Net) -> net.Net\n  ensures net.sent(result) == net.sent(n) + [(\"GET\", \"http://a.io/x\", \"\")]\n  loose (a, b) => true\n"
        + "{\n  let r = net.get(n, \"http://a.io/x\", []);\n  r.0\n}\n"
    withMain program (fun dir outcome ->
        match outcome with
        | Checked(typed, r) ->
            match generate (Python false) (Path.Combine(dir, "main.quod")) typed r false with
            | Result.Error why -> failwith why
            | Ok g ->
                File.WriteAllText(Path.Combine(dir, "main.py"), g.Code)
                for m, text in g.Imported do File.WriteAllText(Path.Combine(dir, m + ".py"), text)
                let script =
                    String.concat "\n"
                        [ "import net, main"
                          "seen = []"
                          "n = net.Net(['localhost', 'a.io'], send=lambda m, u, h, b: (seen.append(h) or (200, 'ok')), headers={'localhost': ['Authorization: Bearer s3cret'], 'a.io': ['Authorization: Bearer s3cret']})"
                          "main.one(n)"
                          "print(seen)"
                          "try:"
                          "    main.far(n)"
                          "except ValueError as e:"
                          "    print('refused:', 'https only' in str(e))"
                          "print(len(seen))" ]
                Assert.Equal("[['Accept: text/plain', 'Authorization: Bearer s3cret']]\nrefused: True\n1", runPythonCheck dir script)
            match generate (CSharp Quod.CodegenCSharp.defaultOptions) (Path.Combine(dir, "main.quod")) typed r false with
            | Result.Error why -> failwith why
            | Ok g ->
                let runtime = g.Imported |> List.find (fun (m, _) -> m = "net") |> snd
                Assert.Contains("IReadOnlyDictionary<string, IReadOnlyList<string>> headers", runtime)
        | other -> failwithf "%A" other)

// --- 0.11.1: what the blind trial of the secrets found ---------------------------------------------------------

[<Fact>]
let ``a capability in a witness shows its fields by name`` () =
    let none = Quod.Eval.VSeq []
    Assert.Equal("console.Console(written=[], pending=[])", Quod.Eval.valueText (Quod.Eval.VData("console.Console", [ none; none ])))
    Assert.Equal("net.Net(sent=[], replies=[])", Quod.Eval.valueText (Quod.Eval.VData("net.Net", [ none; none ])))
    Assert.Equal("clock.Clock(last=3)", Quod.Eval.valueText (Quod.Eval.VData("clock.Clock", [ Quod.Eval.VInt(System.Numerics.BigInteger 3) ])))
    // another type of the program is shown as it was
    Assert.Equal("p.Box(3)", Quod.Eval.valueText (Quod.Eval.VData("p.Box", [ Quod.Eval.VInt(System.Numerics.BigInteger 3) ])))

[<Fact>]
let ``an internal limit of the solver is told as a limit, not as a crash`` () =
    let text = Quod.Vcgen.reasonText "(:reason-unknown \"Overflow encountered when expanding vector\")"
    Assert.Contains("internal limit", text)
    Assert.Contains("not a verdict about the program", text)
    Assert.Equal("incomplete", Quod.Vcgen.reasonText "(:reason-unknown \"incomplete\")")

// --- quod run (0.13.1): a run_by loop is what runs, and a recursion too deep names its function ------

[<Fact>]
let ``a run uses the run_by loop of a function, and a recursion too deep says which function`` () =
    let src =
        "fn count(n: nat) -> nat\n  decreases n\n  run_by count_loop\n{\n  if n == 0 { 0 } else { 1 + count(n - 1) }\n}\n\n"
        + "fn count_loop(n: nat) -> nat\n  ensures result == count(n)\n{\n  n\n}\n\n"
        + "fn deep(n: nat) -> nat\n  decreases n\n{\n  if n == 0 { 0 } else { 1 + deep(n - 1) }\n}\n"
    withMain src (fun _ outcome ->
        match outcome with
        | Checked(typed, _) ->
            let fns = typed.Fns |> List.map (fun f -> f.Name, f) |> Map.ofList
            let run name (n: int) = Quod.Eval.withBigStack (fun () -> Quod.Eval.Evaluator(fns, false, true).Run(fns.[name], [ Quod.Eval.VInt(System.Numerics.BigInteger n) ]))
            Assert.Equal(Quod.Eval.VInt(System.Numerics.BigInteger 50000), run "count" 50000)
            Assert.Equal(Quod.Eval.VInt(System.Numerics.BigInteger 5000), run "deep" 5000)
            let message = try run "deep" 20000 |> ignore; "" with Quod.Eval.CannotEvaluate m -> m
            Assert.Contains("more than 10000 nested calls, in 'deep'", message)
        | other -> failwithf "%A" other)
