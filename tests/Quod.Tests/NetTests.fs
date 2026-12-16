/// The network and the processes.
module Quod.Tests.NetTests

open System
open System.IO
open Xunit
open Quod.Diagnostics
open Quod.Pipeline
open Quod.Tests.VerifyTests
open Quod.Tests.CapabilityTests

let oneGet =
    "import net\n\nfn one(n: net.Net) -> net.Net\n  ensures net.sent(result) == net.sent(n) + [(\"GET\", \"http://a.io/x\", \"\")]\n  loose (a, b) => true\n"
    + "{\n  let r = net.get(n, \"http://a.io/x\", []);\n  r.0\n}\n"

let private statusOf =
    "import net\n\nfn status(n: net.Net) -> (net.Net, int)\n  ensures result.1 == 0 || (result.1 >= 100 && result.1 <= 599)\n  loose (a, b) => true\n"
    + "{\n  let r = net.get(n, \"http://a.io/x\", []);\n  (r.0, r.1)\n}\n"

[<Fact>]
let ``what a program sends is proved, and nothing is known of the answer but its status`` () =
    verified oneGet
    verified statusOf
    verified "import net\n\nfn two(n: net.Net) -> net.Net\n  ensures net.sent(result) == net.sent(n) + [(\"GET\", \"http://a.io/x\", \"\"), (\"POST\", \"http://a.io/y\", \"hello\")]\n  loose (a, b) => true\n{\n  let a = net.get(n, \"http://a.io/x\", []);\n  let b = net.post(a.0, \"http://a.io/y\", [], \"hello\");\n  b.0\n}\n"
    proofFails (statusOf.Replace("result.1 == 0 || (result.1 >= 100 && result.1 <= 599)", "result.1 == 200"))

[<Fact>]
let ``a program that sends elsewhere than its contract says is refused`` () =
    proofFails (oneGet.Replace("\"http://a.io/x\", \"\")]", "\"http://a.io/z\", \"\")]"))

[<Fact>]
let ``a literal written in two pieces is the literal written in one`` () =
    verified "fn same() -> bool\n  ensures result == true\n{\n  \"GET \" + \"http://localhost:8765/hello\" == \"GET http://localhost:8765/hello\"\n}\n"

[<Fact>]
let ``a net is used once, cannot be built, and cannot be read in code`` () =
    rejected "has already been used" "import net\n\nfn bad(n: net.Net) -> (net.Net, int, string) {\n  let a = net.get(n, \"http://a.io/\", []);\n  net.get(n, \"http://a.io/\", [])\n}\n"
    rejected "cannot be built" "import net\n\nfn bad(n: net.Net) -> net.Net {\n  net.Net([], [])\n}\n"
    rejected "reads the model" "import net\n\nfn bad(n: net.Net) -> int {\n  len(net.sent(n))\n}\n"
    rejected "cannot be put in a sequence" "import net\n\nfn bad(n: net.Net) -> seq<net.Net> {\n  [n]\n}\n"

// --- other programs ------------------------------------------------------------------------------

let private oneRun =
    "import process\n\nfn ask(p: process.Process, text: string) -> (process.Process, int, string, string)\n"
    + "  ensures process.ran(result.0) == process.ran(p) + [(\"tool\", [\"-a\", \"b c\"], text)]\n  loose (a, b) => true\n"
    + "{\n  process.run(p, \"tool\", [\"-a\", \"b c\"], text)\n}\n"

[<Fact>]
let ``a process is used once, cannot be built, and cannot be read in code`` () =
    verified oneRun
    rejected "has already been used" "import process\n\nfn bad(p: process.Process) -> (process.Process, int, string, string) {\n  let a = process.run(p, \"x\", [], \"\");\n  process.run(p, \"x\", [], \"\")\n}\n"
    rejected "cannot be built" "import process\n\nfn bad(p: process.Process) -> process.Process {\n  process.Process([], [], [], [], [])\n}\n"
    rejected "reads the model" "import process\n\nfn bad(p: process.Process) -> int {\n  len(process.ran(p))\n}\n"

[<Fact>]
let ``the generated Python runs the programs it was given only, by name`` () =
    withMain oneRun (fun dir outcome ->
        match outcome with
        | Checked(typed, r) ->
            match generate (Python false) (Path.Combine(dir, "main.quod")) typed r false with
            | Result.Error why -> failwith why
            | Ok g ->
                File.WriteAllText(Path.Combine(dir, "main.py"), g.Code)
                for m, text in g.Imported do File.WriteAllText(Path.Combine(dir, m + ".py"), text)
                // python itself, under the name "tool": it prints its arguments and what it read
                let driver =
                    [ "import sys, main, process"
                      "p = process.Process({'tool': sys.executable}, run=lambda path, args, text: process._quod_start(path, ['-c', 'import sys; print(sys.argv[1:], sys.stdin.read())'] + args, text))"
                      "r = main.ask(p, 'in')"
                      "print(r[1], r[2].strip(), r[3] == '')"
                      "r = main.ask(process.Process({}), 'in')"
                      "print(r[1], r[3])" ]
                File.WriteAllText(Path.Combine(dir, "driver.py"), String.Join("\n", driver))
                let psi = Diagnostics.ProcessStartInfo("python", "driver.py")
                psi.WorkingDirectory <- dir
                psi.RedirectStandardOutput <- true
                psi.UseShellExecute <- false
                use p = Diagnostics.Process.Start psi
                let out = p.StandardOutput.ReadToEnd().Replace("\r", "")
                p.WaitForExit()
                Assert.Equal("0 ['-a', 'b c'] in True\n-1 the program 'tool' is not one that this Process may run\n", out)
        | other -> failwithf "%A" other)

/// A dialogue with python itself, under the name "py": an upper-casing echo, two lines said and read back, a third read
/// that waits 200 ms for nothing, then the end. (In one function, the seven calls take z3 about 40 s.)
let private talk =
    "import process\nimport option\n\n"
    + "fn say(p: process.Process, id: int, line: string) -> (process.Process, string)\n"
    + "  ensures process.started(result.0) == process.started(p)\n  loose (a, b) => true\n{\n"
    + "  let w = process.write(p, id, line + \"\\n\");\n  let r = process.read_line(w, id, 5000);\n  (r.0, option.value_or(r.1, \"<none>\"))\n}\n\n"
    + "fn talk(p: process.Process, word: string) -> (process.Process, string, string, string, int)\n"
    + "  ensures len(process.started(result.0)) == len(process.started(p)) + 1\n  loose (a, b) => true\n{\n"
    + "  let s = process.start(p, \"py\", [\"-X\", \"utf8\", \"-u\", \"-c\", \"import sys\\nfor l in sys.stdin: print(l.strip().upper(), flush=True)\"]);\n"
    + "  let a = say(s.0, s.1, \"abc\");\n  let b = say(a.0, s.1, word);\n"
    + "  let r = process.read_line(b.0, s.1, 200);\n  let e = process.stop(r.0, s.1);\n"
    + "  (e.0, a.1, b.1, option.value_or(r.1, \"<none>\"), e.1)\n}\n"

/// After 1.2.0 (step 3): a session keeps the program between the lines, in the generated Python and in `quod run`.
[<Fact>]
let ``a session talks to a program line by line, in the generated Python and in quod run`` () =
    withMain talk (fun dir outcome ->
        match outcome with
        | Checked(typed, r) ->
            match generate (Python false) (Path.Combine(dir, "main.quod")) typed r false with
            | Result.Error why -> failwith why
            | Ok g ->
                File.WriteAllText(Path.Combine(dir, "main.py"), g.Code)
                for m, text in g.Imported do File.WriteAllText(Path.Combine(dir, m + ".py"), text)
                let driver =
                    [ "import sys, main, process"
                      "print(main.talk(process.Process({'py': sys.executable}), 'déf')[1:])"
                      "print(main.talk(process.Process({}), 'déf')[1:])" ]
                File.WriteAllText(Path.Combine(dir, "driver.py"), "# -*- coding: utf-8 -*-\n" + String.Join("\n", driver), Text.UTF8Encoding(false))
                let psi = Diagnostics.ProcessStartInfo("python", "-X utf8 driver.py")
                psi.WorkingDirectory <- dir
                psi.RedirectStandardOutput <- true
                psi.StandardOutputEncoding <- Text.UTF8Encoding(false)
                psi.UseShellExecute <- false
                use p = Diagnostics.Process.Start psi
                let out = p.StandardOutput.ReadToEnd().Replace("\r", "")
                p.WaitForExit()
                Assert.Equal("('ABC', 'DÉF', '<none>', 0)\n('<none>', '<none>', '<none>', -1)\n", out)
            let fns = typed.Fns |> List.map (fun f -> f.Name, f) |> Map.ofList
            let empty = Quod.Eval.VData("process.Process", List.replicate 5 (Quod.Eval.VSeq []))
            let word = Quod.Eval.VSeq [ for r in "déf".EnumerateRunes() -> Quod.Eval.VChar r.Value ]
            let text v = match v with Quod.Eval.VSeq cs -> String.Join("", cs |> List.map (function Quod.Eval.VChar c -> Char.ConvertFromUtf32 c | _ -> "")) | _ -> "?"
            let shown v = match v with Quod.Eval.VTuple [ _; a; b; c; Quod.Eval.VInt code ] -> sprintf "%s %s %s %O" (text a) (text b) (text c) code | other -> sprintf "%A" other
            Quod.Eval.allowedPrograms <- [ ("py", "python") ]
            try
                Assert.Equal("ABC DÉF <none> 0", shown (Quod.Eval.Evaluator(fns, false, true).Run(fns.["talk"], [ empty; word ])))
                Quod.Eval.allowedPrograms <- []
                Assert.Equal("<none> <none> <none> -1", shown (Quod.Eval.Evaluator(fns, false, true).Run(fns.["talk"], [ empty; word ])))
            finally
                Quod.Eval.allowedPrograms <- []
        | other -> failwithf "%A" other)
