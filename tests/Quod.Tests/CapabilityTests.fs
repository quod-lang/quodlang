module Quod.Tests.CapabilityTests

open System
open System.IO
open Xunit
open Quod.Diagnostics
open Quod.Pipeline
open Quod.Tests.VerifyTests

let private settings = { defaultSettings with Z3 = Some z3Path }

/// Check `main.quod`, written to a directory of its own (the standard library is embedded).
let private withMain (src: string) (use': string -> Outcome -> unit) =
    let dir = Path.Combine(Path.GetTempPath(), "quod-cap-" + Guid.NewGuid().ToString "N")
    Directory.CreateDirectory dir |> ignore
    try
        let main = Path.Combine(dir, "main.quod")
        File.WriteAllText(main, src)
        use' dir (check main src settings)
    finally
        Directory.Delete(dir, true)

let private rejected (expected: string) (src: string) =
    withMain src (fun _ outcome ->
        match outcome with
        | Rejected ds -> Assert.True(ds |> List.exists (fun d -> d.Message.Contains expected), "no error with '" + expected + "' in: " + String.Join(" | ", ds |> List.map (fun d -> d.Message)))
        | Checked(_, r) -> failwithf "expected a rejection with '%s', got: %s" expected (String.Join(" | ", errorsOf r |> List.map (fun d -> d.Message)))
        | other -> failwithf "%A" other)

let private verified (src: string) =
    withMain src (fun _ outcome ->
        match outcome with
        | Checked(_, r) -> Assert.Empty(errorsOf r)
        | Rejected ds -> failwithf "%s" (String.Join(" | ", ds |> List.map (fun d -> d.Message)))
        | other -> failwithf "%A" other)

let private hello =
    "import console\n\nfn greet(c: console.Console, name: string) -> console.Console\n"
    + "  ensures console.written(result) == console.written(c) + [\"hello, \" + name]\n{\n  console.say(c, \"hello, \" + name)\n}\n"

[<Fact>]
let ``a function that writes through a console is proved from the model`` () =
    verified hello

[<Fact>]
let ``a contract that says only how many lines are written is refused as incomplete`` () =
    withMain "import console\n\nfn one(c: console.Console) -> console.Console\n  ensures len(console.written(result)) == len(console.written(c)) + 1\n{\n  console.say(c, \"a\")\n}\n" (fun _ outcome ->
        match outcome with
        | Checked(_, r) -> Assert.True(errorsOf r |> List.exists (fun d -> d.Message.Contains "two different results"))
        | other -> failwithf "%A" other)

[<Fact>]
let ``a console is used once`` () =
    rejected "has already been used" "import console\n\nfn bad(c: console.Console) -> console.Console {\n  let a = console.say(c, \"x\");\n  console.say(c, \"y\")\n}\n"
    rejected "has already been used" "import console\n\nfn bad(c: console.Console) -> (console.Console, console.Console) {\n  (c, c)\n}\n"

[<Fact>]
let ``the console that a call returns can be used, once more`` () =
    verified "import console\n\nfn ok(c: console.Console) -> console.Console\n  ensures console.written(result) == console.written(c) + [\"a\", \"b\"]\n{\n  let d = console.say(c, \"a\");\n  console.say(d, \"b\")\n}\n"

[<Fact>]
let ``both branches of an if may use the console`` () =
    verified "import console\n\nfn pick(c: console.Console, b: bool) -> console.Console\n  ensures console.written(result) == console.written(c) + [if b { \"yes\" } else { \"no\" }]\n{\n  if b { console.say(c, \"yes\") } else { console.say(c, \"no\") }\n}\n"
    rejected "has already been used" "import console\n\nfn bad(c: console.Console, b: bool) -> console.Console {\n  let d = if b { console.say(c, \"yes\") } else { c };\n  console.say(c, \"again\")\n}\n"

[<Fact; Trait("Category", "Slow")>]
let ``a loop that writes hands the console back at the end of each turn`` () =
    let loop (invariants: string) (step: string) =
        "import console\n\nfn lines(c: console.Console, n: nat) -> console.Console\n"
        + "  ensures len(console.written(result)) == len(console.written(c)) + n\n"
        + "  ensures forall i in 0..len(console.written(c)): console.written(result)[i] == console.written(c)[i]\n"
        + "  ensures forall i in 0..n: console.written(result)[len(console.written(c)) + i] == \"line\"\n"
        + "  ensures console.pending(result) == console.pending(c)\n{\n"
        + "  let mut d = c;\n  let mut i: nat = 0;\n  while i < n\n    invariant 0 <= i && i <= n\n" + invariants + "    decreases n - i\n  {\n"
        + step + "    i = i + 1;\n  }\n  return d;\n}\n"
    let invariants =
        "    invariant len(console.written(d)) == len(console.written(c)) + i\n"
        + "    invariant forall j in 0..len(console.written(c)): console.written(d)[j] == console.written(c)[j]\n"
        + "    invariant forall j in 0..i: console.written(d)[len(console.written(c)) + j] == \"line\"\n"
        + "    invariant console.pending(d) == console.pending(c)\n"
    verified (loop invariants "    d = console.say(d, \"line\");\n")
    rejected "does not hand it back" (loop "" "    let e = console.say(d, \"line\");\n")

[<Fact>]
let ``a program cannot build a console, nor read it in code, nor keep it in a collection`` () =
    rejected "cannot be built" "import console\n\nfn bad(c: console.Console) -> console.Console {\n  console.Console([], [])\n}\n"
    rejected "code cannot read" "import console\n\nfn peek(c: console.Console) -> seq<string> {\n  console.written(c)\n}\n"
    rejected "cannot be put in a sequence" "import console\n\nfn keep(c: console.Console) -> seq<console.Console> {\n  [c]\n}\n"

[<Fact>]
let ``a function without a console cannot reach one`` () =
    // no ambient authority: `say` needs a Console, and there is no way to get one but to receive it
    rejected "" "import console\n\nfn bad() -> int {\n  console.say(console.Console([]), \"x\");\n  1\n}\n"

[<Fact>]
let ``the generated Python writes the lines, and the generated C# carries the console`` () =
    withMain hello (fun dir outcome ->
        match outcome with
        | Checked(typed, r) ->
            let file = Path.Combine(dir, "main.quod")
            match generate (Python false) file typed r false with
            | Result.Error why -> failwith why
            | Ok g ->
                File.WriteAllText(Path.Combine(dir, "main.py"), g.Code)
                for m, text in g.Imported do File.WriteAllText(Path.Combine(dir, m + ".py"), text)
                let psi = Diagnostics.ProcessStartInfo("python", "-c \"import io, main, console; s = io.StringIO(); c = console.Console(s); r = main.greet(c, 'Ada'); print(repr(s.getvalue()), r is c)\"")
                psi.WorkingDirectory <- dir
                psi.RedirectStandardOutput <- true
                psi.RedirectStandardError <- true
                psi.UseShellExecute <- false
                use p = Diagnostics.Process.Start psi
                let out = p.StandardOutput.ReadToEnd() + p.StandardError.ReadToEnd()
                p.WaitForExit()
                Assert.Equal("'hello, Ada\\n' True", out.Trim())
            match generate (CSharp Quod.CodegenCSharp.defaultOptions) file typed r false with
            | Result.Error why -> failwith why
            | Ok g ->
                Assert.Contains("ConsoleModule.Console Greet(ConsoleModule.Console c, string name)", g.Code)
                let runtime = g.Imported |> List.find (fun (m, _) -> m = "console") |> snd
                Assert.Contains("public Console(TextWriter output)", runtime)
        | other -> failwithf "%A" other)

[<Fact>]
let ``lines of a real length are proved as fast as short ones`` () =
    // a literal was a chain of concatenations: from 17 characters on, this took 25 s or timed out
    let clock = Diagnostics.Stopwatch.StartNew()
    verified "import console\n\nfn main(c: console.Console) -> console.Console\n  ensures console.written(result) == console.written(c) + [\"Hello from Quod, a first line\", \"and a second line of a fair length\"]\n  ensures console.pending(result) == console.pending(c)\n{\n  let a = console.say(c, \"Hello from Quod, a first line\");\n  console.say(a, \"and a second line of a fair length\")\n}\n"
    Assert.True(clock.Elapsed.TotalSeconds < 15.0, "took " + string clock.Elapsed.TotalSeconds + " s")

[<Fact>]
let ``a long string literal means what it says`` () =
    verified "fn ne() -> bool\n  ensures result == false\n{\n  \"abcdefghijklmnop\" == \"abcdefghijklmnoq\"\n}\n\nfn size() -> nat\n  ensures result == 16\n{\n  len(\"abcdefghijklmnop\")\n}\n\nfn at() -> char\n  ensures result == 'd'\n{\n  \"abcdefghijklmnop\"[3]\n}\n"
    withMain "fn bad() -> bool\n  ensures result == true\n{\n  \"abcdefghijklmnop\" == \"abcdefghijklmnoq\"\n}\n" (fun _ outcome ->
        match outcome with
        | Checked(_, r) -> Assert.True(errorsOf r |> List.exists (fun d -> d.Kind = "proof"))
        | other -> failwithf "%A" other)

// --- reading ---------------------------------------------------------------------------------------

let private echo =
    "import console\nimport option\n\nfn main(c: console.Console) -> console.Console\n"
    + "  ensures len(console.pending(c)) == 0 ==> console.written(result) == console.written(c) + [\"nothing to read\"] && console.pending(result) == console.pending(c)\n"
    + "  ensures len(console.pending(c)) > 0 ==> console.written(result) == console.written(c) + [\"you said: \" + console.pending(c)[0]] && console.pending(result) == console.pending(c)[1..]\n"
    + "{\n  let r = console.read_line(c);\n  let d = r.0;\n  match r.1 {\n    None => console.say(d, \"nothing to read\"),\n    Some(line) => console.say(d, \"you said: \" + line),\n  }\n}\n"

[<Fact>]
let ``a program that reads is proved from the model of what is left to read`` () =
    verified echo

[<Fact>]
let ``what read_line returns is read once, and the console it returns is used once`` () =
    // both parts of the pair are used, each once
    verified ("import console\nimport option\n\nfn f(c: console.Console) -> (console.Console, option.Option<string>)\n  ensures result.0 == result.0\n{\n  let r = console.read_line(c);\n  (r.0, r.1)\n}\n" |> fun s -> s.Replace("  ensures result.0 == result.0\n", ""))
    rejected "has already been used" "import console\nimport option\n\nfn f(c: console.Console) -> console.Console {\n  let r = console.read_line(c);\n  let a = console.say(r.0, \"x\");\n  console.say(r.0, \"y\")\n}\n"
    rejected "has already been used" "import console\nimport option\n\nfn f(c: console.Console) -> console.Console {\n  let r = console.read_line(c);\n  console.say(c, \"x\")\n}\n"

// --- the error output ------------------------------------------------------------------------------

let private usage =
    "import console\n\nfn main(c: console.Console) -> console.Console\n"
    + "  ensures console.written(result) == console.written(c) + [\"done\"]\n"
    + "  ensures console.pending(result) == console.pending(c)\n"
    + "{\n  let d = console.say_error(c, \"usage: main\");\n  console.say(d, \"done\")\n}\n"

[<Fact>]
let ``what goes to the error output is not in the model, and the generated Python writes it there`` () =
    verified usage
    // the model holds the lines written: one that would see the error line is refused
    withMain (usage.Replace("[\"done\"]", "[\"usage: main\", \"done\"]")) (fun _ outcome ->
        match outcome with
        | Checked(_, r) -> Assert.True(errorsOf r |> List.exists (fun d -> d.Kind = "proof"))
        | other -> failwithf "%A" other)
    withMain usage (fun dir outcome ->
        match outcome with
        | Checked(typed, r) ->
            match generate (Python false) (Path.Combine(dir, "main.quod")) typed r false with
            | Result.Error why -> failwith why
            | Ok g ->
                File.WriteAllText(Path.Combine(dir, "main.py"), g.Code)
                for m, text in g.Imported do File.WriteAllText(Path.Combine(dir, m + ".py"), text)
                let psi = Diagnostics.ProcessStartInfo("python", "-c \"import io, main, console; o = io.StringIO(); e = io.StringIO(); main.main(console.Console(o, io.StringIO(), e)); print(repr(o.getvalue()), repr(e.getvalue()))\"")
                psi.WorkingDirectory <- dir
                psi.RedirectStandardOutput <- true
                psi.UseShellExecute <- false
                use p = Diagnostics.Process.Start psi
                let out = p.StandardOutput.ReadToEnd()
                p.WaitForExit()
                Assert.Equal("'done\\n' 'usage: main\\n'", out.Trim())
        | other -> failwithf "%A" other)

[<Fact>]
let ``code cannot read what is left to read`` () =
    rejected "code cannot read" "import console\n\nfn f(c: console.Console) -> seq<string> {\n  console.pending(c)\n}\n"

[<Fact>]
let ``the generated Python reads the lines it is given`` () =
    withMain echo (fun dir outcome ->
        match outcome with
        | Checked(typed, r) ->
            match generate (Python false) (Path.Combine(dir, "main.quod")) typed r false with
            | Result.Error why -> failwith why
            | Ok g ->
                File.WriteAllText(Path.Combine(dir, "main.py"), g.Code)
                for m, text in g.Imported do File.WriteAllText(Path.Combine(dir, m + ".py"), text)
                let driver =
                    [ "import io, main, console"
                      "a = console.Console(io.StringIO(), io.StringIO('one\\ntwo\\n'))"
                      "main.main(a)"
                      "b = console.Console(io.StringIO(), io.StringIO(''))"
                      "main.main(b)"
                      "print(repr(a._stream.getvalue()), repr(b._stream.getvalue()))" ]
                File.WriteAllText(Path.Combine(dir, "driver.py"), String.Join("\n", driver))
                let psi = Diagnostics.ProcessStartInfo("python", "driver.py")
                psi.WorkingDirectory <- dir
                psi.RedirectStandardOutput <- true
                psi.RedirectStandardError <- true
                psi.UseShellExecute <- false
                use p = Diagnostics.Process.Start psi
                let out = p.StandardOutput.ReadToEnd() + p.StandardError.ReadToEnd()
                p.WaitForExit()
                Assert.Equal("'you said: one\\n' 'nothing to read\\n'", out.Trim())
            match generate (CSharp Quod.CodegenCSharp.defaultOptions) (Path.Combine(dir, "main.quod")) typed r false with
            | Result.Error why -> failwith why
            | Ok g ->
                let runtime = g.Imported |> List.find (fun (m, _) -> m = "console") |> snd
                Assert.Contains("ReadLine(Console c)", runtime)
                Assert.True(g.Imported |> List.exists (fun (m, _) -> m = "option"))
        | other -> failwithf "%A" other)

// --- files -------------------------------------------------------------------------------------------

let private copy =
    "import files\nimport option\n\nfn copy(f: files.Files, from: string, to: string) -> files.Files\n"
    + "  requires from != to\n"
    + "  ensures from in files.contents(f) ==> files.contents(result) == put(files.contents(f), to, files.contents(f)[from])\n"
    + "  ensures !(from in files.contents(f)) ==> files.contents(result) == files.contents(f)\n"
    + "{\n  let r = files.read_file(f, from);\n  let g = r.0;\n  match r.1 {\n    None => g,\n    Some(text) => files.write_file(g, to, text),\n  }\n}\n"

[<Fact>]
let ``a program that copies a file is proved from the model of the files`` () =
    verified copy

[<Fact>]
let ``a contract that forgets what happens to the files is refused`` () =
    // the files that result are not said: two results are possible
    withMain "import files\n\nfn put_it(f: files.Files, text: string) -> files.Files\n  ensures \"a.txt\" in files.contents(result)\n{\n  files.write_file(f, \"a.txt\", text)\n}\n" (fun _ outcome ->
        match outcome with
        | Checked(_, r) -> Assert.True(r.Diagnostics |> List.exists (fun d -> d.Kind = "completeness"), "no completeness diagnostic")
        | other -> failwithf "%A" other)

[<Fact>]
let ``files are used once, cannot be built, and cannot be read in code`` () =
    rejected "has already been used" "import files\n\nfn bad(f: files.Files) -> files.Files {\n  let g = files.write_file(f, \"a\", \"x\");\n  files.write_file(f, \"b\", \"y\")\n}\n"
    rejected "cannot be built" "import files\n\nfn bad(f: files.Files) -> files.Files {\n  files.Files(map_of([]))\n}\n"
    rejected "code cannot read" "import files\n\nfn peek(f: files.Files) -> map<string, string> {\n  files.contents(f)\n}\n"
    rejected "cannot be put in a sequence" "import files\n\nfn keep(f: files.Files) -> seq<files.Files> {\n  [f]\n}\n"

[<Fact>]
let ``a console and files can be passed together, each used once`` () =
    verified "import console\nimport files\n\nfn both(c: console.Console, f: files.Files) -> (console.Console, files.Files)\n  ensures result.0 == console.say(c, \"x\")\n  ensures result.1 == files.write_file(f, \"a\", \"b\")\n{\n  (console.say(c, \"x\"), files.write_file(f, \"a\", \"b\"))\n}\n"
    rejected "has already been used" "import console\nimport files\n\nfn bad(c: console.Console, f: files.Files) -> (console.Console, files.Files) {\n  let r = (console.say(c, \"x\"), files.write_file(f, \"a\", \"b\"));\n  (console.say(c, \"y\"), r.1)\n}\n"

[<Fact>]
let ``the generated Python copies a file, and refuses a path that leaves the root`` () =
    withMain copy (fun dir outcome ->
        match outcome with
        | Checked(typed, r) ->
            match generate (Python false) (Path.Combine(dir, "main.quod")) typed r false with
            | Result.Error why -> failwith why
            | Ok g ->
                File.WriteAllText(Path.Combine(dir, "main.py"), g.Code)
                for m, text in g.Imported do File.WriteAllText(Path.Combine(dir, m + ".py"), text)
                let data = Path.Combine(dir, "data")
                Directory.CreateDirectory data |> ignore
                File.WriteAllText(Path.Combine(data, "a.txt"), "héllo\r\nworld", Text.UTF8Encoding(false))
                let driver =
                    [ "import os, main, files"
                      "f = files.Files('data')"
                      "main.copy(f, 'a.txt', 'sub/b.txt')"
                      "print(ascii(open('data/sub/b.txt', encoding='utf-8', newline='').read()))"
                      "main.copy(f, 'missing.txt', 'c.txt')"
                      "print(os.path.exists('data/c.txt'))"
                      "try:"
                      "    main.copy(f, '../x', 'y')"
                      "except ValueError:"
                      "    print('refused')" ]
                File.WriteAllText(Path.Combine(dir, "driver.py"), String.Join("\n", driver))
                let psi = Diagnostics.ProcessStartInfo("python", "driver.py")
                psi.WorkingDirectory <- dir
                psi.RedirectStandardOutput <- true
                psi.RedirectStandardError <- true
                psi.UseShellExecute <- false
                psi.StandardOutputEncoding <- Text.Encoding.UTF8
                use p = Diagnostics.Process.Start psi
                let out = p.StandardOutput.ReadToEnd() + p.StandardError.ReadToEnd()
                p.WaitForExit()
                Assert.Equal("'h\\xe9llo\\r\\nworld'|False|refused", String.Join("|", out.Replace("\r\n", "\n").Trim().Split('\n')))
            match generate (CSharp Quod.CodegenCSharp.defaultOptions) (Path.Combine(dir, "main.quod")) typed r false with
            | Result.Error why -> failwith why
            | Ok g ->
                let runtime = g.Imported |> List.find (fun (m, _) -> m = "files") |> snd
                Assert.Contains("public static Files WriteFile(Files f, string path, string text)", runtime)
        | other -> failwithf "%A" other)

[<Fact>]
let ``files are listed in order, a write that fails says so, and an unrooted Files takes absolute paths`` () =
    let source =
        "import files\n\nfn names(f: files.Files, dir: string) -> (files.Files, seq<string>)\n"
        + "  requires len(dir) == 0 || dir[len(dir) - 1] != '/'\n  ensures result == files.list_files(f, dir)\n{\n  files.list_files(f, dir)\n}\n"
    withMain source (fun dir outcome ->
        match outcome with
        | Checked(typed, r) ->
            Assert.Empty(errorsOf r)
            match generate (Python false) (Path.Combine(dir, "main.quod")) typed r false with
            | Result.Error why -> failwith why
            | Ok g ->
                File.WriteAllText(Path.Combine(dir, "main.py"), g.Code)
                for m, text in g.Imported do File.WriteAllText(Path.Combine(dir, m + ".py"), text)
                let driver =
                    [ "import os, main, files"
                      "base = os.path.abspath('data').replace(os.sep, '/')"
                      "f = files.Files.unrooted()"
                      "print([files.try_write(f, base + '/d/' + n, n)[1] for n in ['b', 'é', 'a', 'a']])"
                      "os.makedirs(base + '/d/sub')"
                      "print(files.try_write(f, base + '/d/sub', 'x')[1])"
                      "print(ascii(main.names(f, base + '/d')[1]), main.names(f, base + '/none')[1])"
                      "print(ascii(main.names(files.Files('data'), 'd')[1]), len(os.listdir('data/d')))"
                      "open('data/bad', 'wb').write(b'\\xff')"
                      "print([type(files.try_read(f, base + x)[1]).__name__[-4:] for x in ['/d/a', '/bad', '/none']], files.try_delete(f, base + '/d/a')[1], os.path.exists('data/d/a'))"
                      "try:"
                      "    files.try_write(files.Files('data'), base + '/d/a', 'x')"
                      "except ValueError:"
                      "    print('refused')" ]
                File.WriteAllText(Path.Combine(dir, "driver.py"), String.Join("\n", driver))
                let psi = Diagnostics.ProcessStartInfo("python", "driver.py")
                psi.WorkingDirectory <- dir
                psi.RedirectStandardOutput <- true
                psi.RedirectStandardError <- true
                psi.UseShellExecute <- false
                use p = Diagnostics.Process.Start psi
                let out = p.StandardOutput.ReadToEnd() + p.StandardError.ReadToEnd()
                p.WaitForExit()
                Assert.Equal("[True, True, True, True]|False|['a', 'b', '\\xe9'] []|['a', 'b', '\\xe9'] 4|['Some', 'None', 'None'] True False|refused", String.Join("|", out.Replace("\r\n", "\n").Trim().Split('\n')))
        | other -> failwithf "%A" other)

// --- private helpers that only contracts call -----------------------------------------------------------

let private helperSource =
    "import files\n\n"
    + "// the text of a file, in a map: only the contract uses it\n"
    + "private fn text_at(m: map<string, string>, path: string) -> string\n{\n  if path in m { m[path] } else { \"\" }\n}\n\n"
    + "// used by the code\n"
    + "private fn bang(s: string) -> string\n{\n  s + \"!\"\n}\n\n"
    + "fn shout(f: files.Files, path: string) -> files.Files\n"
    + "  ensures files.contents(result) == put(files.contents(f), path, bang(text_at(files.contents(f), path)))\n"
    + "{\n  let r = files.read_file(f, path);\n  let g = r.0;\n  match r.1 {\n    None => files.write_file(g, path, bang(\"\")),\n    Some(text) => files.write_file(g, path, bang(text)),\n  }\n}\n"

[<Fact>]
let ``a private helper that only a contract calls is not generated, so it cannot block the C#`` () =
    withMain helperSource (fun dir outcome ->
        match outcome with
        | Checked(typed, r) ->
            Assert.Empty(errorsOf r)
            match generate (CSharp Quod.CodegenCSharp.defaultOptions) (Path.Combine(dir, "main.quod")) typed r false with
            | Result.Error why -> failwith why
            | Ok g ->
                // the helper over map<string, string> is left out (C# could not hold it), the one the code calls is kept
                Assert.DoesNotContain("_quod_f_text_at", g.Code)
                Assert.Contains("_quod_f_bang(", g.Code)
            match generate (Python false) (Path.Combine(dir, "main.quod")) typed r false with
            | Result.Error why -> failwith why
            | Ok g ->
                Assert.DoesNotContain("_quod_f_text_at", g.Code)
                Assert.Contains("def _quod_f_bang(", g.Code)
        | other -> failwithf "%A" other)

let private proofOnlyIf =
    "lemma trivial(x: int)\n  ensures x + 0 == x\n{\n}\n\nfn identity(x: int) -> int\n  ensures result == x\n{\n  if x > 0 {\n    trivial(x);\n    assert x >= 1;\n  }\n  x\n}\n"

[<Fact>]
let ``an if that holds only proof steps leaves a block that Python can load`` () =
    withMain proofOnlyIf (fun dir outcome ->
        match outcome with
        | Checked(typed, r) ->
            Assert.Empty(errorsOf r)
            match generate (Python false) (Path.Combine(dir, "main.quod")) typed r false with
            | Result.Error why -> failwith why
            | Ok g -> Assert.Contains("if (x > 0):\n        pass\n    return x", g.Code.Replace("\r\n", "\n"))
        | other -> failwithf "%A" other)

let private drainSource =
    "import console\nimport option\n\nfn drain(c: console.Console) -> console.Console\n  ensures console.written(result) == console.written(c)\n"
    + "  ensures console.pending(result) == console.pending(c)[len(console.pending(c))..]\n  decreases len(console.pending(c))\n{\n"
    + "  let r = console.read_line(c);\n  match r.1 {\n    None => r.0,\n    Some(line) => drain(r.0),\n  }\n}\n"

[<Fact>]
let ``a tail call after a let, in a match, runs as a loop`` () =
    withMain drainSource (fun dir outcome ->
        match outcome with
        | Checked(typed, r) ->
            Assert.Empty(errorsOf r)
            match generate (Python false) (Path.Combine(dir, "main.quod")) typed r false with
            | Result.Error why -> failwith why
            | Ok g ->
                Assert.Contains("while True:", g.Code)
                Assert.DoesNotContain("lambda line: _quod_f_drain", g.Code)
        | other -> failwithf "%A" other)

[<Fact>]
let ``a loop that reads the console may declare the pair it reads in its body`` () =
    let src =
        "import console\nimport option\n\nfn skip(c: console.Console, n: nat) -> console.Console\n  ensures console.written(result) == console.written(c)\n  loose\n{\n"
        + "  let mut d = c;\n  let mut i: nat = 0;\n  while i < n\n    invariant i <= n\n    invariant console.written(d) == console.written(c)\n    decreases n - i\n  {\n"
        + "    let r = console.read_line(d);\n    d = r.0;\n    i = i + 1;\n  }\n  d\n}\n"
    withMain src (fun _ outcome ->
        match outcome with
        | Checked(_, r) -> Assert.DoesNotContain("hand it back", String.Join(" | ", errorsOf r |> List.map (fun d -> d.Message)))
        | Rejected ds -> Assert.DoesNotContain("hand it back", String.Join(" | ", ds |> List.map (fun d -> d.Message)))
        | other -> failwithf "%A" other)

/// quod run (second trial of 0.7.1): `main` is an expression that calls a statement function,
/// whose proof steps (a lemma deeper than the evaluator's recursion, an assertion) are erased.
let private callsStatementSource = """import console

lemma deep(k: nat)
  ensures k >= 0
  decreases k
{
  if k > 0 { deep(k - 1); }
}

fn greet(c: console.Console) -> console.Console
  ensures console.written(result) == console.written(c) + ["hi"]
  ensures console.pending(result) == console.pending(c)
{
  deep(1000);
  let d = console.say(c, "hi");
  assert console.written(d) == console.written(c) + ["hi"];
  d
}

fn main(c: console.Console) -> console.Console
  ensures console.written(result) == console.written(c) + ["hi"]
  ensures console.pending(result) == console.pending(c)
{
  greet(c)
}
"""

[<Fact>]
let ``a run calls a statement function from an expression and skips its proof steps`` () =
    withMain callsStatementSource (fun _ outcome ->
        match outcome with
        | Checked(typed, r) ->
            Assert.Empty(errorsOf r)
            let fns = typed.Fns |> List.map (fun f -> f.Name, f) |> Map.ofList
            let main = fns.["main"]
            let console = Quod.Eval.VData(Quod.Capabilities.capabilityType, [ Quod.Eval.VSeq []; Quod.Eval.VSeq [] ])
            let hi = Quod.Eval.VSeq [ for c in "hi" -> Quod.Eval.VChar(int c) ]
            match Quod.Eval.Evaluator(fns, false, true).Run(main, [ console ]) with
            | Quod.Eval.VData(_, [ Quod.Eval.VSeq written; _ ]) -> Assert.Equal<Quod.Eval.Value list>([ hi ], written)
            | other -> failwithf "%A" other
            Assert.Throws<Quod.Eval.CannotEvaluate>(fun () -> Quod.Eval.Evaluator(fns).Run(main, [ console ]) |> ignore) |> ignore
        | other -> failwithf "%A" other)

// --- the cache of `quod run` (0.7.3): a verdict is tied to the text it was made on -------------

let private cacheSource =
    "fn double(x: int) -> int ensures result == x * 2 { x * 2 }"

[<Fact>]
let ``the key of a verdict follows the program text and --require-contracts, not the time limits`` () =
    let s = Quod.Pipeline.defaultSettings
    let key src settings = Quod.Pipeline.verdictKey "p.quod" src settings
    Assert.True((key cacheSource s).IsSome)
    Assert.Equal(key cacheSource s, key cacheSource { s with Budget = 0; Timeout = 99 })
    Assert.NotEqual(key cacheSource s, key (cacheSource + " ") s)
    Assert.NotEqual(key cacheSource s, key cacheSource { s with RequireContracts = true })
    Assert.True((key "fn (" s).IsNone)

[<Fact>]
let ``a program already proved is type-checked again but sends nothing to z3`` () =
    let s = { Quod.Pipeline.defaultSettings with AlreadyProved = true; Z3 = Some "no-such-z3.exe" }
    match Quod.Pipeline.check "p.quod" cacheSource s with
    | Quod.Pipeline.Checked(typed, r) ->
        Assert.Equal(1, typed.Fns.Length)
        Assert.Empty(Quod.Pipeline.errorsOf r)
    | other -> failwithf "%A" other
    // a type error is still found
    match Quod.Pipeline.check "p.quod" "fn bad(x: int) -> int { true }" s with
    | Quod.Pipeline.Rejected _ -> ()
    | other -> failwithf "%A" other

// --- the clock and the random numbers (0.8) ----------------------------------------------------------

let private elapsed =
    "import clock\n\nfn elapsed(k: clock.Clock) -> (clock.Clock, int)\n  ensures result.1 >= 0\n  loose (a, b) => true\n"
    + "{\n  let a = clock.ticks(k);\n  let b = clock.ticks(a.0);\n  (b.0, b.1 - a.1)\n}\n"

let private roll =
    "import rand\n\nfn roll(r: rand.Rand) -> (rand.Rand, int)\n  ensures 1 <= result.1 <= 6\n  loose (a, b) => true\n"
    + "{\n  let d = rand.below(r, 6);\n  (d.0, d.1 + 1)\n}\n"

[<Fact>]
let ``a duration is never negative, from the monotonic clock the model admits`` () =
    verified elapsed

[<Fact>]
let ``nothing is known of a draw but its range, nor of the wall clock`` () =
    let proofFails (src: string) =
        withMain src (fun _ outcome ->
            match outcome with
            | Checked(_, r) -> Assert.True(errorsOf r |> List.exists (fun d -> d.Kind = "proof"), "no failed proof")
            | other -> failwithf "%A" other)
    proofFails (roll.Replace("1 <= result.1 <= 6", "result.1 == 3"))
    proofFails (elapsed.Replace("result.1 >= 0", "result.1 > 0"))
    proofFails "import clock\n\nfn now(k: clock.Clock) -> (clock.Clock, int)\n  ensures result.1 > 1000\n  loose (a, b) => true\n{\n  clock.unix(k)\n}\n"

[<Fact>]
let ``a function that returns what a draw gave must declare its freedom`` () =
    withMain (roll.Replace("  loose (a, b) => true\n", "")) (fun _ outcome ->
        match outcome with
        | Checked(_, r) -> Assert.True(errorsOf r |> List.exists (fun d -> d.Message.Contains "two different results"))
        | other -> failwithf "%A" other)

[<Fact>]
let ``a clock and a source of random numbers are used once, cannot be built, and cannot be read in code`` () =
    rejected "has already been used" "import clock\n\nfn bad(k: clock.Clock) -> (clock.Clock, int) {\n  let a = clock.ticks(k);\n  clock.ticks(k)\n}\n"
    rejected "has already been used" "import rand\n\nfn bad(r: rand.Rand) -> (rand.Rand, int) {\n  let a = rand.below(r, 6);\n  rand.below(r, 6)\n}\n"
    rejected "cannot be built" "import clock\n\nfn bad(k: clock.Clock) -> clock.Clock {\n  clock.Clock(0)\n}\n"
    rejected "cannot be built" "import rand\n\nfn bad(r: rand.Rand) -> rand.Rand {\n  rand.Rand(1)\n}\n"
    rejected "reads the model" "import clock\n\nfn bad(k: clock.Clock) -> int {\n  clock.last(k)\n}\n"
    rejected "cannot be put in a sequence" "import rand\n\nfn bad(r: rand.Rand) -> seq<rand.Rand> {\n  [r]\n}\n"

[<Fact>]
let ``rand.below refuses a call that does not show n is positive`` () =
    withMain "import rand\n\nfn bad(r: rand.Rand, n: int) -> (rand.Rand, int)\n{\n  rand.below(r, n)\n}\n" (fun _ outcome ->
        match outcome with
        | Checked(_, r) -> Assert.True(errorsOf r |> List.exists (fun d -> d.Kind = "proof"), "no failed proof")
        | other -> failwithf "%A" other)

[<Fact>]
let ``the generated Python reads the clock that goes forward and draws within the range`` () =
    // one file with both programs: their imports put together
    let both = "import clock\nimport rand\n\n" + elapsed.Replace("import clock\n\n", "") + "\n" + roll.Replace("import rand\n\n", "")
    withMain both (fun dir outcome ->
        match outcome with
        | Checked(typed, r) ->
            let file = Path.Combine(dir, "main.quod")
            match generate (Python false) file typed r false with
            | Result.Error why -> failwith why
            | Ok g ->
                File.WriteAllText(Path.Combine(dir, "main.py"), g.Code)
                for m, text in g.Imported do File.WriteAllText(Path.Combine(dir, m + ".py"), text)
                // the host's clock goes back (10, then 4): the Clock does not
                let script =
                    "import clock, rand, main; "
                    + "ts = iter([10, 4]); k = clock.Clock(ticks=lambda: next(ts)); print(main.elapsed(k)[1]); "
                    + "r = rand.Rand(7); draws = [main.roll(r)[1] for _ in range(200)]; print(min(draws), max(draws))"
                let psi = Diagnostics.ProcessStartInfo("python", "-c \"" + script + "\"")
                psi.WorkingDirectory <- dir
                psi.RedirectStandardOutput <- true
                psi.RedirectStandardError <- true
                psi.UseShellExecute <- false
                use p = Diagnostics.Process.Start psi
                let out = p.StandardOutput.ReadToEnd() + p.StandardError.ReadToEnd()
                p.WaitForExit()
                Assert.Equal("0\n1 6", out.Trim().Replace("\r\n", "\n"))
            match generate (CSharp Quod.CodegenCSharp.defaultOptions) file typed r false with
            | Result.Error why -> failwith why
            | Ok g ->
                Assert.Contains("(ClockModule.Clock, long) Elapsed(ClockModule.Clock k)", g.Code)
                Assert.Contains("RandModule.Below(r, 6L)", g.Code)
                Assert.Contains("Never less than the one before", g.Imported |> List.find (fun (m, _) -> m = "clock") |> snd)
        | other -> failwithf "%A" other)

// --- the network (0.10) ---------------------------------------------------------------------------------

let private oneGet =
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
    let proofFails (src: string) =
        withMain src (fun _ outcome ->
            match outcome with
            | Checked(_, r) -> Assert.True(errorsOf r |> List.exists (fun d -> d.Kind = "proof"), "no failed proof")
            | other -> failwithf "%A" other)
    proofFails (statusOf.Replace("result.1 == 0 || (result.1 >= 100 && result.1 <= 599)", "result.1 == 200"))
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
