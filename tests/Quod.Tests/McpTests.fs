module Quod.Tests.McpTests

open System.Text.Json
open Xunit
open Quod.Tests.VerifyTests

let private settings = { Quod.Pipeline.defaultSettings with Z3 = Some z3Path }

/// Send one request to the server; the parsed response.
let private request (id: int) (method': string) (params': string) : JsonElement =
    let line = "{\"jsonrpc\": \"2.0\", \"id\": " + string id + ", \"method\": \"" + method' + "\", \"params\": " + params' + "}"
    match Quod.Mcp.handle settings line with
    | Some r -> JsonDocument.Parse(r).RootElement
    | None -> failwith "no response"

/// Call a tool; its structured result and its text.
let private call (tool: string) (arguments: string) : JsonElement * string =
    let r = request 7 "tools/call" ("{\"name\": \"" + tool + "\", \"arguments\": " + arguments + "}")
    let result = r.GetProperty "result"
    Assert.False(result.GetProperty("isError").GetBoolean(), result.GetProperty("content").[0].GetProperty("text").GetString())
    result.GetProperty "structuredContent", result.GetProperty("content").[0].GetProperty("text").GetString()

/// Check or build with `--require-contracts`, as `quod mcp --require-contracts` does.
let private strictCallWith (extra: string) (tool: string) (program: string) : JsonElement =
    let strict = { settings with RequireContracts = true }
    let arguments = "{" + extra + "\"source\": " + JsonSerializer.Serialize(program) + "}"
    let line =
        "{\"jsonrpc\": \"2.0\", \"id\": 8, \"method\": \"tools/call\", \"params\": {\"name\": \"" + tool
        + "\", \"arguments\": " + arguments + "}}"
    match Quod.Mcp.handle strict line with
    | Some r -> JsonDocument.Parse(r).RootElement.GetProperty("result").GetProperty("structuredContent").Clone()
    | None -> failwith "no response"

let private strictCall = strictCallWith ""

let private verified (r: JsonElement) = r.GetProperty("verified").GetBoolean()

let private source (program: string) = "{\"source\": " + JsonSerializer.Serialize(program) + "}"

let private clamp =
    "fn clamp(x: int, lo: int, hi: int) -> int\n  requires lo <= hi\n  ensures lo <= result <= hi\n"
    + "  ensures x < lo ==> result == lo\n  ensures x > hi ==> result == hi\n  ensures lo <= x <= hi ==> result == x\n"
    + "{\n  if x < lo { lo } else if x > hi { hi } else { x }\n}\n"

let private weak = "fn clamp(x: int, lo: int, hi: int) -> int requires lo <= hi ensures lo <= result <= hi { if x < lo { lo } else if x > hi { hi } else { x } }"

let private withArgs (program: string) (rest: string) =
    let s = source program
    s.Substring(0, s.Length - 1) + ", " + rest + "}"

[<Fact>]
let ``initialize answers with the protocol version asked for, and four tools are listed`` () =
    let r = request 1 "initialize" "{\"protocolVersion\": \"2025-03-26\", \"capabilities\": {}, \"clientInfo\": {\"name\": \"t\", \"version\": \"0\"}}"
    let result = r.GetProperty "result"
    Assert.Equal("2025-03-26", result.GetProperty("protocolVersion").GetString())
    Assert.Equal("quod", result.GetProperty("serverInfo").GetProperty("name").GetString())
    let tools = (request 2 "tools/list" "{}").GetProperty("result").GetProperty("tools")
    Assert.Equal<string list>([ "quod_check"; "quod_build"; "quod_run"; "quod_reference" ], [ for t in tools.EnumerateArray() -> t.GetProperty("name").GetString() ])

[<Fact>]
let ``a notification gets no response, a bad message a parse error`` () =
    Assert.Equal(None, Quod.Mcp.handle settings "{\"jsonrpc\": \"2.0\", \"method\": \"notifications/initialized\"}")
    let r = JsonDocument.Parse((Quod.Mcp.handle settings "{not json").Value).RootElement
    Assert.Equal(-32700, r.GetProperty("error").GetProperty("code").GetInt32())

[<Fact>]
let ``quod_check verifies a program, and rejects an underspecified one with a witness`` () =
    let ok, text = call "quod_check" (source clamp)
    Assert.True(ok.GetProperty("verified").GetBoolean(), text)
    Assert.StartsWith("verified:", text)
    let bad, _ = call "quod_check" (source weak)
    Assert.False(bad.GetProperty("verified").GetBoolean())
    let d = bad.GetProperty("diagnostics").EnumerateArray() |> Seq.find (fun d -> d.GetProperty("kind").GetString() = "completeness")
    Assert.Equal("underspecified", d.GetProperty("status").GetString())
    Assert.True(d.GetProperty("witness").TryGetProperty("result_a") |> fst)

[<Fact>]
let ``quod_build returns the Python module, and builds nothing from an underspecified program`` () =
    let built, _ = call "quod_build" (source clamp)
    Assert.True(built.GetProperty("built").GetBoolean())
    Assert.Contains("def clamp(", built.GetProperty("code").GetString())
    let refused, _ = call "quod_build" (source weak)
    Assert.False(refused.GetProperty("built").GetBoolean())

[<Fact>]
let ``quod_build writes the code in output_dir, and never replaces a file that it did not generate`` () =
    let dir = System.IO.Path.Combine(System.IO.Path.GetTempPath(), "quod-out-" + System.Guid.NewGuid().ToString "N")
    let args = withArgs clamp ("\"output_dir\": " + JsonSerializer.Serialize dir)
    let r, _ = call "quod_build" args
    let path = r.GetProperty("written").[0].GetString()
    Assert.Contains("def clamp(", System.IO.File.ReadAllText path)
    Assert.False(fst (r.TryGetProperty "code"))
    Assert.True((fst (call "quod_build" args)).GetProperty("built").GetBoolean()) // its own file is replaced
    System.IO.File.WriteAllText(path, "mine")
    let refused = request 9 "tools/call" ("{\"name\": \"quod_build\", \"arguments\": " + args + "}")
    Assert.True(refused.GetProperty("result").GetProperty("isError").GetBoolean())
    Assert.Equal("mine", System.IO.File.ReadAllText path)
    System.IO.Directory.Delete(dir, true)

[<Fact>]
let ``quod_run gives the result, the obligation that fails, or the requires that does not hold`` () =
    let r, text = call "quod_run" (withArgs clamp "\"function\": \"clamp\", \"args\": [15, 0, 10]")
    Assert.Equal("ok", r.GetProperty("status").GetString())
    Assert.Equal(10, r.GetProperty("result").GetInt32())
    Assert.Equal("clamp returns 10", text)
    let req, _ = call "quod_run" (withArgs clamp "\"function\": \"clamp\", \"args\": [1, 5, 0]")
    Assert.Equal("requires-false", req.GetProperty("status").GetString())
    let buggy = "fn last(xs: seq<int>) -> int requires len(xs) > 0 { xs[len(xs)] }"
    let v, _ = call "quod_run" (withArgs buggy "\"function\": \"last\", \"args\": [[1, 2, 3]]")
    Assert.Equal("violation", v.GetProperty("status").GetString())
    Assert.Equal("index in bounds", v.GetProperty("property").GetString())

[<Fact>]
let ``quod_reference gives the language reference, or one section of it`` () =
    let all, _ = call "quod_reference" "{}"
    Assert.Contains("## The language", all.GetProperty("reference").GetString())
    let one, text = call "quod_reference" "{\"section\": \"Hints and lemmas\"}"
    Assert.StartsWith("### Hints and lemmas", text)
    Assert.DoesNotContain("## Completeness", one.GetProperty("reference").GetString())
    let r = request 9 "tools/call" "{\"name\": \"quod_reference\", \"arguments\": {\"section\": \"no such thing\"}}"
    Assert.True(r.GetProperty("result").GetProperty("isError").GetBoolean())

[<Fact>]
let ``a cancelled check stops at once: z3 is killed`` () =
    // test of 0.1.1: a cancelled call ran to its end; quod mcp now cancels it (notifications/cancelled)
    let slow = String.concat "\n" [ for k in 0 .. 7 -> "fn f" + string k + "(a: int) -> int requires a > 0 ensures result == 0 { (a * a * a - a + 6 * " + string k + ") % 6 }" ]
    use cts = new System.Threading.CancellationTokenSource()
    cts.CancelAfter 1000
    let clock = System.Diagnostics.Stopwatch.StartNew()
    match Quod.Pipeline.check "slow.quod" slow { settings with Cancel = cts.Token } with
    | Quod.Pipeline.Failure(message, _) -> Assert.Contains("cancelled", message)
    | _ -> failwith "expected the check to be cancelled"
    Assert.True(clock.Elapsed.TotalSeconds < 5.0, "cancelled after " + string clock.Elapsed.TotalSeconds + " s")

[<Fact>]
let ``progress is told when each step starts and ends, and always grows`` () =
    let told = ResizeArray<float * int * string>()
    match Quod.Pipeline.check "p.quod" clamp { settings with Progress = fun d t what -> told.Add((d, t, what)) } with
    | Quod.Pipeline.Checked _ ->
        let values = [ for (d, _, _) in told -> d ]
        Assert.True(List.pairwise values |> List.forall (fun (a, b) -> b > a), sprintf "%A" values)
        Assert.Equal(2.0, List.last values)
        Assert.All(told, fun (_, t, _) -> Assert.Equal(2, t))
        let (_, _, first) = told.[0]
        Assert.Equal("checking the obligations of clamp", first)
    | _ -> failwith "expected a check"

[<Fact>]
let ``a broken postcondition in quod_run comes with the value returned and the clause`` () =
    // test of 0.1.1: the agent had to reread the source to know what was expected
    let add = "fn add(a: int, b: int) -> int ensures result == a + b { if a == b * b * b && b > 2 { return a + b + 1; } return a + b; }"
    let r, text = call "quod_run" (withArgs add "\"function\": \"add\", \"args\": [27, 3]")
    Assert.Equal("violation", r.GetProperty("status").GetString())
    Assert.Equal(31, r.GetProperty("returned").GetInt32())
    Assert.Equal("result == a + b", r.GetProperty("text").GetString())
    Assert.Contains("add(27, 3) returned 31, but postcondition (ensures #1) fails: `result == a + b`", text)

[<Fact>]
let ``the reference served to agents has no vocabulary of the design documents`` () =
    let all, _ = call "quod_reference" "{}"
    let text = all.GetProperty("reference").GetString()
    Assert.DoesNotContain("pillar", text)
    Assert.DoesNotContain("principle 2", text)
    Assert.Contains("## Completeness, built in", text)

/// Second trial of 0.7.1: the MCP server pointed at an older binary, and nothing showed it.
[<Fact>]
let ``the summaries of quod_check and quod_build end with the version`` () =
    let stamp = "[quod " + Quod.Diagnostics.quodVersion + "]"
    let checkedR, _ = call "quod_check" (source "fn g(x: int) -> int ensures result == x + 1 { x + 1 }")
    let summary = checkedR.GetProperty("summary").GetString()
    Assert.StartsWith("verified: ", summary)
    Assert.EndsWith(stamp, summary)
    let built, _ = call "quod_build" (source "fn g(x: int) -> int ensures result == x + 1 { x + 1 }")
    Assert.EndsWith(stamp, built.GetProperty("summary").GetString())

// --- --require-contracts ------------------------------------------------------------

/// A statement function without ensures, as Qwen3 wrote max_subarray (run t6-qwen3-30b).
let private noContract =
    "fn f(xs: seq<int>) -> int { let mut n = 0; let mut i = 0; while i < len(xs) invariant 0 <= i <= len(xs) decreases len(xs) - i { n = n + 1; i = i + 1; } return n; }"

[<Fact>]
let ``a statement function without ensures is a warning by default, an error with require-contracts`` () =
    let plain, _ = call "quod_check" (source noContract)
    Assert.True(verified plain)
    let strict = strictCall "quod_check" noContract
    Assert.False(verified strict)
    Assert.Contains("missing (no ensures)", strict.GetProperty("summary").GetString())

[<Fact>]
let ``require-contracts does not build a function without ensures, even with run-time checks`` () =
    let r = strictCallWith "\"runtime_checks\": true, " "quod_build" noContract
    Assert.False(r.GetProperty("built").GetBoolean())
    Assert.Contains("--require-contracts", r.GetProperty("summary").GetString())

[<Fact>]
let ``require-contracts refuses an expression function nothing calls`` () =
    let plain, _ = call "quod_check" (source "fn g(x: int) -> int { x + 1 }")
    Assert.True(verified plain)
    Assert.False(verified (strictCall "quod_check" "fn g(x: int) -> int { x + 1 }"))
    // recursion is not a caller
    let recursive = "fn sum(xs: seq<int>) -> int decreases len(xs) { if len(xs) == 0 { 0 } else { sum(xs[..len(xs) - 1]) + xs[len(xs) - 1] } }"
    Assert.False(verified (strictCall "quod_check" recursive))

[<Fact>]
let ``require-contracts refuses a loose that accepts every result`` () =
    let program = "fn f(x: int) -> int ensures result > x loose (a, b) => true { x + 1 }"
    let plain, _ = call "quod_check" (source program)
    Assert.True(verified plain)
    Assert.False(verified (strictCall "quod_check" program))
    Assert.False((strictCall "quod_build" program).GetProperty("built").GetBoolean())

[<Fact>]
let ``require-contracts refuses a requires that fixes a parameter, not one that relates them`` () =
    let sort = "fn sort(xs: seq<int>) -> seq<int> requires len(xs) == 0 ensures len(result) == len(xs) { xs }"
    Assert.True(verified (fst (call "quod_check" (source sort))))
    let r = strictCall "quod_check" sort
    Assert.False(verified r)
    Assert.Contains("input fixed by its requires", r.GetProperty("summary").GetString())
    Assert.False(verified (strictCall "quod_check" "fn f(x: int) -> int requires x == 5 ensures result == x { x }"))
    Assert.True(verified (strictCall "quod_check" "fn f(x: int, y: int) -> int requires x == y ensures result == x + y { x + y }"))
    Assert.True(verified (strictCall "quod_check" "fn f(xs: seq<int>, n: nat) -> int requires n == len(xs) ensures result == n + 1 { n + 1 }"))
    Assert.True(verified (strictCall "quod_check" "fn f(x: int) -> int requires x > 0 ensures result == x + 1 { x + 1 }"))
    // a fixed length of 2 or more is a record: a colour, a date
    Assert.True(verified (strictCall "quod_check" "fn lum(rgb: seq<int>) -> int requires len(rgb) == 3 ensures result == rgb[0] + rgb[1] + rgb[2] { rgb[0] + rgb[1] + rgb[2] }"))
    Assert.False(verified (strictCall "quod_check" "fn f(xs: seq<int>) -> int requires len(xs) == 1 ensures result == xs[0] { xs[0] }"))

[<Fact>]
let ``require-contracts refuses a contract its requires already gives for an unchanged argument`` () =
    let sort = "fn sort(xs: seq<int>) -> seq<int> requires forall i in 0..len(xs) - 1: xs[i] <= xs[i + 1] ensures result == xs { xs }"
    Assert.True(verified (fst (call "quod_check" (source sort))))
    let r = strictCall "quod_check" sort
    Assert.False(verified r)
    Assert.Contains("already guaranteed by its requires", r.GetProperty("summary").GetString())
    Assert.False(verified (strictCall "quod_check" "fn f(x: int) -> int requires x > 0 ensures result == x { x }"))
    // a requires that a real function needs
    Assert.True(verified (strictCall "quod_check" "fn inc(x: int) -> int requires x > 0 ensures result == x + 1 { x + 1 }"))

[<Fact>]
let ``quod contract evaluates a contract on given arguments and results`` () =
    let src = "fn f(x: int) -> int requires x > 0 ensures result == x + 1 { x + 1 }"
    match Quod.Mcp.contractCases "p.quod" src "f" "[{\"args\": [2], \"results\": [3, 4]}, {\"args\": [-1], \"results\": [0]}]" with
    | Ok text -> Assert.Equal("[{\"requires\":true,\"results\":[true,false]},{\"requires\":false,\"results\":[true]}]", text)
    | Result.Error why -> failwith why

[<Fact>]
let ``require-contracts refuses a lemma written as a function`` () =
    let lemma = "fn fact(x: int) -> bool ensures result ensures x + 1 > x { return true; }"
    Assert.True(verified (fst (call "quod_check" (source lemma))))
    Assert.False(verified (strictCall "quod_check" lemma))

[<Fact>]
let ``each loose shows two results it accepts`` () =
    let program = "fn f(x: int) -> int ensures result >= 0 loose (a, b) => a + b >= 0 { if x > 0 { x } else { 0 } }"
    let r, _ = call "quod_check" (source program)
    let summary = r.GetProperty("summary").GetString()
    Assert.Contains("loose: f (x = ", summary)
    Assert.Contains(" or ", summary)

[<Fact>]
let ``quod_build generates C# on request, and refuses an unknown target`` () =
    let args = "{\"target\": \"csharp\", \"namespace\": \"Acme.Rules\", \"source\": " + JsonSerializer.Serialize(clamp) + "}"
    let r, _ = call "quod_build" args
    Assert.True(r.GetProperty("built").GetBoolean())
    Assert.Equal("csharp", r.GetProperty("language").GetString())
    Assert.Contains("namespace Acme.Rules", r.GetProperty("code").GetString())
    let bad = request 9 "tools/call" ("{\"name\": \"quod_build\", \"arguments\": {\"target\": \"cobol\", \"source\": " + JsonSerializer.Serialize(clamp) + "}}")
    Assert.True(bad.GetProperty("result").GetProperty("isError").GetBoolean())

[<Fact>]
let ``the reference served to agents has no solution of a task`` () =
    let all, _ = call "quod_reference" "{}"
    let text = all.GetProperty("reference").GetString()
    for task in [ "binary_search"; "merge_intervals"; "rle_encode"; "bounded_queue"; "max_subarray"; "rotate"
                  "gcd"; "merge_sorted"; "majority_element"; "transpose"; "next_permutation"; "two_sum_sorted" ] do
        Assert.DoesNotContain("fn " + task + "(", text)

[<Fact>]
let ``require-contracts keeps the expression functions a contract is stated with`` () =
    let program =
        "fn sum(xs: seq<int>) -> int decreases len(xs) { if len(xs) == 0 { 0 } else { sum(xs[..len(xs) - 1]) + xs[len(xs) - 1] } }\n"
        + "fn total(xs: seq<int>) -> int ensures result == sum(xs) {\n"
        + "  let mut s = 0; let mut i = 0;\n"
        + "  while i < len(xs) invariant 0 <= i <= len(xs) invariant s == sum(xs[..i]) decreases len(xs) - i { s = s + xs[i]; i = i + 1; }\n"
        + "  return s; }"
    Assert.True(verified (strictCall "quod_check" program))
    Assert.True(verified (strictCall "quod_check" clamp))

/// --smt-log is what z3 received: replayed on a new z3, it gives the answers it records.
[<Fact>]
let ``the smt log replays to the answers it records`` () =
    let src = "fn f(a: int) -> int\n  ensures result >= a\n{\n  a\n}\n"
    let log = System.IO.Path.GetTempFileName()
    try
        Quod.Pipeline.check "p.quod" src { settings with SmtLog = Some log } |> ignore
        let lines = System.IO.File.ReadAllLines log
        Assert.Contains(lines, fun l -> l.StartsWith "(get-value")
        let recorded =
            lines |> Array.filter (fun l -> l.StartsWith "; answer: ")
            |> Array.map (fun l -> (l.Substring 10).Split(' ').[0])
        Assert.NotEmpty recorded
        let psi = System.Diagnostics.ProcessStartInfo(z3Path, "-smt2 \"" + log + "\"")
        psi.RedirectStandardOutput <- true
        psi.UseShellExecute <- false
        use z3 = System.Diagnostics.Process.Start psi
        let out = z3.StandardOutput.ReadToEnd()
        z3.WaitForExit()
        let replayed =
            out.Split('\n') |> Array.map (fun l -> l.Trim())
            |> Array.filter (fun l -> l = "sat" || l = "unsat" || l = "unknown")
        Assert.Equal<string[]>(recorded, replayed)
    finally
        System.IO.File.Delete log

[<Fact>]
let ``source and path together are refused: the verdict would be on one of them only`` () =
    let arguments = withArgs clamp "\"path\": \"other.quod\""
    let r = request 7 "tools/call" ("{\"name\": \"quod_check\", \"arguments\": " + arguments + "}")
    let result = r.GetProperty "result"
    Assert.True(result.GetProperty("isError").GetBoolean())
    Assert.Contains("not both", result.GetProperty("content").[0].GetProperty("text").GetString())

[<Fact>]
let ``the report says which modules a verdict rests on`` () =
    let ok, text = call "quod_check" (source "import option\n\nfn f() -> option.Option<int>\n  ensures result == option.Some(1)\n{\n  option.Some(1)\n}\n")
    Assert.True(ok.GetProperty("verified").GetBoolean(), text)
    Assert.Equal("standard library", ok.GetProperty("modules").GetProperty("option").GetString())
    Assert.Contains("modules: option (standard library)", text)

/// 0.8: quod_run replays a program on a clock and a source of random numbers given as numbers: the model's, the same each time.
[<Fact>]
let ``quod_run replays a clock and a source of random numbers from the numbers it is given`` () =
    let program =
        "import clock\nimport rand\n\n"
        + "fn roll(r: rand.Rand) -> (rand.Rand, int)\n  ensures 1 <= result.1 <= 6\n  loose (a, b) => true\n{\n  let d = rand.below(r, 6);\n  (d.0, d.1 + 1)\n}\n\n"
        + "fn elapsed(k: clock.Clock) -> (clock.Clock, int)\n  ensures result.1 >= 0\n  loose (a, b) => true\n{\n  let a = clock.ticks(k);\n  let b = clock.ticks(a.0);\n  (b.0, b.1 - a.1)\n}\n"
    let rolled, _ = call "quod_run" (withArgs program "\"function\": \"roll\", \"args\": [5]")
    Assert.Equal("ok", rolled.GetProperty("status").GetString())
    Assert.Equal("[5,6]", rolled.GetProperty("result").GetRawText())
    let lasted, _ = call "quod_run" (withArgs program "\"function\": \"elapsed\", \"args\": [100]")
    Assert.Equal("[102,1]", lasted.GetProperty("result").GetRawText())

/// After 1.2.0: quod_run never runs a program: a Process is given the replies it will get, and gives back the runs it was asked for.
[<Fact>]
let ``quod_run replays the replies it is given to a process and reports the runs`` () =
    let program =
        "import process\n\nfn ask(p: process.Process) -> (process.Process, int, string, string)\n  ensures process.ran(result.0) == process.ran(p) + [(\"z3\", [\"-in\"], \"(check-sat)\")]\n  loose (a, b) => true\n{\n  process.run(p, \"z3\", [\"-in\"], \"(check-sat)\")\n}\n"
    let ok, _ = call "quod_run" (withArgs program "\"function\": \"ask\", \"args\": [{\"replies\": [[0, \"sat\", \"\"]]}]")
    Assert.Equal("ok", ok.GetProperty("status").GetString())
    Assert.Equal("[{\"runs\":[[\"z3\",[\"-in\"],\"(check-sat)\"]],\"started\":[],\"sent\":[]},0,\"sat\",\"\"]", ok.GetProperty("result").GetRawText().Replace(" ", ""))
    let none, _ = call "quod_run" (withArgs program "\"function\": \"ask\", \"args\": [{}]")
    // nothing to replay: the run fails, with a reason, and the exit code is -1
    let r = none.GetProperty("result")
    Assert.Equal(-1, r[1].GetInt32())
    Assert.Equal("no reply to replay", r[3].GetString())

/// After 1.2.0 (step 3): quod_run replays a session from the answers it is given, and reports what was started and sent.
[<Fact>]
let ``quod_run replays a session from the answers it is given`` () =
    let program =
        "import process\nimport option\n\nfn ask(p: process.Process) -> (process.Process, string, int)\n"
        + "  ensures len(process.sent(result.0)) == len(process.sent(p)) + 1\n  loose (a, b) => true\n{\n"
        + "  let s = process.start(p, \"z3\", [\"-in\"]);\n  let w = process.write(s.0, s.1, \"(check-sat)\\n\");\n"
        + "  let r = process.read_line(w, s.1, 1000);\n  let e = process.stop(r.0, s.1);\n  (e.0, option.value_or(r.1, \"none\"), e.1)\n}\n"
    let ok, _ = call "quod_run" (withArgs program "\"function\": \"ask\", \"args\": [{\"answers\": [[1, \"\"], [1, \"sat\"], [0, \"\"]]}]")
    Assert.Equal("ok", ok.GetProperty("status").GetString())
    Assert.Equal("[{\"runs\":[],\"started\":[[\"z3\",[\"-in\"]]],\"sent\":[[1,\"(check-sat)\\n\"]]},\"sat\",0]", ok.GetProperty("result").GetRawText().Replace(" ", ""))
    // nothing to replay: the session does not start, nothing is read, the code is -1
    let none, _ = call "quod_run" (withArgs program "\"function\": \"ask\", \"args\": [{}]")
    Assert.Equal("[{\"runs\":[],\"started\":[[\"z3\",[\"-in\"]]],\"sent\":[[-1,\"(check-sat)\\n\"]]},\"none\",-1]", none.GetProperty("result").GetRawText().Replace(" ", ""))

/// 0.10: quod_run never sends a request: a Net is given the replies it will get, and gives back the requests it was asked to send.
[<Fact>]
let ``quod_run replays the replies it is given to a net and reports the requests`` () =
    let program =
        "import net\n\nfn visit(n: net.Net) -> (net.Net, int, string)\n  ensures net.sent(result.0) == net.sent(n) + [(\"GET\", \"http://a.io/x\", \"\")]\n  loose (a, b) => true\n{\n  net.get(n, \"http://a.io/x\", [])\n}\n"
    let ok, _ = call "quod_run" (withArgs program "\"function\": \"visit\", \"args\": [[[200, \"hello\"], [500, \"later\"]]]")
    Assert.Equal("ok", ok.GetProperty("status").GetString())
    Assert.Equal("[[[\"GET\",\"http://a.io/x\",\"\"]],200,\"hello\"]", ok.GetProperty("result").GetRawText().Replace(" ", ""))
    // nothing to replay: the request fails, with a reason, and the status is 0
    let none, _ = call "quod_run" (withArgs program "\"function\": \"visit\", \"args\": [[]]")
    Assert.Contains(",0,\"no reply to replay\"", none.GetProperty("result").GetRawText())
