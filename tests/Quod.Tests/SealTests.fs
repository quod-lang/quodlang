module Quod.Tests.SealTests

open System
open System.IO
open Xunit
open Quod.Diagnostics
open Quod.Pipeline
open Quod.Tests.VerifyTests

let private settings = { defaultSettings with Z3 = Some z3Path }

let private rules =
    "// a helper that a contract uses\n"
    + "fn floor_of(lo: int, hi: int) -> int { if lo < hi { lo } else { hi } }\n\n"
    + "fn clamp(x: int, lo: int, hi: int) -> int\n  requires lo <= hi\n  ensures x < lo ==> result == lo\n  ensures x > hi ==> result == hi\n  ensures lo <= x <= hi ==> result == x\n"
    + "{\n  if x < lo { lo } else if x > hi { hi } else { x }\n}\n\n"
    + "fn lowest(a: int, b: int) -> int\n  ensures result == floor_of(a, b)\n{\n  if a < b { a } else { b }\n}\n\n"
    + "private fn bump(x: int) -> int\n  ensures result == x + 1\n{\n  x + 1\n}\n"

/// A folder with `rules.quod`, sealed as `quod seal` does it; then `use'` on the folder.
let private sealed' (files: (string * string) list) (rootName: string) (use': string -> unit) =
    let dir = Path.Combine(Path.GetTempPath(), "quod-seal-" + Guid.NewGuid().ToString "N")
    Directory.CreateDirectory dir |> ignore
    try
        for name, text in files do File.WriteAllText(Path.Combine(dir, name), text)
        let root = Path.Combine(dir, rootName)
        match Quod.Modules.load root (File.ReadAllText root) with
        | Ok loaded ->
            let lockPath = Path.Combine(dir, Quod.Seal.lockName)
            let entries, _ = Quod.Seal.seal lockPath [] loaded.Program loaded.Files root [] []
            Quod.Seal.write lockPath entries
        | Result.Error ds -> failwithf "%A" ds
        use' dir
    finally
        Directory.Delete(dir, true)

let private checkIn (dir: string) (name: string) (text: string) =
    let path = Path.Combine(dir, name)
    File.WriteAllText(path, text)
    check path text settings

let private refused (expected: string) (outcome: Outcome) =
    match outcome with
    | Rejected ds -> Assert.True(ds |> List.exists (fun d -> d.Message.Contains expected), "no error with '" + expected + "' in: " + String.Join(" | ", ds |> List.map (fun d -> d.Message)))
    | other -> failwithf "expected a sealed contract to be refused, got %A" other

[<Fact>]
let ``the public functions with an ensures are sealed, with the definitions their contracts use`` () =
    sealed' [ "rules.quod", rules ] "rules.quod" (fun dir ->
        let lock = File.ReadAllText(Path.Combine(dir, "contracts.lock"))
        Assert.Contains("file rules.quod", lock)
        Assert.Contains("fn clamp(x: int, lo: int, hi: int) -> int", lock)
        Assert.Contains("  ensures lo <= x && x <= hi ==> result == x", lock)
        Assert.Contains("fn lowest(a: int, b: int) -> int", lock)
        Assert.Contains("  uses fn floor_of(lo: int, hi: int) -> int", lock)
        // a private function, and a helper without a contract of its own that nothing seals, are not entries
        Assert.DoesNotContain("fn bump", lock)
        Assert.Equal(2, (Quod.Seal.read (Path.Combine(dir, "contracts.lock"))).Length))

[<Fact>]
let ``a program as it was sealed is checked, and comments, spacing, new functions and private changes do not matter`` () =
    sealed' [ "rules.quod", rules ] "rules.quod" (fun dir ->
        match checkIn dir "rules.quod" rules with
        | Checked(_, r) -> Assert.Empty(errorsOf r)
        | other -> failwithf "%A" other
        let touched =
            rules.Replace("// a helper that a contract uses", "// another comment").Replace("x + 1", "x+1").Replace("{\n  if x < lo", "{\n    if x < lo")
            + "\nfn extra(x: int) -> int\n  ensures result == x\n{\n  x\n}\n"
        match checkIn dir "rules.quod" touched with
        | Checked(_, r) -> Assert.Empty(errorsOf r)
        | other -> failwithf "%A" other)

[<Fact>]
let ``a sealed contract that is weakened or narrowed is refused with the clause, and a new type before anything is proved`` () =
    sealed' [ "rules.quod", rules ] "rules.quod" (fun dir ->
        let at (changed: string) = checkIn dir "rules.quod" changed
        let notRefinement (expected: string) (outcome: Outcome) =
            match outcome with
            | Checked(_, r) -> Assert.Contains(errorsOf r, fun d -> d.Property = Some "refinement of the sealed contract" && d.Message.Contains expected)
            | other -> failwithf "%A" other
        notRefinement "sealed ensures #3 (`lo <= x && x <= hi ==> result == x`) does not follow" (at (rules.Replace("  ensures lo <= x <= hi ==> result == x\n", "")))
        notRefinement "sealed ensures #2 (`x > hi ==> result == hi`) does not follow" (at (rules.Replace("result == hi", "result >= lo")))
        notRefinement "the proposed requires #2 does not follow" (at (rules.Replace("  requires lo <= hi\n", "  requires lo <= hi\n  requires hi < 1000\n")))
        refused "the signature changed" (at (rules.Replace("fn clamp(x: int, lo: int, hi: int) -> int", "fn clamp(x: int, lo: int, hi: int) -> i64")))
        // a new signature is refused before anything is proved: the message is about the seal, nothing else
        match at (rules.Replace("fn clamp(x: int, lo: int, hi: int) -> int", "fn clamp(x: int, lo: int, hi: int) -> i64")) with
        | Rejected ds -> Assert.True(ds |> List.forall (fun d -> d.Status.StartsWith "sealed-"))
        | other -> failwithf "%A" other)

[<Fact>]
let ``a contract means what the functions it calls mean: changing one of them is changing the contract`` () =
    sealed' [ "rules.quod", rules ] "rules.quod" (fun dir ->
        refused "the definition of `floor_of`, which the contract calls, changed"
            (checkIn dir "rules.quod" (rules.Replace("if lo < hi { lo } else { hi }", "if lo > hi { lo } else { hi }"))))

[<Fact>]
let ``a sealed function that is removed is refused, and a program that does not hold the file is not concerned`` () =
    sealed' [ "rules.quod", rules; "other.quod", "fn one() -> int\n  ensures result == 1\n{\n  1\n}\n" ] "rules.quod" (fun dir ->
        let without = rules.Replace("fn lowest(a: int, b: int) -> int\n  ensures result == floor_of(a, b)\n{\n  if a < b { a } else { b }\n}\n\n", "")
        refused "'lowest' was sealed in rules.quod and is no longer there" (checkIn dir "rules.quod" without)
        // another file next to the lock is not sealed by it
        match checkIn dir "other.quod" "fn one() -> int\n  ensures result > 0 && result < 2\n{\n  1\n}\n" with
        | Checked(_, r) -> Assert.Empty(errorsOf r)
        | other -> failwithf "%A" other)

[<Fact>]
let ``the contracts of a module of the program are sealed too, and a lock can be named`` () =
    let util = "fn double(x: int) -> int\n  ensures result == x * 2\n{\n  x * 2\n}\n"
    let main = "import util\n\nfn quad(x: int) -> int\n  ensures result == util.double(util.double(x))\n{\n  util.double(util.double(x))\n}\n"
    sealed' [ "util.quod", util; "main.quod", main ] "main.quod" (fun dir ->
        let lock = File.ReadAllText(Path.Combine(dir, "contracts.lock"))
        Assert.Contains("file util.quod", lock)
        Assert.Contains("file main.quod", lock)
        // the module is changed: a sealed contract of the program calls it, so the program is refused
        File.WriteAllText(Path.Combine(dir, "util.quod"), util.Replace("ensures result == x * 2", "ensures result >= x"))
        let path = Path.Combine(dir, "main.quod")
        refused "sealed contract changed in 'quad': the definition of `util.double`, which the contract calls, changed" (check path main settings)
        // the lock named, from another place: the same
        let elsewhere = { settings with LockFile = Some(Path.Combine(dir, "contracts.lock")) }
        refused "sealed contract changed in 'quad'" (check path main elsewhere))

[<Fact>]
let ``the lock reads as it is written, and what it says of a contract is readable`` () =
    let entries = [ ({ File = "a.quod"; Fn = "f"; Lines = [ "fn f(x: int) -> int"; "  ensures result == x" ] }: Quod.Seal.Entry) ]
    let text = Quod.Seal.render entries
    Assert.Contains("file a.quod\nfn f(x: int) -> int\n  ensures result == x\n", text)
    Assert.Equal<Quod.Seal.Entry list>(entries, Quod.Seal.parse text)

[<Fact>]
let ``the MCP server refuses a program whose sealed contract changed, and has no tool to seal`` () =
    sealed' [ "rules.quod", rules ] "rules.quod" (fun dir ->
        let path = Path.Combine(dir, "rules.quod")
        File.WriteAllText(path, rules.Replace("fn clamp(x: int, lo: int, hi: int) -> int", "fn clamp(x: int, lo: int, hi: int) -> i64"))
        let call (tool: string) =
            let line =
                "{\"jsonrpc\": \"2.0\", \"id\": 9, \"method\": \"tools/call\", \"params\": {\"name\": \"" + tool + "\", \"arguments\": {\"path\": "
                + System.Text.Json.JsonSerializer.Serialize path + "}}}"
            match Quod.Mcp.handle settings line with
            | Some r -> System.Text.Json.JsonDocument.Parse(r).RootElement.GetProperty("result").GetProperty("structuredContent").Clone()
            | None -> failwith "no response"
        let checked' = call "quod_check"
        Assert.False(checked'.GetProperty("verified").GetBoolean())
        Assert.Contains("sealed contract(s) changed", checked'.GetProperty("summary").GetString())
        Assert.Contains("the signature changed", checked'.GetProperty("diagnostics").[0].GetProperty("message").GetString())
        let built = call "quod_build"
        Assert.False(built.GetProperty("built").GetBoolean())
        // no tool changes the lock: the four tools are the ones that read
        let tools = Quod.Mcp.handle settings "{\"jsonrpc\": \"2.0\", \"id\": 1, \"method\": \"tools/list\"}"
        Assert.DoesNotContain("seal", tools.Value.Replace("sealed contract", ""), StringComparison.OrdinalIgnoreCase))

[<Fact>]
let ``clauses are matched by their text: removing one in the middle is one removal, and the lock is named`` () =
    let sealedLines = [ "fn clamp(x: int, lo: int, hi: int) -> int"; "  ensures A"; "  ensures B"; "  ensures C" ]
    Assert.Equal<string list>([ "ensures #2 removed: `B`" ], Quod.Seal.describe sealedLines [ "fn clamp(x: int, lo: int, hi: int) -> int"; "  ensures A"; "  ensures C" ])
    Assert.Equal<string list>([ "ensures #2 changed: `B` became `D`" ], Quod.Seal.describe sealedLines [ "fn clamp(x: int, lo: int, hi: int) -> int"; "  ensures A"; "  ensures D"; "  ensures C" ])
    Assert.Equal<string list>([ "the ensures clauses are in another order: put them back as sealed" ], Quod.Seal.describe sealedLines [ "fn clamp(x: int, lo: int, hi: int) -> int"; "  ensures B"; "  ensures A"; "  ensures C" ])
    // a refusal names the lock
    sealed' [ "rules.quod", rules ] "rules.quod" (fun dir ->
        refused ("(lock: " + Path.Combine(dir, "contracts.lock") + ")") (checkIn dir "rules.quod" (rules.Replace("fn clamp(x: int, lo: int, hi: int) -> int", "fn clamp(x: int, lo: int, hi: int) -> i64"))))

[<Fact>]
let ``a seal that holds is said in the summary, with the lock`` () =
    sealed' [ "rules.quod", rules ] "rules.quod" (fun dir ->
        let path = Path.Combine(dir, "rules.quod")
        File.WriteAllText(path, rules)
        Assert.Equal(Some("2 sealed contract(s) unchanged (lock: " + Path.Combine(dir, "contracts.lock") + ")"), sealNote path rules settings [])
        let line =
            "{\"jsonrpc\": \"2.0\", \"id\": 9, \"method\": \"tools/call\", \"params\": {\"name\": \"quod_check\", \"arguments\": {\"path\": "
            + System.Text.Json.JsonSerializer.Serialize path + "}}}"
        let result = System.Text.Json.JsonDocument.Parse((Quod.Mcp.handle settings line).Value).RootElement.GetProperty("result").GetProperty("structuredContent")
        Assert.True(result.GetProperty("verified").GetBoolean())
        Assert.Contains("; 2 sealed contract(s) unchanged (lock: ", result.GetProperty("summary").GetString())
        // a program next to no lock says nothing of a seal
        let alone = Path.Combine(Path.GetTempPath(), "quod-noseal-" + Guid.NewGuid().ToString "N" + ".quod")
        Assert.Equal(None, sealNote alone rules settings []))

let private stronger = rules.Replace("  ensures lo <= x <= hi ==> result == x\n", "  ensures lo <= x <= hi ==> result == x\n  ensures lo <= result && result <= hi\n")

[<Fact>]
let ``a stronger contract written in place is a proposal: proved to refine the sealed one, verified, and said`` () =
    sealed' [ "rules.quod", rules ] "rules.quod" (fun dir ->
        let path = Path.Combine(dir, "rules.quod")
        match checkIn dir "rules.quod" stronger with
        | Checked(typed, r) ->
            Assert.Empty(errorsOf r)
            let d = r.Diagnostics |> List.find (fun d -> d.Status = "sealed-proposal")
            Assert.Equal(Some "clamp", d.Fn)
            Assert.Equal(path, d.File)
            Assert.Contains("ensures #4 added: `lo <= result && result <= hi`", d.Message)
            Assert.Contains("quod seal --accept", d.Message)
            // the lemmas of the proof are neither counted nor generated
            Assert.Equal(0, r.Lemmas)
            Assert.DoesNotContain(typed.Fns, fun f -> f.Name.Contains "__sealed_")
            Assert.Equal(Some("1 sealed contract(s) unchanged, 1 proposal(s) awaiting a seal (clamp) (lock: " + Path.Combine(dir, "contracts.lock") + ")"),
                         sealNote path stronger settings r.Diagnostics)
        | other -> failwithf "%A" other)

[<Fact>]
let ``a proposal that weakens an ensures or asks more of the callers is refused, with the sealed clause and the values`` () =
    sealed' [ "rules.quod", rules ] "rules.quod" (fun dir ->
        match checkIn dir "rules.quod" (rules.Replace("  ensures x > hi ==> result == hi\n", "")) with
        | Checked(_, r) ->
            let d = errorsOf r |> List.find (fun d -> d.Property = Some "refinement of the sealed contract")
            Assert.Equal(Some "clamp", d.Fn)
            Assert.Contains("sealed ensures #2 (`x > hi ==> result == hi`) does not follow from the proposed contract", d.Message)
            Assert.Contains(d.Counterexample, fun (n, _) -> n = "result")
            Assert.DoesNotContain(r.Diagnostics, fun d -> d.Status = "sealed-proposal")
        | other -> failwithf "%A" other
        match checkIn dir "rules.quod" (rules.Replace("  requires lo <= hi\n", "  requires lo <= hi\n  requires hi < 1000\n")) with
        | Checked(_, r) ->
            Assert.Contains(errorsOf r, fun d -> d.Message.Contains "the proposed requires #2 does not follow from the sealed requires")
        | other -> failwithf "%A" other)

[<Fact>]
let ``a change of signature or of a definition the contract calls is no proposal: it is refused before the proofs`` () =
    sealed' [ "rules.quod", rules ] "rules.quod" (fun dir ->
        refused "the signature changed" (checkIn dir "rules.quod" (stronger.Replace("fn clamp(x: int, lo: int, hi: int) -> int", "fn clamp(x: int, lo: int, hi: int) -> i64")))
        let helper = rules.Replace("if lo < hi { lo } else { hi }", "if lo > hi { lo } else { hi }").Replace("  ensures result == floor_of(a, b)\n", "  ensures result == floor_of(a, b)\n  ensures result <= a\n")
        refused "the definition of `floor_of`, which the contract calls, changed" (checkIn dir "rules.quod" helper))

[<Fact>]
let ``a proposal in a module of the program is proved in that module`` () =
    let util = "fn double(x: int) -> int\n  ensures result == x * 2\n{\n  x * 2\n}\n"
    let main = "import util\n\nfn quad(x: int) -> int\n  ensures result == x * 4\n{\n  util.double(util.double(x))\n}\n"
    sealed' [ "util.quod", util; "main.quod", main ] "main.quod" (fun dir ->
        File.WriteAllText(Path.Combine(dir, "util.quod"), util.Replace("ensures result == x * 2", "ensures result == x * 2\n  ensures result - x == x"))
        match check (Path.Combine(dir, "main.quod")) main settings with
        | Checked(_, r) ->
            Assert.Empty(errorsOf r)
            let d = r.Diagnostics |> List.find (fun d -> d.Status = "sealed-proposal")
            Assert.Equal(Some "util.double", d.Fn)
            Assert.Equal(Path.Combine(dir, "util.quod"), d.File)
        | other -> failwithf "%A" other)

[<Fact>]
let ``a sealed contract that does not determine its result says that a stronger one is a proposal`` () =
    let loose = "fn half(x: nat) -> nat\n  ensures result <= x\n{\n  x / 2\n}\n"
    sealed' [ "half.quod", loose ] "half.quod" (fun dir ->
        match checkIn dir "half.quod" loose with
        | Checked(_, r) ->
            let d = errorsOf r |> List.find (fun d -> d.Kind = "completeness")
            Assert.Contains("This contract is sealed: a stronger one is written in its place, keeping the sealed clauses", d.Message)
        | other -> failwithf "%A" other
        // the same contract without a seal says nothing of it
        let alone = Path.Combine(Path.GetTempPath(), "quod-noseal-" + Guid.NewGuid().ToString "N" + ".quod")
        File.WriteAllText(alone, loose)
        try
            match check alone loose settings with
            | Checked(_, r) -> Assert.DoesNotContain(errorsOf r, fun d -> d.Message.Contains "This contract is sealed")
            | other -> failwithf "%A" other
        finally File.Delete alone)

[<Fact>]
let ``a module sealed alone is not refused when a program imports it, and the lock reads the same from both`` () =
    let main = "import rules\n\nfn safe(x: int) -> int\n  ensures result == rules.clamp(x, 0, 10)\n{\n  rules.clamp(x, 0, 10)\n}\n"
    sealed' [ "rules.quod", rules; "main.quod", main ] "rules.quod" (fun dir ->
        let lockPath = Path.Combine(dir, "contracts.lock")
        let alone = File.ReadAllText lockPath
        let path = Path.Combine(dir, "main.quod")
        match check path main settings with
        | Checked(_, r) ->
            Assert.Empty(errorsOf r)
            Assert.Equal(Some("2 sealed contract(s) unchanged (lock: " + lockPath + ")"), sealNote path main settings r.Diagnostics)
        | other -> failwithf "%A" other
        // sealed from the program that imports it: the entries of rules.quod are written as rules.quod writes them
        match Quod.Modules.load path main with
        | Ok loaded ->
            let entries, _ = Quod.Seal.seal lockPath [] loaded.Program loaded.Files path [] []
            let fromMain = Quod.Seal.render (entries |> List.filter (fun e -> e.File = "rules.quod"))
            Assert.Equal(alone, fromMain)
            Assert.DoesNotContain("rules.clamp", fromMain)
            Assert.DoesNotContain("rules.floor_of", fromMain)
        | Result.Error ds -> failwithf "%A" ds
        // a definition under a sealed contract of the module changed: refused, with the names the program gives
        File.WriteAllText(Path.Combine(dir, "rules.quod"), rules.Replace("if lo < hi { lo } else { hi }", "if lo <= hi { lo } else { hi }"))
        refused "sealed contract changed in 'rules.lowest': the definition of `floor_of`" (check path main settings))

[<Fact>]
let ``a proposal in an imported module that was sealed alone is read with the module's names`` () =
    let main = "import rules\n\nfn safe(x: int) -> int\n  ensures result == rules.lowest(x, 3)\n{\n  rules.lowest(x, 3)\n}\n"
    sealed' [ "rules.quod", rules; "main.quod", main ] "rules.quod" (fun dir ->
        File.WriteAllText(Path.Combine(dir, "rules.quod"), stronger)
        let path = Path.Combine(dir, "main.quod")
        match check path main settings with
        | Checked(_, r) ->
            Assert.Empty(errorsOf r)
            Assert.True(r.Diagnostics |> List.exists (fun d -> d.Status = "sealed-proposal" && d.Fn = Some "rules.clamp"))
        | other -> failwithf "%A" other)
