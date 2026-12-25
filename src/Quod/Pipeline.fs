/// The stages of `quod check` and `quod build`, without any output: shared by the command line
/// and the MCP server, which present the same results differently.
module Quod.Pipeline

open System
open System.IO
open Quod.Diagnostics

type Settings =
    { Z3: string option
      /// Seconds per proof obligation
      Timeout: int
      /// Seconds for the whole check (0: none)
      Budget: int
      /// A function without a contract is an error (--require-contracts)
      RequireContracts: bool
      SmtLog: string option
      /// Stops the check: z3 is killed, and check ends with Failure "cancelled" (quod mcp)
      Cancel: Threading.CancellationToken
      /// Told `done total what` as the check goes on (quod mcp: progress notifications)
      Progress: float -> int -> string -> unit
      /// The proofs were made on this very text by an earlier check (`quod run`, from its cache): parse and
      /// type-check again, but send nothing to z3 (it need not even be there).
      AlreadyProved: bool
      /// The lock of the sealed contracts (--lock); by default `contracts.lock` next to the program, if there is one
      LockFile: string option
      /// The folder of the proof cache: an imported module whose functions were all proved by an earlier check,
      /// and which has not changed since, nor any module it imports, is not proved again (None: no cache)
      ProofCache: string option
      /// Prove this function only (--function): the others are taken as proved, and the summary says so
      Only: string option }

let defaultSettings =
    { Z3 = None; Timeout = 10; Budget = 300; RequireContracts = false; SmtLog = None; Cancel = Threading.CancellationToken.None; Progress = fun _ _ _ -> ()
      AlreadyProved = false; LockFile = None; ProofCache = None; Only = None }

/// What checking a file gives.
type Outcome =
    /// Parsed and well-typed: the verification result (it may still have errors).
    | Checked of Typed.TProgram * Vcgen.VerifyResult
    /// A syntax error or type errors: nothing was proved.
    | Rejected of Diagnostic list
    /// Something outside the program: z3 missing, or z3 failing.
    | Failure of message: string * exitCode: int

/// Parse, type-check, prove and check completeness.
let check (file: string) (src: string) (s: Settings) : Outcome =
    try
        match Modules.load file src with
        | Result.Error ds -> Rejected ds
        | Ok loaded ->
        // the sealed contracts first: a contract that was changed is refused before anything is typed or proved
        let lockPath = Seal.lockPathOf s.LockFile file
        let sealedErrors, proposals =
            match lockPath with
            | Some lockPath -> Seal.examine lockPath (Seal.read lockPath) loaded.Program loaded.Files file
            | None -> [], []
        if not sealedErrors.IsEmpty then Rejected sealedErrors else
        // a proposal is checked with the program: its refinement lemmas are proved with the rest, then taken out
        let lemmas = proposals |> List.collect (fun p -> p.Lemmas)
        let lemmaNames = lemmas |> List.map (fun l -> l.Name) |> Set.ofList
        let loaded = if lemmas.IsEmpty then loaded else { loaded with Program = { loaded.Program with Fns = loaded.Program.Fns @ lemmas } }
        let sealedFns =
            match lockPath with
            | Some l -> Seal.sealedNames l (Seal.read l) loaded.Program loaded.Files file
            | None -> Set.empty
        let settle (ds: Diagnostic list) = match lockPath with Some l -> Seal.annotate sealedFns (Seal.settle l file proposals ds) | None -> ds
        let withoutLemmas (t: Typed.TProgram) = if lemmas.IsEmpty then t else { t with Fns = t.Fns |> List.filter (fun f -> not (lemmaNames.Contains f.Name)) }
        let inFiles = settle >> List.map (Modules.inFile loaded.Files)
        let typed, typeErrors = Typecheck.checkModules file loaded.Files loaded.Program
        let refused = if typeErrors.IsEmpty then ContractStyle.beforeProofs file typed @ Capabilities.check file typed else []
        // nothing was proved: no proposal is said to be
        let notProved = inFiles >> List.filter (fun d -> d.Status <> "sealed-proposal")
        if not typeErrors.IsEmpty then Rejected(notProved typeErrors)
        elif not refused.IsEmpty then Rejected(notProved refused)
        elif s.Only.IsSome && not (typed.Fns |> List.exists (fun f -> Some f.Name = s.Only)) then
            Failure("--function: the program has no function '" + s.Only.Value + "' (a function of an imported module is named with its module: lib.f)", 2)
        elif s.AlreadyProved then
            Checked(withoutLemmas typed, { Diagnostics = loaded.Warnings @ inFiles []; Proved = 0; Determined = 0; WithContract = 0; Lemmas = 0; NotAttempted = 0; FromCache = 0 })
        else
            match Smt.findZ3 s.Z3 with
            | None -> Failure("z3 not found; put it next to quod, set QUOD_Z3, or pass --z3 PATH", 2)
            | Some z3Path ->
                // flushed at each line: a log is read after a hang or a kill
                use logWriter = (match s.SmtLog with Some p -> new StreamWriter(p, AutoFlush = true) | None -> null)
                let log = if isNull logWriter then None else Some(logWriter :> TextWriter)
                use session = new Smt.Session(z3Path, s.Timeout * 1000, log, s.Cancel)
                // the functions written in an imported module (not the copies of its generics, made for the types of
                // the importer), and the modules whose proofs are in the cache
                let written = loaded.Program.Fns |> List.filter (fun f -> f.TypeParams.IsEmpty) |> List.map (fun f -> f.Name) |> Set.ofList
                let byModule =
                    typed.Fns
                    |> List.filter (fun f -> written.Contains f.Name)
                    |> List.choose (fun f -> match Modules.split f.Name with Some m, _ when loaded.Keys.ContainsKey m -> Some(m, f.Name) | _ -> None)
                    |> List.groupBy fst
                    |> List.map (fun (m, fs) -> m, List.map snd fs)
                let entry (dir: string) (m: string) =
                    let whole = String.Join("\u0000", [ quodVersion; string s.RequireContracts; loaded.Keys.[m] ])
                    Path.Combine(dir, m + "." + Convert.ToHexString(Security.Cryptography.SHA256.HashData(Text.Encoding.UTF8.GetBytes whole)).Substring(0, 32) + ".proved")
                let fromCache =
                    match s.ProofCache with
                    | None -> Map.empty
                    | Some dir ->
                        byModule
                        |> List.choose (fun (m, _) ->
                            try
                                match Int32.TryParse(File.ReadAllText(entry dir m).Trim()) with
                                | true, n -> Some(m, n)
                                | _ -> None
                            with _ -> None)
                        |> Map.ofList
                let cached = byModule |> List.filter (fun (m, _) -> fromCache.ContainsKey m) |> List.collect snd |> Set.ofList
                let omitted =
                    match s.Only with
                    | Some f -> typed.Fns |> List.map (fun g -> g.Name) |> List.filter (fun g -> g <> f) |> Set.ofList
                    | None -> Set.empty
                let fromCache = if s.Only.IsSome then Map.empty else fromCache
                let cached = if s.Only.IsSome then Set.empty else cached
                let verified, provedBy = Vcgen.verifyCached file typed session s.Budget s.RequireContracts s.Progress cached omitted
                let fromCacheTotal = fromCache |> Map.toSeq |> Seq.sumBy snd
                let verified = { verified with Proved = verified.Proved + fromCacheTotal; FromCache = fromCacheTotal }
                // one function proved is not a program proved: said in the report, as a warning
                let verified =
                    match s.Only with
                    | Some f ->
                        let fn = typed.Fns |> List.find (fun g -> g.Name = f)
                        let partial =
                            { File = file; Span = fn.Span; Kind = "proof"; Status = "partial"; Severity = Warning; Fn = Some f
                              Property = None; Counterexample = []; Reason = None; Evidence = None
                              Message = "only '" + f + "' was proved (--function): the " + string omitted.Count + " other function(s) were not, and their contracts were taken as true" }
                        { verified with Diagnostics = verified.Diagnostics @ [ partial ] }
                    | None -> verified
                // a module is remembered when all its functions were proved, with nothing to say about any of them;
                // the cache is only a speed-up: a file that cannot be written is left out
                match s.ProofCache with
                | Some dir when verified.NotAttempted = 0 && s.Only.IsNone ->
                    let spoken = verified.Diagnostics |> List.choose (fun d -> d.Fn) |> Set.ofList
                    for m, fs in byModule do
                        if not (fromCache.ContainsKey m) && fs |> List.forall (fun f -> not (spoken.Contains f)) then
                            try
                                Directory.CreateDirectory dir |> ignore
                                for old in Directory.GetFiles(dir, m + ".*.proved") do
                                    File.Delete old
                                File.WriteAllText(entry dir m, string (fs |> List.sumBy (fun f -> defaultArg (provedBy.TryFind f) 0)) + "\n")
                            with _ -> ()
                | _ -> ()
                // with --function, what is said of the contracts is said of that function only
                let ofOnly (ds: Diagnostic list) =
                    match s.Only with
                    | None -> ds
                    | Some f ->
                        ds |> List.filter (fun d ->
                            d.Fn = Some f
                            || (d.Kind = "review" && d.Property |> Option.exists (fun p ->
                                    p.StartsWith ContractStyle.reviewProperty
                                    && p.Substring(ContractStyle.reviewProperty.Length).Split(", ") |> Array.contains f)))
                let found = verified.Diagnostics @ ofOnly (ContractStyle.diagnostics file typed @ ContractStyle.byLemmas file typed)
                let found = if s.RequireContracts then ContractStyle.required file typed found else found
                // a generic nothing uses was neither type-checked nor proved: "verified" says nothing of it
                let unused =
                    loaded.Program.Fns
                    |> List.filter (fun f -> not f.TypeParams.IsEmpty && not (typed.Fns |> List.exists (fun g -> g.Name.StartsWith(f.Name + "__"))))
                    // the standard library offers more than a program uses
                    |> List.filter (fun f ->
                        match Modules.split f.Name with
                        | Some m, _ -> not (loaded.Files.[m].StartsWith "stdlib/")
                        | None, _ -> true)
                    |> List.map (fun f ->
                        { File = file; Span = f.Span; Kind = "contract"; Status = "unused-generic"; Severity = Warning; Fn = Some f.Name
                          Property = None; Counterexample = []; Reason = None; Evidence = None
                          Message = "'" + f.Name + "' is generic and not used: it was neither type-checked nor proved. A generic is checked for the types it is used with" })
                Checked(withoutLemmas typed,
                        { verified with
                            Diagnostics = loaded.Warnings @ List.map (Modules.inFile loaded.Files) unused @ inFiles (found @ ofOnly (ContractStyle.review file typed))
                            Lemmas = verified.Lemmas - lemmas.Length })
    with
    | QuodError d -> Rejected(Parser.syntaxDiagnostics file src d)
    | Smt.SmtFailure message -> Failure("internal error while talking to z3: " + message, 3)
    | :? IOException as e -> Failure("internal error while talking to z3: " + e.Message, 3)
    | :? ObjectDisposedException as e -> Failure("internal error while talking to z3: " + e.Message, 3)

/// The proofs of the imported modules are remembered in `.quod-cache/proofs` (Settings.ProofCache) by the command
/// line (unless --reverify) and the MCP server; the folder keeps itself out of version control.
let proofCacheOf (file: string) =
    let dir = Path.Combine(Path.GetDirectoryName(Path.GetFullPath file), ".quod-cache")
    try
        Directory.CreateDirectory dir |> ignore
        let ignore' = Path.Combine(dir, ".gitignore")
        if not (File.Exists ignore') then File.WriteAllText(ignore', "*\n")
    with _ -> ()
    Path.Combine(dir, "proofs")

/// What a verdict depends on, as a hash: the version of quod (z3 comes with it), the text of the program and of
/// every module of the user it imports (the standard library is in the binary), and `--require-contracts`.
/// None when the program does not load. The time limits are left out: a verdict "verified" holds whatever they were.
let verdictKey (file: string) (src: string) (s: Settings) : string option =
    match (try Modules.load file src with _ -> Result.Error []) with
    | Ok loaded ->
        try
            let modules = [ for KeyValue(name, path) in loaded.Files do if not (path.StartsWith "stdlib/") then yield name + "\n" + File.ReadAllText path ]
            let text = String.Join("\u0000", [ quodVersion; string s.RequireContracts; src ] @ modules)
            Some(Convert.ToHexString(Security.Cryptography.SHA256.HashData(Text.Encoding.UTF8.GetBytes text)))
        with :? IOException -> None
    | _ -> None

/// What the summary says of the seal, when a lock applies to the program: how many sealed contracts are unchanged,
/// the proposals that are proved and wait for a seal, and where the lock is. A seal that holds is said, or an agent
/// cannot tell a sealed program from a lock that was not found.
let sealNote (file: string) (src: string) (s: Settings) (ds: Diagnostic list) : string option =
    match Seal.lockPathOf s.LockFile file with
    | None -> None
    | Some lockPath ->
        match (try Modules.load file src with _ -> Result.Error []) with
        | Ok loaded ->
            let unchanged, total = Seal.sealedState lockPath (Seal.read lockPath) loaded.Program loaded.Files file
            let proposals = ds |> List.filter (fun d -> d.Status = "sealed-proposal") |> List.choose (fun d -> d.Fn) |> List.distinct
            if total = 0 then Some("no sealed contract for this program in " + lockPath)
            else
                Some(string unchanged + " sealed contract(s) unchanged"
                     + (if proposals.IsEmpty then "" else ", " + string proposals.Length + " proposal(s) awaiting a seal (" + String.Join(", ", proposals) + ")")
                     + " (lock: " + lockPath + ")")
        | _ -> None

/// The summary line followed by what it says of the seal, if a lock applies.
let withSealNote (file: string) (src: string) (s: Settings) (ds: Diagnostic list) (line: string) =
    match sealNote file src s ds with
    | Some note -> line + "; " + note
    | None -> line

let errorsOf (r: Vcgen.VerifyResult) = r.Diagnostics |> List.filter (fun d -> d.Severity = Error)

let rec summary (r: Vcgen.VerifyResult) =
    let errors = errorsOf r
    let proofErrors = errors |> List.filter (fun d -> d.Kind = "proof" && d.Status <> "not-attempted" && d.Status <> "inconclusive") |> List.length
    // not refuted, not proved either: a time limit, or what the solver could not decide
    let unproved = errors |> List.filter (fun d -> d.Kind = "proof" && d.Status = "inconclusive") |> List.length
    let underspecified = errors |> List.filter (fun d -> d.Kind = "completeness" && d.Status <> "loose-accepts-all") |> List.length
    let looseAll = errors |> List.filter (fun d -> d.Status = "loose-accepts-all") |> List.length
    string r.Proved + " proof obligation(s) proved"
    + (if r.FromCache > 0 then " (" + string r.FromCache + " of them by an earlier check, in imported modules that have not changed)" else "")
    + (if proofErrors > 0 then ", " + string proofErrors + " failed" else "")
    + (if unproved > 0 then ", " + string unproved + " not proved (inconclusive: no counterexample either)" else "")
    + (if r.NotAttempted > 0 then ", " + string r.NotAttempted + " not attempted (time budget used up)" else "")
    + "; " + string r.Determined + " of " + string r.WithContract + " contract(s) determine their result"
    + (if underspecified > 0 then ", " + string underspecified + " underspecified" else "")
    + (if looseAll > 0 then ", " + string looseAll + " with a 'loose' that accepts every result" else "")
    + styleSummary r
    + (if r.Lemmas > 0 then "; " + string r.Lemmas + " lemma(s)" else "")
    + (match r.Diagnostics |> List.tryFind (fun d -> d.Status = "partial") with Some d -> "; only " + defaultArg d.Fn "" + " was proved (--function)" | None -> "")
    + reviewSummary r

/// "; loose: binary_search; to review with the contracts: sum (prefix_sums, range_sum)": what
/// the proofs cannot vouch for, a reviewer reads.
and private reviewSummary (r: Vcgen.VerifyResult) =
    // what each loose accepts: "binary_search (xs = [0, 0]: 0 or 1)"
    let freedom (fn: string) =
        match r.Diagnostics |> List.tryFind (fun d -> d.Kind = "loose" && d.Status = "witness" && d.Fn = Some fn) with
        | None -> fn
        | Some w ->
            let value key = w.Counterexample |> List.find (fun (k, _) -> k = key) |> snd
            let inputs = w.Counterexample |> List.filter (fun (k, _) -> k <> "result_a" && k <> "result_b")
            fn + " (" + String.Join(", ", inputs |> List.map (fun (k, x) -> k + " = " + x)) + (if inputs.IsEmpty then "" else ": ")
            + value "result_a" + " or " + value "result_b" + ")"
    let loose = r.Diagnostics |> List.filter (fun d -> d.Kind = "loose" && d.Status = "declared") |> List.choose (fun d -> d.Fn) |> List.map freedom
    // what the program relies on: a definition of the standard library is listed for the program's functions that use it,
    // not for the library's own (the library comes with the binary, its warnings are not shown either)
    let models =
        r.Diagnostics
        |> List.filter (fun d -> d.Kind = "review")
        |> List.choose (fun d ->
            let users = d.Property.Value.Substring(ContractStyle.reviewProperty.Length).Split(", ") |> Array.filter (fun u -> not (Modules.isStandard u))
            if Modules.isStandard d.Fn.Value && users.Length = 0 then None
            elif Modules.isStandard d.Fn.Value then Some(d.Fn.Value + " (" + String.Join(", ", users) + ")")
            else Some(d.Fn.Value + " (" + d.Property.Value.Substring(ContractStyle.reviewProperty.Length) + ")"))
    (if loose.IsEmpty then "" else "; loose: " + String.Join(", ", loose))
    + (if models.IsEmpty then "" else "; to review with the contracts: " + String.Join(", ", models))

/// "; contracts: 2 by properties, 1 by a model, 1 restating the body, 1 missing" (the styles present).
and private styleSummary (r: Vcgen.VerifyResult) =
    // the program's contracts: those of the standard library are not shown, and are not counted
    let count status = r.Diagnostics |> List.filter (fun d -> d.Kind = "contract" && d.Status = status && not (d.Fn |> Option.exists Modules.isStandard)) |> List.length
    let parts =
        [ count "properties", " by properties"; count "model", " by a model"; count "restated", " restating the body"
          count "none", " missing (no ensures)"; count "by-lemmas", " promised by lemmas only"; count "lemma-as-function", " lemma written as a function"
          count "pinned-input", " input fixed by its requires"
          count "returns-argument", " already guaranteed by its requires" ]
        |> List.filter (fun (n, _) -> n > 0)
        |> List.map (fun (n, text) -> string n + text)
    if parts.IsEmpty then "" else "; contracts: " + String.Join(", ", parts)

type Target =
    /// With all the requires checked at the public boundary (--check-requires all)?
    | Python of allRequires: bool
    | CSharp of CodegenCSharp.Options
    /// With Quod's int exact at any size (--int big)?
    | Rust of bigIntegers: bool

/// The target named on the command line or in a tool call.
let targetOf (name: string) (ns: string option) (allRequires: bool) (csharpVersion: string option) (bigIntegers: bool) : Result<Target, string> =
    match name with
    | "python" -> Ok(Python allRequires)
    | "csharp" ->
        // the C# version: the newest one the generator knows unless it is told (--csharp-version 7.3 for .NET Framework)
        match csharpVersion with
        | None -> Ok(CSharp { CodegenCSharp.defaultOptions with Namespace = defaultArg ns CodegenCSharp.defaultOptions.Namespace; CheckAllRequires = allRequires; BigIntegers = bigIntegers })
        | Some v ->
            match CodegenCSharp.parseLangVersion v with
            | Result.Error why -> Result.Error why
            | Ok lang -> Ok(CSharp { Namespace = defaultArg ns CodegenCSharp.defaultOptions.Namespace; CheckAllRequires = allRequires; LangVersion = lang; BigIntegers = bigIntegers })
    | "rust" -> Ok(Rust bigIntegers)
    | t -> Result.Error("unknown target '" + t + "' (python, csharp or rust)")

/// The code of a file and of the modules it imports (by name), and the functions not fully proved.
type Generated =
    { Code: string
      Imported: (string * string) list
      Unproved: Set<string> }

/// The file a module is written to, next to the one of the root.
let outputOf (target: Target) (file: string) =
    match target with
    | Python _ -> Path.GetFileNameWithoutExtension file + ".py"
    | CSharp _ -> CodegenCSharp.outputFile file
    | Rust _ -> CodegenRust.outputFile file

/// What `build` does with a checked program: the generated code, with the functions whose
/// contracts are checked at run time (--runtime-checks), or why it is not built.
let generate (target: Target) (file: string) (typed: Typed.TProgram) (r: Vcgen.VerifyResult) (runtimeChecks: bool) : Result<Generated, string> =
    let errors = errorsOf r
    let unproved = errors |> List.filter (fun d -> d.Kind = "proof") |> List.choose (fun d -> d.Fn) |> Set.ofList |> ContractStyle.dependents typed
    if errors |> List.exists (fun d -> d.Kind = "contract") then
        Result.Error "not built: --require-contracts refuses a contract, as said above"
    elif errors |> List.exists (fun d -> d.Kind = "completeness") then
        Result.Error "not built: an underspecified contract cannot be compiled (fix it, or declare the freedom with 'loose')"
    elif not unproved.IsEmpty && not runtimeChecks then
        Result.Error("not built: " + summary r + ". Fix the proofs, or build with --runtime-checks")
    else
        let shortNames (m: string option) =
            unproved |> Set.filter (fun f -> fst (Modules.split f) = m) |> Set.map (fun f -> snd (Modules.split f))
        let one (m: string option) (source: string) =
            let view = Codegen.moduleView m typed
            // a private helper that only contracts call is not in the code (unless contracts are checked as it runs)
            // the C# holds the checks of every requires, under QUOD_CHECK_REQUIRES when they are not asked for
            let withRequires = match target with Python allRequires -> allRequires | CSharp _ -> true | Rust _ -> false
            let view = if unproved.IsEmpty then Codegen.withoutContractOnlyHelpers withRequires view else view
            match target, m with
            // the console is not generated from its Quod text: in the code it writes to a stream
            | Python _, Some "console" -> Ok Capabilities.pythonRuntime
            | CSharp options, Some "console" -> Ok(CodegenCSharp.modernize options.LangVersion (Capabilities.csharpRuntime options.Namespace))
            | Python _, Some "files" -> Ok Capabilities.pythonFilesRuntime
            | CSharp options, Some "files" -> Ok(CodegenCSharp.modernize options.LangVersion (Capabilities.csharpFilesRuntime options.Namespace))
            | Python _, Some "clock" -> Ok Capabilities.pythonClockRuntime
            | CSharp options, Some "clock" -> Ok(CodegenCSharp.modernize options.LangVersion (Capabilities.csharpClockRuntime options.Namespace))
            | Python _, Some "rand" -> Ok Capabilities.pythonRandRuntime
            | CSharp options, Some "rand" -> Ok(CodegenCSharp.modernize options.LangVersion (Capabilities.csharpRandRuntime options.Namespace))
            | Python _, Some "net" -> Ok Capabilities.pythonNetRuntime
            | CSharp options, Some "net" -> Ok(CodegenCSharp.modernize options.LangVersion (Capabilities.csharpNetRuntime options.Namespace))
            | Python _, Some "process" -> Ok Capabilities.pythonProcessRuntime
            | CSharp options, Some "process" -> Ok(CodegenCSharp.modernize options.LangVersion (Capabilities.csharpProcessRuntime options.Namespace))
            // hash: the target computes sha256 (stdlib/hash.quod is its definition)
            | Python _, Some "hash" -> Ok Capabilities.pythonHashRuntime
            | CSharp options, Some "hash" -> Ok(CodegenCSharp.modernize options.LangVersion (Capabilities.csharpHashRuntime options.Namespace))
            | Python allRequires, _ -> Ok(CodegenPython.generateWith source view (shortNames m) allRequires)
            | CSharp options, _ -> CodegenCSharp.generateIn source view typed (shortNames m) options
            // as in Python and C#, a capability is written by hand: in the code it is the host's
            | Rust bigIntegers, Some("console" | "files" | "clock" | "rand" | "net" | "process" | "hash" as cap) ->
                CodegenRust.capabilityModule source view cap (Path.GetFileNameWithoutExtension file) bigIntegers
            | Rust bigIntegers, _ -> CodegenRust.generateIn source view typed (shortNames m) m (Path.GetFileNameWithoutExtension file) bigIntegers
        // a copy of a generic of another module may hold a type of this file (review of 0.3)
        (match target with
         | CSharp _ -> CodegenCSharp.setRootClass file typed
         | _ -> ())
        use _reset = { new IDisposable with member _.Dispose() = CodegenCSharp.clearRootClass () }
        // two modules that would be one file: the second would overwrite the first (review of 0.3.2)
        let collision =
            match target with
            | CSharp _ -> CodegenCSharp.collision file typed
            | Python _ | Rust _ ->
                (IO.Path.GetFileNameWithoutExtension file) :: Codegen.importedModules typed
                |> List.groupBy (fun m -> m.ToLowerInvariant())
                |> List.tryFind (fun (_, g) -> g.Length > 1)
                |> Option.map (fun (_, g) -> "not built: " + (g |> List.map (fun m -> "'" + m + "'") |> String.concat " and ") + " would be one file where case is ignored (Windows, macOS): rename one")
        match collision with
        | Some why -> Result.Error why
        | None ->
            one None file
            |> Result.bind (fun code ->
                let imported =
                    Codegen.importedModules typed
                    |> List.map (fun m -> m, one (Some m) (m + ".quod"))
                match imported |> List.tryPick (fun (_, r) -> match r with Result.Error why -> Some why | Ok _ -> None) with
                | Some why -> Result.Error why
                | None ->
                    let others = imported |> List.map (fun (m, r) -> m, (match r with Ok c -> c | Result.Error _ -> ""))
                    Ok { Code = code; Imported = others; Unproved = unproved })
