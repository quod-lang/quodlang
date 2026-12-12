/// The `quod` command line: `parse`, `check` (types, proofs, completeness), `build`, `mcp`.
module Quod.Program

open System
open System.IO
open Quod.Diagnostics

let private usage =
    "usage: quod <command> FILE [options]\n"
    + "  parse   read FILE, report the first syntax error, or print the program back\n"
    + "  check   type-check FILE, prove its contracts, check that they are complete (--function NAME: prove that one\n"
    + "          function only, the others taken as proved)\n"
    + "  build   check FILE, then generate code (only for a verified program)\n"
    + "  seal    record the contracts of FILE in contracts.lock (a person runs it): check, build, run and mcp then refuse\n"
    + "          a program whose sealed contract changed (--fn NAME to seal those only, --remove NAME, --lock FILE,\n"
    + "          --accept to seal only the proposals that check proves: stronger contracts written in place of sealed ones)\n"
    + "  run     check FILE, then run its main(c: console.Console) and print what it writes (--function NAME for another);\n"
    + "          quod run FILE -- ARGS gives ARGS to a main that takes args: seq<string> first, and an int that main\n"
    + "          returns last is the exit code\n"
    + "  mcp     serve check, build, run and the language reference to an AI agent (MCP, stdio)\n"
    + "  contract FILE CASES --function NAME   evaluate a contract on the arguments and results of a JSON file\n"
    + "  reference [SECTION]   print the language reference (all there is to know to write Quod),\n"
    + "          or one section of it, e.g. quod reference \"Hints and lemmas\"\n"
    + "options:\n"
    + "  --json              diagnostics as JSON\n"
    + "  --z3 PATH           the z3 executable (default: next to quod, $QUOD_Z3, then PATH)\n"
    + "  --timeout SECONDS   limit per proof obligation, in solver operations: 4000 per ms (default 10)\n"
    + "  --budget SECONDS    time limit of the whole check (default 300, 60 for mcp, 0 for none): the obligations\n"
    + "                      left when it is used up are reported as not attempted\n"
    + "  --require-contracts a function without a contract, or a 'loose' that accepts every result, is an\n"
    + "                      error (check, build, mcp); expression functions that another function calls\n"
    + "                      are explained by their definition\n"
    + "  --smt-log FILE      write every command sent to z3 to FILE\n"
    + "  --target TARGET     code generation target (build): python (default), csharp or rust\n"
    + "  --namespace NAME    namespace of the generated C# (default Quod.Generated)\n"
    + "  --csharp-version V  the C# the generated code is written in: 7.3 (.NET Framework 4.7.2), 8 ... 14, or latest\n"
    + "                      (default: latest, the newest the generator knows)\n"
    + "  --int big           Quod's int exact at any size in the generated code (a BigInteger in C#, an Int of its own in Rust); --int 64,\n"
    + "                      the default, is a checked 64-bit integer whose overflow throws (Python's are exact)\n"
    + "  --skip-proofs       build without proving (a development aid, e.g. to regenerate code whose modules
"
    + "                      were checked one by one): the output says it was not proved, nothing is cached
"
    + "  --check-requires all  also check the quantified requires when a public function is called\n"
    + "  -o DIR              output directory (build; default: next to FILE)\n"
    + "  --output-file FILE  the generated file itself (build), instead of -o\n"
    + "  --format msbuild    diagnostics as MSBuild reads them, each with a code QUOD0001...\n"
    + "  --reverify          run: prove the program again (by default, a program that `quod check` or `quod run`\n"
    + "                      verified, and that has not changed since, is run without a new proof); check, build, run: prove\n"
    + "                      again the imported modules too (by default, those proved earlier and unchanged are not)\n"
    + "  --allow-host HOST   run: a host that the program may send HTTP requests to (repeat for several): none by default\n"
    + "  --allow-program NAME=PATH  run: a program that it may run by NAME (repeat for several): none by default\n"
    + "  --header HOST LINE  run: a header added to every request to HOST, which the program never sees: \"Authorization: Bearer ${TOKEN}\"\n"
    + "                      (${NAME} is read from the environment: no secret on the command line; HOST must be allowed; https only, or to a server of this machine)\n"
    + "  --lock FILE         the lock of the sealed contracts (default: contracts.lock next to the program, if there is one)\n"
    + "  --files DIR        the directory a program run by `quod run` reads and writes (a main that takes a Files)\n"
    + "  --runtime-checks    build even if some proofs fail: their contracts become run-time\n"
    + "                      assertions (an underspecified contract still blocks the build)"

type private Options =
    { Json: bool
      Settings: Pipeline.Settings
      Target: string
      Namespace: string option
      AllRequires: bool
      OutDir: string option
      OutputFile: string option
      Function: string option
      BuildFormat: bool
      RuntimeChecks: bool
      /// --budget was given (quod mcp has its own default otherwise)
      BudgetGiven: bool
      /// the directory a program run by `quod run` reads and writes (--files)
      FilesDir: string option
      /// --reverify: `quod run` proves the program again even if an earlier check already did, and every check proves its imported modules again
      Reverify: bool
      /// --csharp-version: the C# the generated code is written in (the newest one the generator knows by default)
      CSharpVersion: string option
      /// --int big: Quod's int exact at any size in the generated code, instead of a checked 64-bit integer
      BigIntegers: bool
      /// build without proving (--skip-proofs)
      SkipProofs: bool
      /// --allow-host: the hosts a program run by `quod run` may contact (none by default)
      AllowHosts: string list
      /// --allow-program NAME=PATH: the programs a program run by `quod run` may run, by name (none by default)
      AllowPrograms: (string * string) list
      /// --header HOST LINE: a header that is added to every request to that host, its ${VARIABLES} read from the environment
      HostHeaders: (string * string) list
      /// quod seal --fn NAME (repeated): the functions to seal, instead of every public one with an ensures
      SealFns: string list
      /// quod seal --remove NAME (repeated): the functions to take out of the lock
      SealRemove: string list
      /// quod seal --accept: seal the proposals that the check proves, and nothing else
      SealAccept: bool
      /// quod run FILE -- ARGS: what follows `--`, given to a main that takes `args: seq<string>`
      ProgramArgs: string list }

let private parseOptions (args: string list) : Options * string list =
    let rec go (o: Options) (rest: string list) (positional: string list) =
        let s = o.Settings
        match rest with
        | "--json" :: tl -> go { o with Json = true } tl positional
        | "--z3" :: p :: tl -> go { o with Settings = { s with Z3 = Some p } } tl positional
        | "--timeout" :: n :: tl -> go { o with Settings = { s with Timeout = int n } } tl positional
        | "--budget" :: n :: tl -> go { o with Settings = { s with Budget = int n }; BudgetGiven = true } tl positional
        | "--require-contracts" :: tl -> go { o with Settings = { s with RequireContracts = true } } tl positional
        | "--smt-log" :: p :: tl -> go { o with Settings = { s with SmtLog = Some p } } tl positional
        | "--target" :: t :: tl -> go { o with Target = t } tl positional
        | "--namespace" :: n :: tl -> go { o with Namespace = Some n } tl positional
        | "--check-requires" :: "all" :: tl -> go { o with AllRequires = true } tl positional
        | "-o" :: d :: tl -> go { o with OutDir = Some d } tl positional
        | "--output-file" :: f :: tl -> go { o with OutputFile = Some f } tl positional
        | "--function" :: f :: tl -> go { o with Function = Some f } tl positional
        | "--reverify" :: tl -> go { o with Reverify = true } tl positional
        | "--csharp-version" :: v :: tl -> go { o with CSharpVersion = Some v } tl positional
        | "--int" :: "big" :: tl -> go { o with BigIntegers = true } tl positional
        | "--skip-proofs" :: tl -> go { o with SkipProofs = true; Settings = { o.Settings with AlreadyProved = true } } tl positional
        | "--int" :: "64" :: tl -> go { o with BigIntegers = false } tl positional
        | "--lock" :: p :: tl -> go { o with Settings = { s with LockFile = Some p } } tl positional
        | "--fn" :: n :: tl -> go { o with SealFns = o.SealFns @ [ n ] } tl positional
        | "--accept" :: tl -> go { o with SealAccept = true } tl positional
        | "--remove" :: n :: tl -> go { o with SealRemove = o.SealRemove @ [ n ] } tl positional
        | "--header" :: h :: line :: tl -> go { o with HostHeaders = o.HostHeaders @ [ h.ToLowerInvariant(), line ] } tl positional
        | "--allow-host" :: h :: tl -> go { o with AllowHosts = o.AllowHosts @ [ h.ToLowerInvariant() ] } tl positional
        | "--allow-program" :: np :: tl when np.IndexOf '=' > 0 ->
            let k = np.IndexOf '='
            go { o with AllowPrograms = o.AllowPrograms @ [ np.Substring(0, k), np.Substring(k + 1) ] } tl positional
        | "--files" :: d :: tl -> go { o with FilesDir = Some d } tl positional
        | "--format" :: "msbuild" :: tl -> go { o with BuildFormat = true } tl positional
        | "--runtime-checks" :: tl -> go { o with RuntimeChecks = true } tl positional
        // the rest is the program's (quod run FILE -- ARGS)
        | "--" :: tl -> { o with ProgramArgs = tl }, positional
        | x :: tl -> go o tl (positional @ [ x ])
        | [] -> o, positional
    go { Json = false; Settings = Pipeline.defaultSettings; Target = "python"; Namespace = None; AllRequires = false; OutDir = None; OutputFile = None; Function = None; BuildFormat = false; RuntimeChecks = false; BudgetGiven = false; FilesDir = None; Reverify = false; CSharpVersion = None; BigIntegers = false; SkipProofs = false; AllowHosts = []; AllowPrograms = []; HostHeaders = []; SealFns = []; SealRemove = []; SealAccept = false; ProgramArgs = [] } args []

let private report (o: Options) (ds: Diagnostic list) =
    let ds = shown ds
    if o.Json then Console.WriteLine(toJson ds)
    else for d in ds do if d.Severity <> Info then Console.Error.WriteLine((if o.BuildFormat then toBuildText else toText) d) // notes: in the summary

let private withFile (file: string) (action: string -> int) =
    if File.Exists file then action (File.ReadAllText file)
    else
        Console.Error.WriteLine("error: " + file + " not found")
        2

let private parseCommand (file: string) (o: Options) =
    withFile file (fun src ->
        try
            let program = Parser.parseProgram file src
            if o.Json then report o [] else Console.Write(Printer.programText program)
            0
        with QuodError d ->
            report o (Parser.syntaxDiagnostics file src d)
            1)

/// A program that was verified is remembered next to it, in `.quod-cache/NAME.verified`, as a hash of what the
/// verdict depends on (Pipeline.verdictKey): `quod run` then starts at once, where proving can take minutes.
/// The cache is only a speed-up: any doubt (no file, other hash, unwritable directory) means proving again.
let private cacheFile (file: string) =
    Path.Combine(Path.GetDirectoryName(Path.GetFullPath file), ".quod-cache", Path.GetFileName file + ".verified")

let private isCached (file: string) (key: string) =
    try File.Exists(cacheFile file) && File.ReadAllText(cacheFile file).Trim() = key
    with _ -> false

let private remember (file: string) (key: string) =
    try
        let path = cacheFile file
        let dir = Path.GetDirectoryName path
        Directory.CreateDirectory dir |> ignore
        // the folder keeps itself out of version control
        let ignore' = Path.Combine(dir, ".gitignore")
        if not (File.Exists ignore') then File.WriteAllText(ignore', "*\n")
        File.WriteAllText(path, key + "\n")
    with _ -> ()

/// Check, and report the diagnostics. Ok with the typed program and the verification result,
/// or Error with the exit code once everything has been reported.
let private verifyFile (file: string) (src: string) (o: Options) : Result<Typed.TProgram * Vcgen.VerifyResult, int> =
    let o = if o.Reverify then o else { o with Settings = { o.Settings with ProofCache = Some(Pipeline.proofCacheOf file) } }
    match Pipeline.check file src o.Settings with
    | Pipeline.Checked(typed, result) ->
        report o result.Diagnostics
        // really proved, with nothing left out: worth remembering
        if not o.Settings.AlreadyProved && o.Settings.Only.IsNone && (Pipeline.errorsOf result).IsEmpty && result.NotAttempted = 0 then
            Pipeline.verdictKey file src o.Settings |> Option.iter (remember file)
        Ok(typed, result)
    | Pipeline.Rejected ds ->
        report o ds
        Result.Error 1
    | Pipeline.Failure(message, code) ->
        Console.Error.WriteLine("error: " + message)
        Result.Error code

let private checkCommand (file: string) (o: Options) =
    // --function: prove that function only
    let o = match o.Function with Some f -> { o with Settings = { o.Settings with Only = Some f } } | None -> o
    withFile file (fun src ->
        match verifyFile file src o with
        | Result.Error code -> code
        | Ok(_, result) ->
            let errors = Pipeline.errorsOf result
            if not o.Json then
                let line = Pipeline.withSealNote file src o.Settings result.Diagnostics ((if errors.IsEmpty then "verified: " else "rejected: ") + Pipeline.summary result)
                if errors.IsEmpty then Console.WriteLine line else Console.Error.WriteLine line
            if errors.IsEmpty then 0 else 1) // an inconclusive completeness verdict is a warning only

let private buildCommand (file: string) (o: Options) =
    match Pipeline.targetOf o.Target o.Namespace o.AllRequires o.CSharpVersion o.BigIntegers with
    | Result.Error why ->
        Console.Error.WriteLine("error: " + why)
        2
    | Ok target ->
        withFile file (fun src ->
            match verifyFile file src o with
            | Result.Error code -> code
            | Ok(typed, result) ->
                match Pipeline.generate target file typed result o.RuntimeChecks with
                | Result.Error why ->
                    Console.Error.WriteLine why
                    1
                | Ok generated ->
                    let code, unproved = generated.Code, generated.Unproved
                    let dir = defaultArg o.OutDir (Path.GetDirectoryName(Path.GetFullPath file))
                    Directory.CreateDirectory dir |> ignore
                    let written = defaultArg o.OutputFile (Path.Combine(dir, Pipeline.outputOf target file))
                    let writtenDir = Path.GetDirectoryName(Path.GetFullPath written)
                    Directory.CreateDirectory writtenDir |> ignore
                    File.WriteAllText(written, code)
                    // the imported modules go next to it: Python finds them there, and C# compiles them
                    // with --output-file (Quod.Build), the names of the caller's convention: `name.g.cs`
                    for m, text in generated.Imported do
                        let name = if o.OutputFile.IsSome then m + ".g.cs" else Pipeline.outputOf target (m + ".quod")
                        File.WriteAllText(Path.Combine(writtenDir, name), text)
                    if not o.Json then
                        if o.SkipProofs then
                            Console.WriteLine("built " + written + " WITHOUT PROOFS (--skip-proofs): nothing was proved this time")
                        else Console.WriteLine("built " + written + " (" + Pipeline.summary result + ")")
                        // the one runtime that is not std: an HTTP client over TLS
                        match target with
                        | Pipeline.Rust _ when generated.Imported |> List.exists (fun (m, _) -> m = "net") ->
                            Console.WriteLine("note: net.rs needs, in the Cargo.toml of the crate: ureq = \"2\" (https through rustls)")
                        | _ -> ()
                        if not unproved.IsEmpty then
                            Console.Error.WriteLine(
                                "warning: not fully proved, contracts checked at run time in: " + String.Join(", ", unproved))
                    0)

/// The text of a string value of the evaluator.
let private stringOfValue (v: Eval.Value) =
    match v with
    | Eval.VSeq cs -> String.Join("", cs |> List.map (function Eval.VChar c -> Char.ConvertFromUtf32 c | _ -> ""))
    | _ -> ""

let private valueOfString (s: string) = Eval.VSeq [ for r in s.EnumerateRunes() -> Eval.VChar r.Value ]

/// A path of the model is a relative path with no `..`: the files a program names stay under the directory.
let private safeRelative (path: string) =
    path <> "" && not (Path.IsPathRooted path) && not (path.Split([| '/'; '\\' |]) |> Array.exists (fun part -> part = ".." || part = "."))

/// The files under a directory, by path with `/`: the disk a program starts from (at most 1000 files, 1 MB each, UTF-8).
let private loadDisk (dir: string) : Result<(string * string) list, string> =
    let root = Path.GetFullPath dir
    let all = Directory.GetFiles(root, "*", SearchOption.AllDirectories)
    if all.Length > 1000 then Result.Error("more than 1000 files under " + dir + ": give a smaller directory to --files")
    else
        let utf8 = Text.UTF8Encoding(false, true)
        let rows =
            [ for f in all ->
                  let rel = Path.GetRelativePath(root, f).Replace('\\', '/')
                  let info = FileInfo f
                  if info.Length > 1000000L then Result.Error(rel + " is larger than 1 MB")
                  else
                      try Ok(rel, utf8.GetString(File.ReadAllBytes f))
                      with _ -> Result.Error(rel + " is not UTF-8 text") ]
        match rows |> List.tryPick (function Result.Error e -> Some e | _ -> None) with
        | Some e -> Result.Error("cannot start from " + dir + ": " + e + " (put the files the program needs in a directory of their own)")
        | None -> Ok(rows |> List.choose (function Ok x -> Some x | _ -> None))

/// `quod seal FILE`: record the contracts of the program in `contracts.lock` (next to it, or the one of --lock). A person runs it;
/// the MCP server has no such tool. `--fn NAME` seals those functions instead of every public one with an ensures, `--remove NAME` takes one out.
let private sealCommand (file: string) (o: Options) =
    withFile file (fun src ->
        match Modules.load file src with
        | Result.Error ds ->
            report o ds
            1
        | Ok loaded ->
            let lockPath =
                match Seal.lockPathOf o.Settings.LockFile file with
                | Some p -> p
                | None -> Path.Combine(Path.GetDirectoryName(Path.GetFullPath file), Seal.lockName)
            let existing = Seal.read lockPath
            // --accept: the check proves the proposals (and the rest of the program); only those are sealed
            let accepted =
                if not o.SealAccept then Ok o.SealFns
                else
                    match Pipeline.check file src { o.Settings with LockFile = Some lockPath } with
                    | Pipeline.Failure(message, code) ->
                        Console.Error.WriteLine("error: " + message)
                        Result.Error code
                    | Pipeline.Rejected ds ->
                        report o ds
                        Console.Error.WriteLine("not accepted: the program is rejected; nothing was sealed")
                        Result.Error 1
                    | Pipeline.Checked(_, r) when not (Pipeline.errorsOf r).IsEmpty ->
                        report o r.Diagnostics
                        Console.Error.WriteLine("not accepted: the program is not verified (" + Pipeline.summary r + "); nothing was sealed")
                        Result.Error 1
                    | Pipeline.Checked(_, r) ->
                        let proposals =
                            r.Diagnostics |> List.filter (fun d -> d.Status = "sealed-proposal") |> List.choose (fun d -> d.Fn) |> List.distinct
                            |> List.filter (fun f -> o.SealFns.IsEmpty || List.contains f o.SealFns)
                        if proposals.IsEmpty then
                            Console.WriteLine("nothing to accept: no proposal in " + file + " (the program is verified, and its sealed contracts are unchanged)")
                            Result.Error 0
                        else Ok proposals
            match accepted with
            | Result.Error code -> code
            | Ok named ->
            let entries, missing = Seal.seal lockPath existing loaded.Program loaded.Files file named o.SealRemove
            if not missing.IsEmpty then
                Console.Error.WriteLine("error: no function named " + String.Join(", ", missing |> List.map (fun m -> "'" + m + "'")) + " in " + file)
                2
            else
                Seal.write lockPath entries
                let now = entries |> List.filter (fun e -> not (List.contains e existing))
                let removed = existing |> List.filter (fun (e: Seal.Entry) -> not (List.exists (fun (x: Seal.Entry) -> x.File = e.File && x.Fn = e.Fn) entries))
                Console.WriteLine(
                    (if o.SealAccept then "accepted the proposal(s): " else "") + "sealed " + string now.Length + " function(s) in " + lockPath
                    + (if now.IsEmpty then "" else ": " + String.Join(", ", now |> List.map (fun e -> e.Fn)))
                    + (if removed.IsEmpty then "" else "; removed " + String.Join(", ", removed |> List.map (fun e -> e.Fn)))
                    + " (" + string entries.Length + " in all)")
                0)

/// `quod run FILE`: check the program, then run `main` (capabilities in, capabilities out) with the evaluator.
/// The console is the standard input and output (the lines written are printed when the run ends); the files
/// are those under `--files DIR`, and what the program leaves is written back there when it ends.
/// The program is run as it is proved, with no Python or .NET involved.
let private runCommand (file: string) (o0: Options) =
    withFile file (fun src ->
        // already proved, on this very text: no new proof (the program is still parsed and type-checked)
        let o =
            match Pipeline.verdictKey file src o0.Settings with
            | Some key when not o0.Reverify && isCached file key ->
                Console.Error.WriteLine("quod: " + file + " was verified earlier and has not changed: run without a new proof (--reverify to prove it again)")
                { o0 with Settings = { o0.Settings with AlreadyProved = true } }
            | _ -> o0
        match verifyFile file src o with
        | Result.Error code -> code
        | Ok(typed, result) ->
            let errors = Pipeline.errorsOf result
            let name = defaultArg o.Function "main"
            let capabilityName (t: Typed.Ty) = match t with Typed.TyData d when Capabilities.capabilityTypes.Contains d.DataName -> Some d.DataName | _ -> None
            // main takes the arguments first (`args: seq<string>`), if it wants them, then capabilities; it returns
            // capabilities, then the exit code (an int), if it gives one
            let isArgs (p: Typed.TParam) = p.Ty = Typed.TySeq(Typed.TySeq Typed.TyChar)
            let isCode (t: Typed.Ty) = match t with Typed.TyInt | Typed.TyNat | Typed.TyI32 | Typed.TyI64 -> true | _ -> false
            let runnable (f: Typed.TFn) =
                let caps = match f.Params with p :: rest when isArgs p -> rest | ps -> ps
                let outs = match f.Ret with Typed.TyTuple ts -> ts | t -> [ t ]
                let outCaps = match List.rev outs with last :: before when isCode last -> List.rev before | _ -> outs
                (not f.Params.IsEmpty || isCode f.Ret)
                && caps |> List.forall (fun p -> (capabilityName p.Ty).IsSome)
                && outCaps |> List.forall (fun t -> (capabilityName t).IsSome)
                && (not outCaps.IsEmpty || outs.Length = 1)
            if not errors.IsEmpty then
                Console.Error.WriteLine("rejected: " + Pipeline.summary result + "; the program is not run")
                if result.NotAttempted > 0 then
                    Console.Error.WriteLine(
                        "the proof did not finish within the budget (" + (if o.Settings.Budget = 0 then "none" else string o.Settings.Budget + " s")
                        + "). Prove the program once with: quod check " + file + " --budget 0\n"
                        + "then `quod run " + file + "` starts at once, as long as the file does not change. Or: quod run " + file + " --budget 0")
                1
            else
                match typed.Fns |> List.tryFind (fun f -> f.Name = name) with
                | None ->
                    Console.Error.WriteLine("error: " + file + " has no function '" + name + "' to run (quod run FILE [--function NAME] [--files DIR])")
                    2
                | Some f when runnable f ->
                    let wantsFiles = f.Params |> List.exists (fun p -> capabilityName p.Ty = Some Capabilities.filesType)
                    let disk =
                        match o.FilesDir with
                        | Some dir when wantsFiles ->
                            if Directory.Exists dir then loadDisk dir else Result.Error("no directory " + dir)
                        | _ when wantsFiles -> Result.Error("'" + name + "' takes a Files: say where they are with --files DIR (what it writes is written there)")
                        | _ -> Ok []
                    match disk with
                    | Result.Error why ->
                        Console.Error.WriteLine("error: " + why)
                        2
                    | Ok initial ->
                        // what the program reads is standard input, all of it up front (none when it is a terminal)
                        let input =
                            if Console.IsInputRedirected && f.Params |> List.exists (fun p -> capabilityName p.Ty = Some Capabilities.capabilityType) then
                                Console.In.ReadToEnd().Replace("\r\n", "\n").Split('\n')
                                |> Array.toList
                                |> (fun ls -> match List.rev ls with "" :: rest -> List.rev rest | _ -> ls)
                            else []
                        let start (p: Typed.TParam) =
                            match capabilityName p.Ty with
                            | Some n when n = Capabilities.filesType ->
                                let entries = initial |> List.fold (fun m (path, text) -> Eval.putEntry m (valueOfString path) (valueOfString text)) []
                                Eval.VData(n, [ Eval.VMap entries ])
                            // the clock and the random numbers are the host's (Eval reads them as the program runs)
                            | Some n when n = Capabilities.clockType || n = Capabilities.randType -> Eval.VData(n, [ Eval.VInt System.Numerics.BigInteger.Zero ])
                            // a Net: nothing sent yet, nothing to replay (the real requests go to the hosts that were allowed)
                            | Some n when n = Capabilities.netType -> Eval.VData(n, [ Eval.VSeq []; Eval.VSeq [] ])
                            // a Process: nothing run yet, nothing to replay (the real runs go to the programs that were allowed)
                            | Some n when n = Capabilities.processType -> Eval.VData(n, List.replicate 5 (Eval.VSeq []))
                            | Some n -> Eval.VData(n, [ Eval.VSeq []; Eval.VSeq(input |> List.map valueOfString) ])
                            // the arguments after `--`
                            | None when isArgs p -> Eval.VSeq(o.ProgramArgs |> List.map valueOfString)
                            | None -> Eval.VBool false
                        let fns = typed.Fns |> List.map (fun g -> g.Name, g) |> Map.ofList
                        // a program runs its statement functions, as long as it needs (Ctrl+C stops it)
                        Eval.allowedHosts <- o.AllowHosts
                        Eval.allowedPrograms <- o.AllowPrograms
                        Eval.hostHeaders <- o.HostHeaders
                        // the console lines are written as they are said: a run that stops, or that waits for the network, has shown them
                        Eval.onSay <- (fun line -> Console.WriteLine line; Console.Out.Flush())
                        Eval.onSayError <- (fun line -> Console.Error.WriteLine line; Console.Error.Flush())
                        let ev = Eval.Evaluator(fns, false, true)
                        ev.StepLimit <- Int32.MaxValue
                        try
                            let out = Eval.withBigStack (fun () -> ev.Run(f, f.Params |> List.map start))
                            let parts = match out with Eval.VTuple xs -> xs | x -> [ x ]
                            // the files first, then what was said
                            let mutable code = 0
                            for part in parts do
                                match part with
                                | Eval.VData(n, [ Eval.VMap entries ]) when n = Capabilities.filesType ->
                                    let final = entries |> List.map (fun (k, v) -> stringOfValue k, stringOfValue v)
                                    let root = Path.GetFullPath o.FilesDir.Value
                                    let unsafe = final |> List.filter (fun (k, _) -> not (safeRelative k))
                                    if not unsafe.IsEmpty then
                                        Console.Error.WriteLine("error: the program names a path that leaves the directory: " + fst unsafe.Head)
                                        code <- 1
                                    else
                                        let before = Map.ofList initial
                                        let after = Map.ofList final
                                        let utf8 = Text.UTF8Encoding(false)
                                        for (k, v) in final do
                                            if before.TryFind k <> Some v then
                                                let full = Path.Combine(root, k)
                                                Directory.CreateDirectory(Path.GetDirectoryName full) |> ignore
                                                File.WriteAllText(full, v, utf8)
                                        for (k, _) in initial do
                                            if not (after.ContainsKey k) then File.Delete(Path.Combine(root, k))
                                // the exit code main gives, unless writing the files failed
                                | Eval.VInt n when code = 0 -> code <- int (System.Numerics.BigInteger.Max(System.Numerics.BigInteger(Int32.MinValue), System.Numerics.BigInteger.Min(System.Numerics.BigInteger(Int32.MaxValue), n)))
                                | _ -> ()
                            // what was said has been printed as it was said (Eval.onSay)
                            code
                        with
                        | Eval.Violation(label, _) ->
                            Console.Error.WriteLine("error: " + label + " fails while running '" + name + "'")
                            1
                        | Eval.CannotEvaluate why ->
                            Console.Error.WriteLine("error: cannot run '" + name + "': " + why)
                            1
                | Some _ ->
                    Console.Error.WriteLine("error: '" + name + "' must take capabilities and return them: fn " + name + "(c: console.Console, f: files.Files) -> (console.Console, files.Files); it may take the arguments first, args: seq<string> (quod run FILE -- ARGS), and return an exit code last, -> (console.Console, int)")
                    2)

[<EntryPoint>]
let main argv =
    // redirected to a file or a pipe, text is UTF-8, not the console's code page; a terminal keeps its own
    let utf8 = Text.UTF8Encoding(false)
    if Console.IsOutputRedirected then Console.SetOut(new StreamWriter(Console.OpenStandardOutput(), utf8, AutoFlush = true))
    if Console.IsErrorRedirected then Console.SetError(new StreamWriter(Console.OpenStandardError(), utf8, AutoFlush = true))
    if Console.IsInputRedirected then Console.SetIn(new StreamReader(Console.OpenStandardInput(), utf8))
    let o, args = parseOptions (List.ofArray argv)
    match args with
    | [ "parse"; file ] -> parseCommand file o
    | _ when o.SkipProofs && (match args with "build" :: _ -> false | _ -> true) ->
        Console.Error.WriteLine("error: --skip-proofs is for build only: a check that proves nothing would say nothing")
        2
    | [ "check"; file ] -> checkCommand file o
    | [ "build"; file ] -> buildCommand file o
    | [ "seal"; file ] -> sealCommand file o
    | [ "run"; file ] ->
        // a header is for a host that is allowed, and it is a header
        let wrong =
            o.HostHeaders |> List.tryPick (fun (h, line) ->
                if not (List.contains h o.AllowHosts) then Some("--header " + h + ": the host is not allowed; add --allow-host " + h)
                elif line.IndexOf ':' <= 0 then Some("--header " + h + ": '" + line + "' is not a header (Name: value)")
                else None)
        match wrong with
        | Some why ->
            Console.Error.WriteLine("error: " + why)
            2
        | None -> runCommand file o
    | [ "contract"; file; cases ] when o.Function.IsSome ->
        withFile file (fun src ->
            match Mcp.contractCases file src o.Function.Value (File.ReadAllText cases) with
            | Ok text ->
                Console.WriteLine text
                0
            | Result.Error why ->
                Console.Error.WriteLine("error: " + why)
                1)
    | [ "mcp" ] -> Mcp.serve (if o.BudgetGiven then o.Settings else { o.Settings with Budget = Mcp.defaultBudget })
    | "reference" :: title ->
        match Mcp.referenceText (if title.IsEmpty then None else Some(String.Join(" ", title))) with
        | Ok text ->
            Console.Write text
            0
        | Result.Error message ->
            Console.Error.WriteLine message
            2
    | [ "--version" ] ->
        Console.WriteLine("quod " + Diagnostics.quodVersion)
        0
    | _ ->
        Console.Error.WriteLine(usage)
        2
