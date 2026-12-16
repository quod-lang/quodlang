/// Evaluates Quod expressions on concrete values. Used to *confirm* what the solver proposes
/// (a completeness witness, a counterexample) without trusting the solver: contracts are always
/// computable, since quantifiers are bounded and the functions they call are expression
/// functions, which terminate (that is proved before they are used).
module Quod.Eval

open System
open System.Numerics
open Quod.Typed

type Value =
    | VInt of BigInteger
    | VBool of bool
    | VChar of int
    /// A value of a struct or a case of an enum: its name, and its fields.
    | VData of string * Value list
    | VSeq of Value list
    | VTuple of Value list
    /// A map and a set: entries in ascending order of key, without duplicates, so that equal values are equal terms.
    | VMap of (Value * Value) list
    | VSet of Value list

/// The size of a value: the number of struct and enum values in it, itself included. A value it holds is smaller,
/// which is what `decreases t` asks of a recursive call on a part of t.
let rec sizeOf (v: Value) : int =
    match v with
    | VData(_, xs) -> 1 + List.sumBy sizeOf xs
    | VSeq xs | VTuple xs | VSet xs -> List.sumBy sizeOf xs
    | VMap kvs -> kvs |> List.sumBy (fun (k, x) -> sizeOf k + sizeOf x)
    | VInt _ | VBool _ | VChar _ -> 0

/// A measure below another, as the verifier compares them (Vcgen.measureLess): parts in order, the caller's >= 0
/// where it decreases, and a caller with fewer parts larger when those in common are equal.
let measureBelow (callee: Value) (caller: Value) =
    let parts v = match v with VTuple xs -> xs | x -> [ x ]
    let rec go (c1: Value list) (c0: Value list) =
        match c1, c0 with
        | VInt a :: r1, VInt b :: r0 -> if a = b then go r1 r0 else b.Sign >= 0 && a < b
        | _ :: _, [] -> true
        | _ -> false
    go (parts callee) (parts caller)

/// Raised when a value cannot be computed: an index out of bounds, a division by zero, a call
/// to a statement function, a quantifier over a huge range. The caller then confirms nothing.
exception CannotEvaluate of string

let isScalar (n: BigInteger) =
    n.Sign >= 0 && n <= BigInteger 0x10FFFF && not (n >= BigInteger 0xD800 && n <= BigInteger 0xDFFF)

/// Raised in checking mode when running a function breaks one of its proof obligations: the
/// label and position are those of the obligation in the verifier ("invariant #2 is preserved
/// by the loop body"...). A run is a real execution, so this is a confirmed counterexample.
exception Violation of string * Quod.Syntax.Span

/// A `return` while running a statement body.
exception Returned of Value * Quod.Syntax.Span

/// Bounded quantifiers over more values than this are not evaluated.
let private maxRange = BigInteger 100000

/// Calls nested deeper than this are not evaluated. Values are small (sequences of 50 elements
/// at most), and running random inputs meets non-terminating functions: a deeper limit
/// overflowed the stack.
let private maxDepth = 400

/// The same limit when a verified program is run (quod run): no random inputs there, and a real input is
/// larger, so a recursion as deep as the length of a line of text must go through.
let private maxRunDepth = 10000

/// Euclidean division, as in SMT-LIB and in the Quod semantics: the remainder is >= 0.
let euclidDivMod (a: BigInteger) (b: BigInteger) =
    let q0 = BigInteger.Divide(a, b)
    let r0 = a - q0 * b
    if r0.Sign < 0 then
        if b.Sign > 0 then q0 - BigInteger.One, r0 + b else q0 + BigInteger.One, r0 - b
    else q0, r0

/// Run `work` on a thread with a large stack (1 GB, reserved, not used): evaluating nested calls, up
/// to the limit of a run, takes several big frames each, more than the 1 MB of an ordinary thread.
let withBigStack (work: unit -> 'a) : 'a =
    let mutable result = Unchecked.defaultof<'a>
    let mutable error: exn = null
    let thread =
        System.Threading.Thread(
            (fun () ->
                try result <- work ()
                with e -> error <- e),
            1024 * 1024 * 1024)
    thread.Start()
    thread.Join()
    if not (isNull error) then raise error
    result

let private charText (c: int) =
    if c < 32 || c = 127 then "\\u{" + c.ToString "X" + "}" else Char.ConvertFromUtf32 c

/// The order of keys: numbers, chars and booleans by value, strings (sequences) one element after the other.
let rec compareValue (a: Value) (b: Value) : int =
    match a, b with
    | VInt x, VInt y -> compare x y
    | VChar x, VChar y -> compare x y
    | VBool x, VBool y -> compare x y
    | VSeq xs, VSeq ys ->
        let rec go (xs: Value list) (ys: Value list) =
            match xs, ys with
            | [], [] -> 0
            | [], _ -> -1
            | _, [] -> 1
            | x :: xt, y :: yt -> (match compareValue x y with 0 -> go xt yt | c -> c)
        go xs ys
    | VTuple xs, VTuple ys ->
        let rec go (xs: Value list) (ys: Value list) =
            match xs, ys with
            | x :: xt, y :: yt -> (match compareValue x y with 0 -> go xt yt | c -> c)
            | _ -> 0
        go xs ys
    // a struct: its fields in turn; two cases of an enum: by name, which is only a canonical order
    | VData(a, xs), VData(b, ys) ->
        match compare a b with
        | 0 ->
            let rec go (xs: Value list) (ys: Value list) =
                match xs, ys with
                | x :: xt, y :: yt -> (match compareValue x y with 0 -> go xt yt | c -> c)
                | _ -> 0
            go xs ys
        | c -> c
    | _ -> 0

let putEntry (entries: (Value * Value) list) (k: Value) (v: Value) =
    // the entries stay in ascending order of key: one pass, the new entry where it belongs
    let rec go (rest: (Value * Value) list) =
        match rest with
        | [] -> [ k, v ]
        | (k', x) :: tail ->
            match compareValue k' k with
            | c when c < 0 -> (k', x) :: go tail
            | 0 -> (k, v) :: tail
            | _ -> (k, v) :: rest
    go entries

let addElement (items: Value list) (x: Value) =
    let rec go (rest: Value list) =
        match rest with
        | [] -> [ x ]
        | y :: tail ->
            match compareValue y x with
            | c when c < 0 -> y :: go tail
            | 0 -> rest
            | _ -> x :: rest
    go items

/// The fields of the capabilities, by name, to show a value with them: `console.Console(written=[...], pending=[...])`, not
/// two lists that nothing says apart (blind trial of 0.11.0).
let private capabilityFields (name: string) =
    match name with
    | "console.Console" -> Some [ "written"; "pending" ]
    | "files.Files" -> Some [ "files" ]
    | "clock.Clock" -> Some [ "last" ]
    | "rand.Rand" -> Some [ "state" ]
    | "net.Net" -> Some [ "sent"; "replies" ]
    | "process.Process" -> Some [ "runs"; "sessions"; "writes"; "replies"; "answers" ]
    | _ -> None

let rec valueText (v: Value) =
    match v with
    | VInt n -> n.ToString()
    | VBool b -> if b then "true" else "false"
    | VChar c -> "'" + charText c + "'"
    | VData(name, []) -> name
    | VData(name, xs) when (capabilityFields name |> Option.map List.length) = Some xs.Length ->
        name + "(" + (List.map2 (fun f x -> f + "=" + valueText x) (capabilityFields name).Value xs |> String.concat ", ") + ")"
    | VData(name, xs) -> name + "(" + (xs |> List.map valueText |> String.concat ", ") + ")"
    | VSeq xs when not xs.IsEmpty && xs |> List.forall (function VChar _ -> true | _ -> false) ->
        "\"" + (xs |> List.map (function VChar c -> charText c | _ -> "") |> String.concat "") + "\""
    | VSeq xs -> "[" + (xs |> List.map valueText |> String.concat ", ") + "]"
    | VTuple xs -> "(" + (xs |> List.map valueText |> String.concat ", ") + ")"
    | VMap entries -> "{" + (entries |> List.map (fun (k, x) -> valueText k + ": " + valueText x) |> String.concat ", ") + "}"
    | VSet xs -> "{" + (xs |> List.map valueText |> String.concat ", ") + "}"

/// The hosts a program run by `quod run` may contact (--allow-host): none unless the one who runs it says so.
let mutable allowedHosts: string list = []

/// The headers the one who runs the program adds to the requests to a host, as (host, "Name: value"), where the value may
/// name environment variables, `${NAME}` (quod run --header HOST LINE). The program never sees them.
let mutable hostHeaders: (string * string) list = []

let private isLoopback (host: string) = host = "localhost" || host = "127.0.0.1" || host = "::1" || host = "[::1]"

/// The header lines of a request to a host: the program's, without those that the host sets itself, then the host's, with their
/// `${VARIABLE}` read from the environment (`lookup`). What the host sets is a secret, so it goes over https only, or to a server of
/// this machine. Nothing is added to a request to another host.
let hostHeaderLines (lookup: string -> string option) (host: string) (scheme: string) (programLines: string list) (configured: (string * string) list) : string list =
    let mine = configured |> List.filter (fun (h, _) -> h = host) |> List.map snd
    if mine.IsEmpty then programLines
    else
        if scheme <> "https" && not (isLoopback host) then
            raise (CannotEvaluate("net: the headers set for '" + host + "' hold a secret: they go over https only (or to a server of this machine), not over " + scheme))
        let expand (line: string) =
            System.Text.RegularExpressions.Regex.Replace(
                line,
                @"\$\{([A-Za-z_][A-Za-z0-9_]*)\}",
                System.Text.RegularExpressions.MatchEvaluator(fun m ->
                    match lookup m.Groups.[1].Value with
                    | Some v -> v
                    | None -> raise (CannotEvaluate("net: the variable '" + m.Groups.[1].Value + "', which a header for '" + host + "' needs, is not set"))))
        let nameOf (line: string) = (match line.IndexOf ':' with -1 -> line | i -> line.Substring(0, i)).Trim().ToLowerInvariant()
        let set = mine |> List.map expand
        let names = set |> List.map nameOf |> Set.ofList
        (programLines |> List.filter (fun l -> not (names.Contains(nameOf l)))) @ set

/// Told each line a program that runs says, as it says it (quod run prints it at once: a run that stops, or one that waits
/// for the network, has shown what it wrote so far).
let mutable onSay: string -> unit = ignore

/// Told each line a program that runs says on the error output (console.say_error), as it says it.
let mutable onSayError: string -> unit = ignore

/// --allow-program NAME=PATH: the programs a program run by `quod run` may run, by name (none by default).
let mutable allowedPrograms: (string * string) list = []

/// One run of a program, as the generated code does it: its input written while its outputs are read. The exit code,
/// the output and the error output; -1 and the reason when the name is not allowed or the program does not start.
let runProgram (name: string) (args: string list) (input: string) : int * string * string =
    match allowedPrograms |> List.tryFind (fun (n, _) -> n = name) with
    | None -> -1, "", "the program '" + name + "' is not allowed: quod run <file> --allow-program " + name + "=PATH"
    | Some(_, path) ->
        try
            let utf8 = Text.UTF8Encoding(false)
            let info =
                Diagnostics.ProcessStartInfo(path, UseShellExecute = false, CreateNoWindow = true, RedirectStandardInput = true,
                                             RedirectStandardOutput = true, RedirectStandardError = true,
                                             StandardOutputEncoding = utf8, StandardErrorEncoding = utf8)
            for a in args do info.ArgumentList.Add a
            use p = Diagnostics.Process.Start info
            let error = p.StandardError.ReadToEndAsync()
            let feed =
                Threading.Tasks.Task.Run(fun () ->
                    try
                        let bytes = utf8.GetBytes input
                        p.StandardInput.BaseStream.Write(bytes, 0, bytes.Length)
                        p.StandardInput.Close()
                    with _ -> ())
            let output = p.StandardOutput.ReadToEnd()
            p.WaitForExit()
            feed.Wait()
            p.ExitCode, output, error.Result
        with e -> -1, "", "the program cannot start: " + e.Message

/// The sessions of the programs that a program run by `quod run` started (process.start), by number.
let private sessions = Collections.Generic.Dictionary<int, Diagnostics.Process * Collections.Concurrent.BlockingCollection<string option>>()
let mutable private sessionCount = 0

/// process.start, as the generated code does it: the number of the session, or -1.
let startProgram (name: string) (args: string list) : int =
    match allowedPrograms |> List.tryFind (fun (n, _) -> n = name) with
    | None -> -1
    | Some(_, path) ->
        try
            let utf8 = Text.UTF8Encoding(false)
            let info =
                Diagnostics.ProcessStartInfo(path, UseShellExecute = false, CreateNoWindow = true, RedirectStandardInput = true,
                                             RedirectStandardOutput = true, RedirectStandardError = true,
                                             StandardOutputEncoding = utf8)
            for a in args do info.ArgumentList.Add a
            let p = Diagnostics.Process.Start info
            p.ErrorDataReceived.Add ignore
            p.BeginErrorReadLine()
            let lines = new Collections.Concurrent.BlockingCollection<string option>()
            let reader =
                Threading.Thread((fun () ->
                    (try
                        let mutable line = p.StandardOutput.ReadLine()
                        while not (isNull line) do
                            lines.Add(Some line)
                            line <- p.StandardOutput.ReadLine()
                     with _ -> ())
                    lines.Add None), IsBackground = true)
            reader.Start()
            sessionCount <- sessionCount + 1
            sessions.[sessionCount] <- (p, lines)
            sessionCount
        with _ -> -1

let private ended = Collections.Generic.HashSet<int>()

/// process.write: the text as it is, to the input of the session; nothing for one that has ended or is not one.
let writeProgram (id: int) (text: string) =
    match sessions.TryGetValue id with
    | true, (p, _) ->
        try
            let bytes = Text.UTF8Encoding(false).GetBytes text
            p.StandardInput.BaseStream.Write(bytes, 0, bytes.Length)
            p.StandardInput.BaseStream.Flush()
        with _ -> ()
    | _ -> ()

/// process.read_line: the next line of the session, None at its end, past the wait, or for one that is not a session.
let readProgramLine (id: int) (ms: int) : string option =
    match sessions.TryGetValue id with
    | true, (_, lines) when not (ended.Contains id) ->
        let mutable got: string option = None
        if lines.TryTake(&got, ms) then
            match got with
            | Some line -> Some line
            | None ->
                ended.Add id |> ignore
                None
        else None
    | _ -> None

/// process.stop: closes the input, gives the program 2 seconds, then stops it; the exit code, or -1.
let stopProgram (id: int) : int =
    match sessions.TryGetValue id with
    | true, (p, _) ->
        sessions.Remove id |> ignore
        (try p.StandardInput.Close() with _ -> ())
        if p.WaitForExit 2000 then p.ExitCode
        else
            (try p.Kill true with _ -> ())
            p.WaitForExit()
            -1
    | _ -> -1

/// One client per request: a connection that a server has closed, kept in a pool and used again, fails a POST (which is not
/// tried again), and "Connection: close" does not stop a client from using a connection for the next request.
let private newHttpClient () =
    new System.Net.Http.HttpClient(new System.Net.Http.HttpClientHandler(AllowAutoRedirect = false), Timeout = TimeSpan.FromSeconds 30.0)

let private textOf (v: Value) =
    match v with
    | VSeq cs -> String.Join("", cs |> List.map (function VChar c -> Char.ConvertFromUtf32 c | _ -> ""))
    | _ -> ""

let private valueOfText (s: string) =
    VSeq [ for r in s.EnumerateRunes() -> VChar r.Value ]

/// One request of a program that runs, as the generated code sends it: http or https to an allowed host, no redirect
/// followed, 30 s. The status and the text; 0 and the reason if the request failed. A host that is not allowed stops the program.
let private sendRequest (meth: string) (url: string) (headers: string list) (body: string option) : int * string =
    let mutable uri: Uri = null
    if not (Uri.TryCreate(url, UriKind.Absolute, &uri)) || (uri.Scheme <> "http" && uri.Scheme <> "https") then
        raise (CannotEvaluate("net: '" + url + "' is not an http or https address"))
    let host = uri.Host.ToLowerInvariant()
    if not (allowedHosts |> List.contains host) then
        raise (CannotEvaluate("net: the host '" + host + "' is not allowed: quod run <file> --allow-host " + host))
    // the secrets of the host, added here, where the program does not look
    let headers =
        hostHeaderLines (fun v -> match Environment.GetEnvironmentVariable v with null -> None | s -> Some s) host uri.Scheme headers hostHeaders
    try
        // "localhost" is the IPv4 loopback address: a connection refused on ::1 takes about 2 s to fail on Windows, per request
        let target, hostHeader =
            if host = "localhost" then UriBuilder(uri, Host = "127.0.0.1").Uri.ToString(), Some uri.Authority else url, None
        use request = new System.Net.Http.HttpRequestMessage(System.Net.Http.HttpMethod(meth), target)
        hostHeader |> Option.iter (fun h -> request.Headers.Host <- h)
        // one connection per request: a pooled one that the server has closed would fail a POST, which is not tried again
        request.Headers.ConnectionClose <- Nullable true
        body |> Option.iter (fun b -> request.Content <- new System.Net.Http.StringContent(b, Text.UTF8Encoding(false)))
        for line in headers do
            let colon = line.IndexOf ':'
            if colon > 0 then
                let name, value = line.Substring(0, colon).Trim(), line.Substring(colon + 1).Trim()
                if not (request.Headers.TryAddWithoutValidation(name, value)) && not (isNull request.Content) then
                    request.Content.Headers.Remove name |> ignore
                    request.Content.Headers.TryAddWithoutValidation(name, value) |> ignore
        use client = newHttpClient ()
        use response = client.Send request
        use reader = new IO.StreamReader(response.Content.ReadAsStream())
        let status = int response.StatusCode
        (if status >= 100 && status <= 599 then status else 0), reader.ReadToEnd()
    with
    | CannotEvaluate _ -> reraise ()
    | e -> 0, (if isNull e.InnerException then e.Message else e.Message + ": " + e.InnerException.Message)

/// Evaluates expressions and runs functions. In checking mode, what would be an evaluation
/// error is a broken obligation (Violation): an index out of bounds, a division by zero, a
/// negative nat, a call outside its precondition; and running a statement function checks its
/// assertions, invariants, loop measures and postconditions. Running a program (quod run),
/// a statement function called from an expression is run too, without those checks; elsewhere
/// (a contract evaluated on a candidate) such a call cannot be evaluated.
type Evaluator(fns: Map<string, TFn>, checking: bool, runsStatements: bool) =
    let depthLimit = if runsStatements && not checking then maxRunDepth else maxDepth
    let mutable depth = 0
    let tooDeep (name: string) =
        let how =
            if depth > depthLimit then "more than " + string depthLimit + " nested calls"
            else "the stack is full after " + string depth + " nested calls"
        CannotEvaluate("recursion too deep: " + how + ", in '" + name + "'"
                       + (if runsStatements && not checking then " (a recursive function as deep as its input; a loop with its own contract, called from the code, has no such limit)" else ""))
    /// Too deep: past the limit, or near the end of the stack (a call takes more of it in some
    /// expressions than in others: the stack must not overflow, which would stop the process).
    let deepest () = depth > depthLimit || not (System.Runtime.CompilerServices.RuntimeHelpers.TryEnsureSufficientExecutionStack())
    let mutable steps = 0
    /// The most statements (and, for a map or a set, the work of its operations) one run may take.
    let mutable stepLimit = 1000000
    /// The functions being run (checking mode), innermost first, with their measure on entry.
    let mutable running: (TFn * Value option) list = []
    /// The branches taken: (span of the `if`, value of its condition). Reported when no run
    /// broke an obligation: a branch no run took is where a bug may hide (first-user test).
    let taken = System.Collections.Generic.HashSet<Quod.Syntax.Span * bool>()
    /// The last result whose postconditions were checked: the value a broken postcondition is
    /// about (quod_run reports it).
    let mutable checkedResult: Value option = None

    member _.Taken = taken
    member _.CheckedResult = checkedResult

    new(fns: Map<string, TFn>, checking: bool) = Evaluator(fns, checking, false)
    new(fns: Map<string, TFn>) = Evaluator(fns, false, false)

    /// An evaluation error: a broken obligation in checking mode, else "cannot evaluate".
    member private _.Fail(label: string, span: Quod.Syntax.Span, reason: string) : 'a =
        if checking then raise (Violation(label, span)) else raise (CannotEvaluate reason)

    member ev.Expr(e: TExpr, env: Map<string, Value>) : Value =
        let go x = ev.Expr(x, env)
        let asInt x = match go x with VInt n -> n | _ -> raise (CannotEvaluate "not an int")
        let asBool x = match go x with VBool b -> b | _ -> raise (CannotEvaluate "not a bool")
        let asSeq x = match go x with VSeq s -> s | _ -> raise (CannotEvaluate "not a sequence")
        match e.Kind with
        | EInt n when e.Ty = TyChar -> VChar(int n)
        | ECons(k, xs) ->
            match e.Ty with
            | TyData d -> VData(d.DataCases.[k].CaseName, List.map go xs)
            | _ -> raise (CannotEvaluate "a value of no data type")
        | EField(a, _, i) ->
            match go a with
            | VData(_, xs) -> xs.[i]
            | _ -> raise (CannotEvaluate "not a struct")
        | EMatch(s, arms) ->
            match go s, s.Ty with
            | VData(name, xs), TyData d ->
                let k = d.DataCases |> List.findIndex (fun c -> c.CaseName = name)
                let _, names, body = arms |> List.find (fun (i, _, _) -> i = k)
                ev.Expr(body, List.fold2 (fun (m: Map<string, Value>) n x -> if n = "_" then m else m.Add(n, x)) env names xs)
            | _ -> raise (CannotEvaluate "not an enum")
        | EInt n -> VInt n
        | EBool b -> VBool b
        | EVar n ->
            match env.TryFind n with
            | Some v -> v
            | None -> raise (CannotEvaluate("unbound " + n))
        | EResult ->
            match env.TryFind "result" with
            | Some v -> v
            | None -> raise (CannotEvaluate "no result")
        | ESeq xs -> VSeq(xs |> List.map go)
        | ETuple xs -> VTuple(xs |> List.map go)
        | EIndex(s, i) ->
            let xs, k = asSeq s, asInt i
            if k.Sign < 0 || k >= BigInteger xs.Length then ev.Fail("index in bounds", e.Span, "index out of bounds")
            xs.[int k]
        | ESlice(s, lo, hi) ->
            let xs = asSeq s
            let l = lo |> Option.map asInt |> Option.defaultValue BigInteger.Zero
            let h = hi |> Option.map asInt |> Option.defaultValue (BigInteger xs.Length)
            if l.Sign < 0 || l > h || h > BigInteger xs.Length then
                ev.Fail("slice bounds (0 <= lo <= hi <= len)", e.Span, "slice out of bounds")
            VSeq(xs |> List.skip (int l) |> List.take (int (h - l)))
        | EProj(t, k) ->
            match go t with
            | VTuple xs -> xs.[k]
            | _ -> raise (CannotEvaluate "not a tuple")
        | ELen s ->
            match go s with
            | VSeq xs | VSet xs -> VInt(BigInteger xs.Length)
            | VMap entries -> VInt(BigInteger entries.Length)
            | _ -> raise (CannotEvaluate "not a sequence, a map or a set")
        | ECol(op, args) -> ev.Collection(e, op, args, env)
        | EQuantIn(q, name, col, body) ->
            let items = match go col with VSet xs -> xs | _ -> raise (CannotEvaluate "not a set")
            if BigInteger items.Length > maxRange then raise (CannotEvaluate "a quantifier over too many values")
            let test x = (match ev.Expr(body, env.Add(name, x)) with VBool b -> b | _ -> raise (CannotEvaluate "not a bool"))
            match q with
            | Syntax.Forall -> VBool(Seq.forall test items)
            | Syntax.Exists -> VBool(Seq.exists test items)
        | ECall(name, args) ->
            let f = fns.[name]
            let values = args |> List.map go
            match f.Body with
            // running a program (quod run): the clocks and the random numbers are the host's, not the model's
            | _ when runsStatements && name = "console.say" ->
                let next = ev.Run(f, values)
                (match values with
                 | [ _; line ] -> onSay (textOf line)
                 | _ -> ())
                next
            | _ when runsStatements && name = "console.say_error" ->
                let next = ev.Run(f, values)
                (match values with
                 | [ _; line ] -> onSayError (textOf line)
                 | _ -> ())
                next
            | _ when runsStatements && name = "clock.ticks" ->
                match values with
                | [ VData(n, [ VInt last ]) ] ->
                    let now = BigInteger(System.Diagnostics.Stopwatch.GetTimestamp() * 1000L / System.Diagnostics.Stopwatch.Frequency)
                    let t = if now < last then last else now
                    VTuple [ VData(n, [ VInt t ]); VInt t ]
                | _ -> raise (CannotEvaluate "clock.ticks: not a Clock")
            | _ when runsStatements && name = "clock.unix" ->
                match values with
                | [ c ] -> VTuple [ c; VInt(BigInteger(DateTimeOffset.UtcNow.ToUnixTimeSeconds())) ]
                | _ -> raise (CannotEvaluate "clock.unix: not a Clock")
            | _ when runsStatements && (name = "net.get" || name = "net.post") ->
                let lines (v: Value) = match v with VSeq xs -> xs |> List.map textOf | _ -> []
                match name, values with
                | "net.get", [ VData(n, [ VSeq sent; replies ]); url; headers ] ->
                    let status, text = sendRequest "GET" (textOf url) (lines headers) None
                    let entry = VTuple [ valueOfText "GET"; url; valueOfText "" ]
                    VTuple [ VData(n, [ VSeq(sent @ [ entry ]); replies ]); VInt(BigInteger status); valueOfText text ]
                | "net.post", [ VData(n, [ VSeq sent; replies ]); url; headers; body ] ->
                    let status, text = sendRequest "POST" (textOf url) (lines headers) (Some(textOf body))
                    let entry = VTuple [ valueOfText "POST"; url; body ]
                    VTuple [ VData(n, [ VSeq(sent @ [ entry ]); replies ]); VInt(BigInteger status); valueOfText text ]
                | _ -> raise (CannotEvaluate("net: not a Net"))
            | _ when runsStatements && name = "process.run" ->
                match values with
                | [ VData(n, [ VSeq runs; started; sent; replies; answers ]); pname; VSeq args; input ] ->
                    let code, output, error = runProgram (textOf pname) (args |> List.map textOf) (textOf input)
                    let entry = VTuple [ pname; VSeq args; input ]
                    VTuple [ VData(n, [ VSeq(runs @ [ entry ]); started; sent; replies; answers ]); VInt(BigInteger code); valueOfText output; valueOfText error ]
                | _ -> raise (CannotEvaluate "process.run: not a Process")
            | _ when runsStatements && name = "process.start" ->
                match values with
                | [ VData(n, [ runs; VSeq started; sent; replies; answers ]); pname; VSeq args ] ->
                    let id = startProgram (textOf pname) (args |> List.map textOf)
                    VTuple [ VData(n, [ runs; VSeq(started @ [ VTuple [ pname; VSeq args ] ]); sent; replies; answers ]); VInt(BigInteger id) ]
                | _ -> raise (CannotEvaluate "process.start: not a Process")
            | _ when runsStatements && name = "process.write" ->
                match values with
                | [ VData(n, [ runs; started; VSeq sent; replies; answers ]); VInt id; text ] ->
                    if id >= BigInteger 1 && id <= BigInteger Int32.MaxValue then writeProgram (int id) (textOf text)
                    VData(n, [ runs; started; VSeq(sent @ [ VTuple [ VInt id; text ] ]); replies; answers ])
                | _ -> raise (CannotEvaluate "process.write: not a Process")
            | _ when runsStatements && name = "process.read_line" ->
                match values, f.Ret with
                | [ p; VInt id; VInt ms ], TyTuple [ _; TyData o ] ->
                    let line =
                        if id >= BigInteger 1 && id <= BigInteger Int32.MaxValue then readProgramLine (int id) (int (BigInteger.Min(ms, BigInteger Int32.MaxValue)))
                        else None
                    let case (suffix: string) = (o.DataCases |> List.find (fun c -> c.CaseName.EndsWith suffix)).CaseName
                    VTuple [ p; (match line with Some l -> VData(case "Some", [ valueOfText l ]) | None -> VData(case "None", [])) ]
                | _ -> raise (CannotEvaluate "process.read_line: not a Process")
            | _ when runsStatements && name = "process.stop" ->
                match values with
                | [ p; VInt id ] ->
                    let code = if id >= BigInteger 1 && id <= BigInteger Int32.MaxValue then stopProgram (int id) else -1
                    VTuple [ p; VInt(BigInteger code) ]
                | _ -> raise (CannotEvaluate "process.stop: not a Process")
            | _ when runsStatements && name = "rand.below" ->
                match values with
                | [ r; VInt n ] when n.Sign > 0 ->
                    let drawn =
                        if n <= BigInteger Int64.MaxValue then BigInteger(Random.Shared.NextInt64(int64 n))
                        else
                            let bytes = Array.zeroCreate<byte> (n.ToByteArray().Length + 8)
                            Random.Shared.NextBytes bytes
                            BigInteger.Remainder(BigInteger(Array.append bytes [| 0uy |]), n)
                    VTuple [ r; VInt drawn ]
                | _ -> raise (CannotEvaluate "rand.below: n must be positive")
            // hash.sha256 is computed as the generated code computes it (stdlib/hash.quod is its definition)
            | _ when name = "hash.sha256" ->
                match values with
                | [ s ] ->
                    let bytes = Security.Cryptography.SHA256.HashData(Text.UTF8Encoding(false).GetBytes(textOf s))
                    valueOfText (Convert.ToHexString bytes)
                | _ -> raise (CannotEvaluate "hash.sha256: not a string")
            // a program that runs uses the loop proved equal (`run_by`), as the generated code does
            | _ when runsStatements && not checking && f.RunBy.IsSome && fns.ContainsKey f.RunBy.Value -> ev.Run(fns.[f.RunBy.Value], values)
            | TStmtBody _ when not checking && not runsStatements -> raise (CannotEvaluate("'" + name + "' is a statement function"))
            | _ when checking ->
                // a call is a step: a program written in expressions has no statement to count
                steps <- steps + 1
                if steps > stepLimit then raise (CannotEvaluate "too many steps")
                // the caller's obligation: the callee's precondition
                let callEnv = List.zip (f.Params |> List.map (fun p -> p.Name)) values |> Map.ofList
                for (r, k) in List.zip f.Requires [ 1 .. f.Requires.Length ] do
                    if ev.Holds(r, callEnv) = Some false then
                        raise (Violation("precondition of '" + name + "'" + (if f.Requires.Length > 1 then " (requires #" + string k + ")" else ""), e.Span))
                // a call inside the caller's recursive cycle must make the measure smaller: a
                // call that does not (f(j - 0)) would run forever, where the solver only times out
                match running, f.Decreases with
                | (caller, Some m0) :: _, Some d when caller.IsRecursive && caller.Cycle = f.Cycle ->
                    if not (measureBelow (ev.Expr(d, callEnv)) m0) then
                        raise (Violation("recursive call decreases the measure (and it stays >= 0)", e.Span))
                | _ -> ()
                // the callee's own obligations are its own: a failure inside it is not the caller's
                try ev.Run(f, values) with Violation _ -> raise (CannotEvaluate("'" + name + "' fails"))
            | TExprBody body ->
                depth <- depth + 1
                try
                    if deepest () then raise (tooDeep name)
                    let callEnv = List.zip (f.Params |> List.map (fun p -> p.Name)) values |> Map.ofList
                    ev.Expr(body, callEnv)
                finally
                    depth <- depth - 1
            | TStmtBody _ when runsStatements -> ev.Run(f, values)
            | TStmtBody _ -> raise (CannotEvaluate("'" + name + "' is a statement function"))
        | ENeg x -> ev.Fitting(e, -(asInt x))
        | ENot x -> VBool(not (asBool x))
        | EArith(op, a, b) ->
            let x, y = asInt a, asInt b
            match op with
            | OAdd -> ev.Fitting(e, x + y)
            | OSub -> ev.Fitting(e, x - y)
            | OMul -> ev.Fitting(e, x * y)
            | ODiv | OMod ->
                if y.IsZero then ev.Fail("divisor is not zero", b.Span, "division by zero")
                let q, r = euclidDivMod x y
                ev.Fitting(e, (if op = ODiv then q else r))
        | EConcat(a, b) -> VSeq(asSeq a @ asSeq b)
        | ECmp(op, a, b) ->
            // two chars compare by their scalar values
            let asNumber x = match go x with VChar c -> BigInteger c | VInt n -> n | _ -> raise (CannotEvaluate "not a number")
            let x, y = asNumber a, asNumber b
            VBool(match op with OLt -> x < y | OLe -> x <= y | OGt -> x > y | OGe -> x >= y)
        | EEq(a, b) -> VBool(go a = go b)
        | ELogic(op, a, b) ->
            match op with
            | OAnd -> VBool(asBool a && asBool b) // && and || short-circuit, as guards do in proofs
            | OOr -> VBool(asBool a || asBool b)
            | OImplies -> VBool(not (asBool a) || asBool b)
            | OIff -> VBool(asBool a = asBool b)
        | EIf(c, a, b) ->
            let v = asBool c
            taken.Add((e.Span, v)) |> ignore
            if v then go a else go b
        | EQuant(q, name, lo, hi, body) ->
            let l, h = asInt lo, asInt hi
            if h - l > maxRange then raise (CannotEvaluate "quantifier range too large")
            let values = if h <= l then Seq.empty else seq { for i in 0 .. int (h - l) - 1 -> l + BigInteger i }
            let test (i: BigInteger) = match ev.Expr(body, env.Add(name, VInt i)) with VBool b -> b | _ -> false
            match q with
            | Syntax.Forall -> VBool(Seq.forall test values)
            | Syntax.Exists -> VBool(Seq.exists test values)
        | EConvert x when isBounded e.Ty -> ev.Fitting(e, asInt x)
        | EConvert x ->
            match go x with
            | VChar c -> VInt(BigInteger c)
            | VInt n when isScalar n -> VChar(int n)
            | VInt _ when checking -> raise (Violation("the argument of char_of is a Unicode scalar value", e.Span))
            | _ -> raise (CannotEvaluate "char_of of a value that is not a scalar value")
        | EToNat x ->
            let v = go x
            match v with
            | VInt n when checking && n.Sign < 0 -> raise (Violation("value is a nat (>= 0)", e.Span))
            | _ -> v

    /// A result in code of a bounded type must fit: running it is a real execution, so leaving the
    /// bounds is a confirmed counterexample.
    member ev.Fitting(e: TExpr, n: BigInteger) : Value =
        match boundsOf e.Ty with
        | Some(lo, hi) when n < lo || n > hi ->
            let what = match e.Kind with EConvert _ -> "the value" | _ -> "the result"
            if checking then raise (Violation(what + " fits in " + tyText e.Ty, e.Span))
            raise (CannotEvaluate "a result out of its bounds")
        | _ -> VInt n

    /// Is the value of the expected type (a nat is >= 0, recursively)?
    member ev.Fits(t: Ty, v: Value) : bool =
        match t, v with
        | TyNat, VInt n -> n.Sign >= 0
        | TyChar, VChar c -> isScalar (BigInteger c)
        | TyData d, VData(name, xs) ->
            d.DataCases |> List.exists (fun c -> c.CaseName = name && c.Fields.Length = xs.Length && List.forall2 (fun (_, t) x -> ev.Fits(t, x)) c.Fields xs)
        | TyInt, VInt _ -> true
        | (TyI32 | TyI64), VInt n -> (let lo, hi = (boundsOf t).Value in lo <= n && n <= hi)
        | TyBool, VBool _ -> true
        | TySeq e, VSeq xs -> xs |> List.forall (fun x -> ev.Fits(e, x))
        | TyTuple ts, VTuple xs when ts.Length = xs.Length -> List.forall2 (fun t x -> ev.Fits(t, x)) ts xs
        | TyMap(kt, vt), VMap entries -> entries |> List.forall (fun (k, x) -> ev.Fits(kt, k) && ev.Fits(vt, x))
        | TySet t, VSet xs -> xs |> List.forall (fun x -> ev.Fits(t, x))
        | _ -> false

    /// An operation on a map or a set. A read of a key that is not there is a broken obligation.
    member private ev.Collection(e: TExpr, op: ColOp, args: TExpr list, env: Map<string, Value>) : Value =
        let go x = ev.Expr(x, env)
        // a change walks the collection: it costs one step in eight entries, so that a loop that builds a
        // big one is stopped by the limit of a run, as a loop that counts is
        let charge (n: int) =
            steps <- steps + n / 8
            if steps > stepLimit then raise (CannotEvaluate "too many steps")
        let entries x = match go x with VMap m -> (charge m.Length; m) | _ -> raise (CannotEvaluate "not a map")
        let items x = match go x with VSet s -> (charge s.Length; s) | _ -> raise (CannotEvaluate "not a set")
        match op, args with
        | MapOf, [ s ] ->
            match go s with
            | VSeq pairs -> VMap(pairs |> List.fold (fun m p -> match p with VTuple [ k; v ] -> putEntry m k v | _ -> raise (CannotEvaluate "not a pair")) [])
            | _ -> raise (CannotEvaluate "not a sequence")
        | SetOf, [ s ] ->
            match go s with
            | VSeq xs -> VSet(xs |> List.fold addElement [])
            | _ -> raise (CannotEvaluate "not a sequence")
        | Put, [ m; k; v ] -> VMap(putEntry (entries m) (go k) (go v))
        | MapRemove, [ m; k ] -> (let key = go k in VMap(entries m |> List.filter (fun (k', _) -> compareValue k' key <> 0)))
        | SetAdd, [ s; x ] -> VSet(addElement (items s) (go x))
        | SetRemove, [ s; x ] -> (let key = go x in VSet(items s |> List.filter (fun y -> compareValue y key <> 0)))
        | Keys, [ m ] -> VSet(entries m |> List.map fst)
        | Sorted, [ s ] -> VSeq(items s)
        | Size, [ x ] -> VInt(BigInteger(sizeOf (go x)))
        | Has, [ c; k ] ->
            let key = go k
            match go c with
            | VMap m -> VBool(m |> List.exists (fun (k', _) -> compareValue k' key = 0))
            | VSet s -> VBool(s |> List.exists (fun y -> compareValue y key = 0))
            | _ -> raise (CannotEvaluate "not a map or a set")
        | Get, [ m; k ] ->
            let key = go k
            match entries m |> List.tryFind (fun (k', _) -> compareValue k' key = 0) with
            | Some(_, v) -> v
            | None -> ev.Fail("key in map", e.Span, "key not in map")
        | Union, [ a; b ] -> VSet(items b |> List.fold addElement (items a))
        | Inter, [ a; b ] -> (let sb = items b in VSet(items a |> List.filter (fun x -> sb |> List.exists (fun y -> compareValue x y = 0))))
        | Diff, [ a; b ] -> (let sb = items b in VSet(items a |> List.filter (fun x -> not (sb |> List.exists (fun y -> compareValue x y = 0)))))
        | Subset, [ a; b ] -> (let sb = items b in VBool(items a |> List.forall (fun x -> sb |> List.exists (fun y -> compareValue x y = 0))))
        | _ -> raise (CannotEvaluate "an operation on a map or a set that does not fit")

    /// Does this boolean expression hold? None when it cannot be computed.
    member ev.Holds(e: TExpr, env: Map<string, Value>) : bool option =
        try
            match ev.Expr(e, env) with
            | VBool b -> Some b
            | _ -> None
        with CannotEvaluate _ -> None

    /// A property checked while running: false is a broken obligation; not computable stops the run.
    member private ev.Require(e: TExpr, env: Map<string, Value>, label: string, span: Quod.Syntax.Span) =
        // the label says what must hold; when it cannot be computed, the message says that nothing was decided
        let value = try Choice1Of2(ev.Expr(e, env)) with CannotEvaluate why -> Choice2Of2 why
        match value with
        | Choice1Of2(VBool true) -> ()
        | Choice1Of2(VBool false) -> raise (Violation(label, span))
        | Choice1Of2 _ -> raise (CannotEvaluate("could not check that " + label + ": it is not a bool here"))
        | Choice2Of2 why -> raise (CannotEvaluate("could not check that " + label + " (not decided either way): " + why))

    member private ev.Int(e: TExpr, env: Map<string, Value>) : BigInteger =
        match ev.Expr(e, env) with
        | VInt n -> n
        | _ -> raise (CannotEvaluate "not an int")

    /// Run a block; the variables it declares end with it, the assignments it makes stay.
    member private ev.Block(items: TStmt list, env: Map<string, Value>) : Map<string, Value> =
        let after = items |> List.fold (fun en s -> ev.Stmt(s, en)) env
        env |> Map.map (fun name _ -> after.[name])

    member private ev.Stmt(s: TStmt, env: Map<string, Value>) : Map<string, Value> =
        steps <- steps + 1
        if steps > stepLimit then raise (CannotEvaluate "too many steps")
        match s.Kind with
        // a program that runs has its proofs erased, as in the generated code: they were proved,
        // and re-evaluating them costs more than the program (an invariant over a model, a lemma
        // that recurses a thousand times)
        | SLet(_, name, _, _) when runsStatements && isLemmaBinding name -> env
        | SAssert _ when runsStatements -> env
        | SLet(_, name, _, value) | SAssign(name, value) -> env.Add(name, ev.Expr(value, env))
        | SAssert e ->
            ev.Require(e, env, "assertion", s.Span)
            env
        | SReturn e -> raise (Returned(ev.Expr(e, env), s.Span))
        | SIf(c, a, b) ->
            match ev.Expr(c, env) with
            | VBool v ->
                taken.Add((s.Span, v)) |> ignore
                ev.Block((if v then a else b), env)
            | _ -> raise (CannotEvaluate "not a bool")
        | SWhile(cond, _, _, body) when runsStatements ->
            let mutable en = env
            let test () =
                match ev.Expr(cond, en) with
                | VBool b -> b
                | _ -> raise (CannotEvaluate "not a bool")
            while test () do
                en <- ev.Block(body, en)
            en
        | SWhile(cond, invs, dec, body) ->
            let numbered = List.zip invs [ 1 .. invs.Length ]
            for (inv, k) in numbered do
                ev.Require(inv, env, "invariant #" + string k + " `" + Printer.exprText (toSyntax inv) + "` holds on entry to the loop", inv.Span)
            let mutable en = env
            let test () =
                match ev.Expr(cond, en) with
                | VBool b -> b
                | _ -> raise (CannotEvaluate "not a bool")
            while test () do
                let m0 = ev.Int(dec, en)
                if m0.Sign < 0 then raise (Violation("loop measure (decreases) is >= 0", dec.Span))
                en <- ev.Block(body, en)
                for (inv, k) in numbered do
                    ev.Require(inv, en, "invariant #" + string k + " `" + Printer.exprText (toSyntax inv) + "` is preserved by the loop body", inv.Span)
                if not (ev.Int(dec, en) < m0) then raise (Violation("loop measure (decreases) gets smaller", dec.Span))
            en

    /// Run a function on arguments (in checking mode: every obligation of its body is checked on
    /// the way, and its postconditions at the return). Its requires are the caller's business.
    member ev.Run(f: TFn, args: Value list) : Value =
        depth <- depth + 1
        let mutable pushed = false
        try
            if deepest () then raise (tooDeep f.Name)
            let env = List.zip (f.Params |> List.map (fun p -> p.Name)) args |> Map.ofList
            if checking then
                let measure =
                    match f.Decreases with
                    | Some d -> (match ev.Expr(d, env) with VInt _ | VTuple _ as m -> Some m | _ -> None)
                    | None -> None
                running <- (f, measure) :: running
                pushed <- true
            let result, span =
                match f.Body with
                | TExprBody body -> ev.Expr(body, env), body.Span
                | TStmtBody items ->
                    try
                        items |> List.fold (fun en s -> ev.Stmt(s, en)) env |> ignore
                        raise (CannotEvaluate "no return")
                    with Returned(v, span) -> v, span
            if checking then
                checkedResult <- Some result
                for (ens, k) in List.zip f.Ensures [ 1 .. f.Ensures.Length ] do
                    ev.Require(ens, env.Add("result", result), "postcondition (ensures #" + string k + ")", span)
                for (p, k) in List.zip f.Properties [ 1 .. f.Properties.Length ] do
                    ev.Require(p, env.Add("result", result), "property #" + string k, span)
            result
        finally
            if pushed then running <- running.Tail
            depth <- depth - 1

    /// Steps taken so far (statements run); reset to bound one run.
    member _.ResetSteps() = steps <- 0

    /// The work done since ResetSteps.
    member _.Steps = steps

    /// A run is stopped past this much work: the search for counterexamples must not take minutes.
    member _.StepLimit with get () = stepLimit and set (n: int) = stepLimit <- n