/// Sealed contracts (spec/kernel.md): a person records the contract of a function in `contracts.lock`, and from then
/// on a program whose contract differs is refused before anything is proved. When an agent writes both the code and its
/// contract, the shortest way to a green check is to weaken the contract; a seal makes that an error that names the clause.
///
/// What is recorded is the contract as text, not a hash: it can be read in a review and in `git diff`, and it lets the
/// error say what changed. A contract means what the functions it calls mean, so the definition of every function of the
/// program that a contract calls, directly or through another, is part of the entry (the standard library is not: it comes
/// with the binary).
///
/// What a seal cannot do, and the reference says: it cannot stop an agent that can write `contracts.lock` from changing it.
/// It makes the change visible (one file more in a review, a CODEOWNERS rule, a folder the agent cannot write).
module Quod.Seal

open System
open System.IO
open Quod.Syntax
open Quod.Diagnostics

/// The name of the lock file, looked for next to the program.
let lockName = "contracts.lock"

/// A sealed function: the file it is in (relative to the lock, with `/`), its name, and its contract as lines: the
/// signature, then each clause, then the definitions it uses.
type Entry = { File: string; Fn: string; Lines: string list }

// --- what a contract calls ------------------------------------------------------------------------------

let rec private callsIn (e: Expr) : string list =
    match e.Kind with
    | Call(f, args) -> f :: List.collect callsIn args
    | SeqLit xs | TupleLit xs -> List.collect callsIn xs
    | Index(a, b) | Binary(_, a, b) | Member(a, b) -> callsIn a @ callsIn b
    | Slice(a, b, c) -> callsIn a @ List.collect callsIn (Option.toList b) @ List.collect callsIn (Option.toList c)
    | Proj(a, _) | Field(a, _) | Unary(_, a) -> callsIn a
    | Match(a, arms) -> callsIn a @ (arms |> List.collect (fun m -> callsIn m.Body))
    | IfExpr(a, b, c) -> callsIn a @ callsIn b @ callsIn c
    | Quant(_, _, a, b, c) -> callsIn a @ callsIn b @ callsIn c
    | QuantIn(_, _, a, b) -> callsIn a @ callsIn b
    | _ -> []

let rec private callsInStmt (s: Stmt) : string list =
    match s.Kind with
    | Let(_, _, _, v) | Assign(_, v) | Assert v | Return v | FinalExpr v -> callsIn v
    | IfStmt(c, a, b) -> callsIn c @ List.collect callsInStmt a @ List.collect callsInStmt (defaultArg b [])
    | While(c, invs, d, body) -> callsIn c @ List.collect callsIn invs @ List.collect callsIn (Option.toList d) @ List.collect callsInStmt body
    | Use(name, args) -> name :: List.collect callsIn args

let private callsOfFn (f: FnDecl) : string list =
    let body =
        match f.Body with
        | ExprBody e -> callsIn e
        | StmtBody items -> List.collect callsInStmt items
    List.collect callsIn f.Requires @ List.collect callsIn f.Ensures
    @ (f.Loose |> Option.map (fun l -> callsIn l.Relation) |> Option.defaultValue [])
    @ List.collect callsIn (Option.toList f.Decreases) @ body

// --- the contract of a function, as lines ------------------------------------------------------------------

/// The signature and the clauses of a function, in the printer's form (spacing, comments and the order of nothing else matter).
let private contractLines (f: FnDecl) : string list =
    (Printer.fnText f).Split('\n')
    |> Array.takeWhile (fun l -> l <> "{")
    |> Array.filter (fun l -> not (l.StartsWith "  decreases "))
    |> List.ofArray

/// The block of a function: its contract, then the definition of each function of the program that the contract uses (`user`
/// says which are the program's: the standard library is not).
let block (fns: Map<string, FnDecl>) (user: string -> bool) (f: FnDecl) : string list =
    let clauses = List.collect callsIn f.Requires @ List.collect callsIn f.Ensures @ (f.Loose |> Option.map (fun l -> callsIn l.Relation) |> Option.defaultValue [])
    let rec close (seen: Set<string>) (todo: string list) =
        match todo with
        | [] -> seen
        | g :: rest when seen.Contains g || g = f.Name || not (fns.ContainsKey g) || not (user g) -> close seen rest
        | g :: rest -> close (seen.Add g) (callsOfFn fns.[g] @ rest)
    let used = close Set.empty clauses |> Set.toList |> List.sort
    let definitions =
        [ for g in used do
              let lines = (Printer.fnText fns.[g]).TrimEnd('\n').Split('\n') |> List.ofArray
              yield "  uses " + List.head lines
              for l in List.tail lines do yield "    " + l ]
    contractLines f @ definitions

// --- the lock file -------------------------------------------------------------------------------------------

let private header =
    [ "quod-lock 1"
      "# The sealed contracts of this program. A person writes this file with `quod seal`; an agent reads it and does not change it."
      "# A function whose contract no longer matches is refused before anything is proved." ]

/// The entries of a lock file: `file NAME` opens a file, `fn ...` (at the left) a function, the lines that are indented are its block.
let parse (text: string) : Entry list =
    let entries = ResizeArray<Entry>()
    let mutable file = ""
    let mutable current: (string * ResizeArray<string>) option = None
    let flush () =
        match current with
        | Some(name, lines) -> entries.Add { File = file; Fn = name; Lines = List.ofSeq lines }
        | None -> ()
        current <- None
    for raw in text.Replace("\r\n", "\n").Split('\n') do
        if raw.StartsWith "file " then
            flush ()
            file <- raw.Substring(5).Trim()
        elif raw.StartsWith "fn " then
            flush ()
            let name = raw.Substring(3)
            let name = match name.IndexOf '(' with -1 -> name | k -> name.Substring(0, k)
            current <- Some(name.Trim(), ResizeArray [ raw ])
        elif raw.StartsWith " " then
            match current with
            | Some(_, lines) -> lines.Add raw
            | None -> ()
        // "quod-lock 1", a comment, a blank line: nothing
    flush ()
    List.ofSeq entries

/// The lock as text: by file, then by function.
let render (entries: Entry list) : string =
    let sb = Text.StringBuilder()
    for h in header do sb.Append(h).Append('\n') |> ignore
    for file, group in entries |> List.groupBy (fun e -> e.File) |> List.sortBy fst do
        sb.Append('\n').Append("file ").Append(file).Append('\n') |> ignore
        for e in group |> List.sortBy (fun e -> e.Fn) do
            for l in e.Lines do sb.Append(l).Append('\n') |> ignore
    sb.ToString()

let read (path: string) : Entry list = if File.Exists path then parse (File.ReadAllText path) else []

let write (path: string) (entries: Entry list) = File.WriteAllText(path, render entries, Text.UTF8Encoding(false))

/// The lock that applies to a program: the one that was named, or `contracts.lock` next to the file.
let lockPathOf (explicit: string option) (file: string) : string option =
    match explicit with
    | Some p -> Some(Path.GetFullPath p)
    | None ->
        let next = Path.Combine(Path.GetDirectoryName(Path.GetFullPath file), lockName)
        if File.Exists next then Some next else None

/// A file as the lock names it: relative to the folder of the lock, with `/`.
let relativeTo (lockPath: string) (file: string) =
    Path.GetRelativePath(Path.GetDirectoryName lockPath, Path.GetFullPath file).Replace('\\', '/')

// --- what the program has ----------------------------------------------------------------------------------------

/// The blocks of every function of the program that has a user file: (file, function, its declaration, its block).
let currentBlocks (lockPath: string) (prog: Program) (files: Map<string, string>) (rootFile: string) : (Entry * FnDecl) list =
    let fns = prog.Fns |> List.map (fun f -> f.Name, f) |> Map.ofList
    let fileOf (name: string) =
        match Modules.split name with
        | Some m, _ -> (match files.TryFind m with Some p when not (p.StartsWith "stdlib/") -> Some p | _ -> None)
        | None, _ -> Some rootFile
    let user (name: string) = (fileOf name).IsSome
    [ for f in prog.Fns do
          if not f.IsLemma then
              match fileOf f.Name with
              | Some p -> yield { File = relativeTo lockPath p; Fn = f.Name; Lines = block fns user f }, f
              | None -> () ]

// --- the diagnostics ---------------------------------------------------------------------------------------------

let private clausesOf (kind: string) (lines: string list) =
    lines |> List.filter (fun l -> l.StartsWith("  " + kind + " ")) |> List.map (fun l -> l.Substring(3 + kind.Length))

/// What differs between a sealed block and the one the program has, as sentences.
let describe (sealed': string list) (now: string list) : string list =
    let sig' (ls: string list) = ls |> List.tryHead |> Option.defaultValue ""
    let changes = ResizeArray<string>()
    if sig' sealed' <> sig' now then changes.Add("the signature changed: `" + sig' sealed' + "` became `" + sig' now + "`")
    for kind in [ "requires"; "ensures" ] do
        let a, b = clausesOf kind sealed', clausesOf kind now
        // clauses are matched by their text first: removing #2 of three is "#2 removed", not "#2 changed, #3 removed".
        // What is left on each side, in order, is paired as changed; the rest is removed or added.
        let unmatched (xs: string list) (ys: string list) =
            let pool = ResizeArray ys
            [ for i, x in List.indexed xs do
                  let k = pool.IndexOf x
                  if k >= 0 then pool.RemoveAt k else yield i, x ]
        let gone, fresh = unmatched a b, unmatched b a
        let paired = min gone.Length fresh.Length
        for (i, x), (_, y) in List.zip (List.take paired gone) (List.take paired fresh) do
            changes.Add(kind + " #" + string (i + 1) + " changed: `" + x + "` became `" + y + "`")
        for i, x in List.skip paired gone do
            changes.Add(kind + " #" + string (i + 1) + " removed: `" + x + "`")
        for j, y in List.skip paired fresh do
            if kind = "ensures" then
                changes.Add("ensures #" + string (j + 1) + " added: `" + y + "` (a stronger contract is proposed to the person who holds the seal, it is not written in place)")
            else changes.Add(kind + " #" + string (j + 1) + " added: `" + y + "`")
        if gone.IsEmpty && fresh.IsEmpty && a <> b then
            changes.Add("the " + kind + " clauses are in another order: put them back as sealed")
    let loose (ls: string list) = ls |> List.filter (fun l -> l.StartsWith "  loose ") |> List.tryHead
    if loose sealed' <> loose now then
        changes.Add("the `loose` changed: " + (match loose sealed' with Some l -> "`" + l.Trim() + "`" | None -> "none") + " became " + (match loose now with Some l -> "`" + l.Trim() + "`" | None -> "none"))
    // the definitions that the contract uses, by function: `  uses fn name(...)` and the lines indented under it
    let definitions (ls: string list) : (string * string) list =
        let result = ResizeArray<string * Text.StringBuilder>()
        for l in ls do
            if l.StartsWith "  uses fn " then
                let name = l.Substring 10
                let name = match name.IndexOf '(' with -1 -> name | k -> name.Substring(0, k)
                result.Add((name.Trim(), Text.StringBuilder().Append(l).Append('\n')))
            elif l.StartsWith "    " && result.Count > 0 then (snd result.[result.Count - 1]).Append(l).Append('\n') |> ignore
        [ for name, text in result -> name, text.ToString() ]
    let a, b = definitions sealed', definitions now
    let names = (a |> List.map fst) @ (b |> List.map fst) |> List.distinct
    for name in names do
        match List.tryFind (fun (n, _) -> n = name) a, List.tryFind (fun (n, _) -> n = name) b with
        | Some(_, x), Some(_, y) when x <> y -> changes.Add("the definition of `" + name + "`, which the contract calls, changed: the contract says something else")
        | Some _, None -> changes.Add("`" + name + "`, which the contract called, is gone or no longer called by it")
        | None, Some _ -> changes.Add("the contract now calls `" + name + "`")
        | _ -> ()
    List.ofSeq changes

/// The errors of a program against a lock: for each sealed function of a file that the program has, it is there and its
/// contract is the one that was sealed.
let diagnose (lockPath: string) (entries: Entry list) (prog: Program) (files: Map<string, string>) (rootFile: string) : Diagnostic list =
    let now = currentBlocks lockPath prog files rootFile
    let filesOfProgram = now |> List.map (fun (e, _) -> e.File) |> Set.ofList |> Set.add (relativeTo lockPath rootFile)
    let fileOf (rel: string) = Path.Combine(Path.GetDirectoryName lockPath, rel)
    let hint = "a sealed contract is not changed from here: propose a stronger one to the person who holds the seal (`quod seal`), and make the code meet the contract as it is (lock: " + lockPath + ")"
    [ for e in entries do
          if filesOfProgram.Contains e.File then
              match now |> List.tryFind (fun (c, _) -> c.File = e.File && c.Fn = e.Fn) with
              | None ->
                  yield { File = fileOf e.File; Span = { Start = { Line = 1; Col = 1 }; End = { Line = 1; Col = 1 } }; Kind = "contract"
                          Status = "sealed-removed"; Severity = Error; Fn = Some e.Fn; Property = None; Counterexample = []
                          Reason = None; Evidence = None
                          Message = "sealed contract: '" + e.Fn + "' was sealed in " + e.File + " and is no longer there: removing a function drops its contract. " + hint }
              | Some(c, f) when c.Lines <> e.Lines ->
                  let what = describe e.Lines c.Lines
                  yield { File = fileOf e.File; Span = f.Span; Kind = "contract"
                          Status = "sealed-changed"; Severity = Error; Fn = Some e.Fn; Property = None; Counterexample = []
                          Reason = None; Evidence = None
                          Message = "sealed contract changed in '" + e.Fn + "': " + String.Join("; ", what) + ". " + hint }
              | _ -> () ]

/// How many sealed contracts apply to the program: the entries of the lock for its files.
let sealedCount (lockPath: string) (entries: Entry list) (prog: Program) (files: Map<string, string>) (rootFile: string) : int =
    let now = currentBlocks lockPath prog files rootFile
    let filesOfProgram = now |> List.map (fun (e, _) -> e.File) |> Set.ofList |> Set.add (relativeTo lockPath rootFile)
    entries |> List.filter (fun e -> filesOfProgram.Contains e.File) |> List.length

/// What `quod seal` records for a program: the functions with an `ensures` that are not private, or those named. The entries of the
/// lock that stay are the others (other files, functions not sealed this time).
let seal (lockPath: string) (existing: Entry list) (prog: Program) (files: Map<string, string>) (rootFile: string) (named: string list) (removed: string list) : Entry list * string list =
    let now = currentBlocks lockPath prog files rootFile
    let chosen =
        now |> List.filter (fun (e, f) ->
            if named.IsEmpty then not f.Ensures.IsEmpty && not f.IsPrivate else List.contains e.Fn named)
        |> List.map fst
    let missing = named |> List.filter (fun n -> not (now |> List.exists (fun (e, _) -> e.Fn = n)))
    let key (e: Entry) = e.File, e.Fn
    let replaced = chosen |> List.map key |> Set.ofList
    let kept =
        existing |> List.filter (fun e -> not (replaced.Contains(key e)) && not (List.contains e.Fn removed))
    kept @ chosen, missing
