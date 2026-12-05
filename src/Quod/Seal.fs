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
    | With(a, fs) -> callsIn a @ (fs |> List.collect (snd >> callsIn))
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
    | MatchStmt(x, arms) -> callsIn x @ (arms |> List.collect (fun a -> List.collect callsInStmt a.ArmBody))

let private callsOfFn (f: FnDecl) : string list =
    let body =
        match f.Body with
        | ExprBody e -> callsIn e
        | StmtBody items -> List.collect callsInStmt items
    List.collect callsIn f.Requires @ List.collect callsIn f.Ensures @ List.collect callsIn f.Properties
    @ (f.Loose |> Option.map (fun l -> callsIn l.Relation) |> Option.defaultValue [])
    @ List.collect callsIn (Option.toList f.Decreases) @ body

// --- the contract of a function, as lines ------------------------------------------------------------------

/// The signature and the clauses of a function, in the printer's form (spacing, comments and the order of nothing else matter).
let private contractLines (f: FnDecl) : string list =
    (Printer.fnText f).Split('\n')
    |> Array.takeWhile (fun l -> l <> "{")
    |> Array.filter (fun l -> not (l.StartsWith "  decreases "))
    |> List.ofArray

// --- names as a file writes them ------------------------------------------------------------------------------

/// The names of a module, as its own file writes them: once a program is loaded, the functions, types and cases of an
/// imported module `m` are named `m.x`, while those of the file that was checked are not. The lock holds a contract as its
/// file writes it, so that sealing `rules.quod` alone and checking a program that imports it speak of the same text.
let private strip (prefix: string) (name: string) = if name.StartsWith prefix then name.Substring prefix.Length else name

let rec private renameType (r: string -> string) (t: TypeExpr) : TypeExpr =
    match t with
    | TSeq e -> TSeq(renameType r e)
    | TMap(k, v) -> TMap(renameType r k, renameType r v)
    | TSet e -> TSet(renameType r e)
    | TTuple ts -> TTuple(List.map (renameType r) ts)
    | TNamed(n, args) -> TNamed(r n, List.map (renameType r) args)
    | other -> other

let rec private renameExpr (r: string -> string) (e: Expr) : Expr =
    let go = renameExpr r
    let kind =
        match e.Kind with
        | IntLit _ | BoolLit _ | CharLit _ | StrLit _ | Var _ | Result -> e.Kind
        | SeqLit xs -> SeqLit(List.map go xs)
        | TupleLit xs -> TupleLit(List.map go xs)
        | Index(a, b) -> Index(go a, go b)
        | Slice(a, b, c) -> Slice(go a, Option.map go b, Option.map go c)
        | Proj(a, k) -> Proj(go a, k)
        | Field(a, n) -> Field(go a, n)
        | With(a, fs) -> With(go a, fs |> List.map (fun (n, v) -> n, go v))
        | Match(a, arms) -> Match(go a, arms |> List.map (fun x -> { x with Case = Option.map r x.Case; Body = go x.Body }))
        | Call(f, args) -> Call(r f, List.map go args)
        | Unary(op, a) -> Unary(op, go a)
        | Binary(op, a, b) -> Binary(op, go a, go b)
        | IfExpr(a, b, c) -> IfExpr(go a, go b, go c)
        | Quant(q, v, a, b, c) -> Quant(q, v, go a, go b, go c)
        | Member(a, b) -> Member(go a, go b)
        | QuantIn(q, v, a, b) -> QuantIn(q, v, go a, go b)
    { e with Kind = kind }

let rec private renameStmt (r: string -> string) (s: Stmt) : Stmt =
    let e = renameExpr r
    let block = List.map (renameStmt r)
    let kind =
        match s.Kind with
        | Let(m, n, t, v) -> Let(m, n, Option.map (renameType r) t, e v)
        | Assign(n, v) -> Assign(n, e v)
        | IfStmt(c, a, b) -> IfStmt(e c, block a, Option.map block b)
        | While(c, invs, d, b) -> While(e c, List.map e invs, Option.map e d, block b)
        | Assert x -> Assert(e x)
        | Return x -> Return(e x)
        | FinalExpr x -> FinalExpr(e x)
        | Use(f, args) -> Use(r f, List.map e args)
        | MatchStmt(x, arms) -> MatchStmt(e x, arms |> List.map (fun a -> { a with ArmCase = Option.map r a.ArmCase; ArmBody = block a.ArmBody }))
    { s with Kind = kind }

/// A function with every name of its module `m` written as the module's file writes it (without `m.`).
let private localize (m: string option) (f: FnDecl) : FnDecl =
    match m with
    | None -> f
    | Some m ->
        let r = strip (m + ".")
        let e = renameExpr r
        { f with
            Name = r f.Name
            RunBy = Option.map r f.RunBy
            Params = f.Params |> List.map (fun p -> { p with Type = renameType r p.Type })
            Ret = renameType r f.Ret
            Requires = List.map e f.Requires
            Ensures = List.map e f.Ensures
            Properties = List.map e f.Properties
            Loose = f.Loose |> Option.map (fun l -> { l with Relation = e l.Relation })
            Decreases = Option.map e f.Decreases
            Body = (match f.Body with ExprBody x -> ExprBody(e x) | StmtBody items -> StmtBody(List.map (renameStmt r) items)) }

/// The module a function of the loaded program belongs to, if it is not the file that was checked.
let private moduleOf (name: string) = fst (Modules.split name)

/// The block of a function: its contract, then the definition of each function of the program that the contract uses (`user`
/// says which are the program's: the standard library is not). Names are written as the function's own file writes them.
let block (fns: Map<string, FnDecl>) (user: string -> bool) (f: FnDecl) : string list =
    let own = localize (moduleOf f.Name)
    let clauses = List.collect callsIn f.Requires @ List.collect callsIn f.Ensures @ List.collect callsIn f.Properties @ (f.Loose |> Option.map (fun l -> callsIn l.Relation) |> Option.defaultValue [])
    let rec close (seen: Set<string>) (todo: string list) =
        match todo with
        | [] -> seen
        | g :: rest when seen.Contains g || g = f.Name || not (fns.ContainsKey g) || not (user g) -> close seen rest
        | g :: rest -> close (seen.Add g) (callsOfFn fns.[g] @ rest)
    let used = close Set.empty clauses |> Set.toList |> List.sortBy (fun g -> (own fns.[g]).Name)
    let definitions =
        [ for g in used do
              let lines = (Printer.fnText (own fns.[g])).TrimEnd('\n').Split('\n') |> List.ofArray
              yield "  uses " + List.head lines
              for l in List.tail lines do yield "    " + l ]
    contractLines (own f) @ definitions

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
              | Some p -> yield { File = relativeTo lockPath p; Fn = snd (Modules.split f.Name); Lines = block fns user f }, f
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
            changes.Add(kind + " #" + string (j + 1) + " added: `" + y + "`")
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

// --- proposals -------------------------------------------------------------------------------------------------

/// A sealed function whose clauses changed, and nothing else: the program proposes another contract. The compiler proves
/// that it refines the sealed one with the lemmas, which are checked with the program: the sealed requires imply the new
/// ones (callers are asked nothing more), and under them the new ensures imply the sealed ones (nothing that was
/// guaranteed is lost). The code itself is proved against the new contract, as any function.
type Proposal =
    { Fn: string
      /// what changed, as `describe` says it
      Changes: string list
      /// the lemma that proves the sealed requires imply the new ones, if the new ones say anything
      RequiresLemma: string option
      /// the lemma that proves the new ensures imply the sealed ones, if the sealed ones say anything
      EnsuresLemma: string option
      /// the sealed clauses, by kind, to name them in a message
      SealedRequires: string list
      SealedEnsures: string list
      Lemmas: FnDecl list }

/// The name of the value that stands for the result in a refinement lemma: two underscores are reserved to the compiler.
let private resultName = "result__"

let rec private withResult (e: Expr) : Expr =
    let go = withResult
    let kind =
        match e.Kind with
        | Result -> Var resultName
        | IntLit _ | BoolLit _ | CharLit _ | StrLit _ | Var _ -> e.Kind
        | SeqLit xs -> SeqLit(List.map go xs)
        | TupleLit xs -> TupleLit(List.map go xs)
        | Index(a, b) -> Index(go a, go b)
        | Slice(a, b, c) -> Slice(go a, Option.map go b, Option.map go c)
        | Proj(a, k) -> Proj(go a, k)
        | Field(a, n) -> Field(go a, n)
        | With(a, fs) -> With(go a, fs |> List.map (fun (n, v) -> n, go v))
        | Match(a, arms) -> Match(go a, arms |> List.map (fun x -> { x with Body = go x.Body }))
        | Call(f, args) -> Call(f, List.map go args)
        | Unary(op, a) -> Unary(op, go a)
        | Binary(op, a, b) -> Binary(op, go a, go b)
        | IfExpr(a, b, c) -> IfExpr(go a, go b, go c)
        | Quant(q, v, a, b, c) -> Quant(q, v, go a, go b, go c)
        | Member(a, b) -> Member(go a, go b)
        | QuantIn(q, v, a, b) -> QuantIn(q, v, go a, go b)
    { e with Kind = kind }

/// The lines of a block that are its contract (signature and clauses), and those that are the definitions it uses.
let private parts (lines: string list) =
    lines |> List.partition (fun l -> not (l.StartsWith "  uses ") && not (l.StartsWith "    "))

/// The proposal a changed sealed function makes, or None when the change is not one a proposal can make: the signature,
/// or a definition that the contract calls, changed (the old and the new contract would not speak of the same things), or
/// the function is generic, or the sealed clauses cannot be read back.
let private proposalOf (lockPath: string) (names: Set<string>) (sealedLines: string list) (nowLines: string list) (f: FnDecl) : Proposal option =
    let sealedContract, sealedUses = parts sealedLines
    let nowContract, nowUses = parts nowLines
    if not f.TypeParams.IsEmpty || f.IsLemma || sealedUses <> nowUses || List.tryHead sealedContract <> List.tryHead nowContract then None
    else
        try
            // the lock writes the names of the function's own module without `m.`; the loaded program with it
            let qualify =
                match moduleOf f.Name with
                | Some m -> fun (n: string) -> if not (n.Contains ".") && names.Contains(m + "." + n) then m + "." + n else n
                | None -> id
            let read (kind: string) =
                clausesOf kind sealedContract |> List.map (fun text -> text, renameExpr qualify (Parser.parseExpression lockPath text))
            let oldRequires, oldEnsures = read "requires", read "ensures"
            let modulePrefix = match Modules.split f.Name with Some m, _ -> m + "." | None, _ -> ""
            let baseName = snd (Modules.split f.Name)
            let lemma (kind: string) (pars: Param list) (requires: Expr list) (ensures: Expr list) =
                { Name = modulePrefix + baseName + "__sealed_" + kind; Params = pars; Ret = TBool; Requires = requires; Ensures = ensures
                  Properties = []; Loose = None; Decreases = None; Body = StmtBody []; IsLemma = true; RunBy = None; TypeParams = []
                  IsPrivate = false; Span = f.Span }
            let requiresLemma =
                if f.Requires.IsEmpty then None
                else Some(lemma "requires" f.Params (List.map snd oldRequires) f.Requires)
            let ensuresLemma =
                if oldEnsures.IsEmpty then None
                else
                    let result = { Name = resultName; Type = f.Ret; Span = f.Span }
                    Some(lemma "ensures" (f.Params @ [ result ]) (List.map snd oldRequires @ f.Requires @ List.map withResult f.Ensures)
                             (oldEnsures |> List.map (snd >> withResult)))
            Some { Fn = f.Name; Changes = describe sealedLines nowLines
                   RequiresLemma = requiresLemma |> Option.map (fun l -> l.Name)
                   EnsuresLemma = ensuresLemma |> Option.map (fun l -> l.Name)
                   SealedRequires = List.map fst oldRequires; SealedEnsures = List.map fst oldEnsures
                   Lemmas = Option.toList requiresLemma @ Option.toList ensuresLemma }
        with QuodError _ -> None

/// The errors of a program against a lock, and its proposals: for each sealed function of a file that the program has, it
/// is there, and its contract is the one that was sealed or a proposal (its clauses changed, nothing else).
let examine (lockPath: string) (entries: Entry list) (prog: Program) (files: Map<string, string>) (rootFile: string) : Diagnostic list * Proposal list =
    let now = currentBlocks lockPath prog files rootFile
    let filesOfProgram = now |> List.map (fun (e, _) -> e.File) |> Set.ofList |> Set.add (relativeTo lockPath rootFile)
    let fileOf (rel: string) = Path.Combine(Path.GetDirectoryName lockPath, rel)
    let names =
        Set.ofList ((prog.Fns |> List.map (fun f -> f.Name)) @ (prog.Types |> List.collect (fun t -> t.TypeName :: (t.TypeCases |> List.map fst))))
    let hint =
        "a sealed contract is not weakened from here: write a stronger one in its place, with the same signature and the same definitions "
        + "under it (it is then checked as a proposal), or make the code meet the contract as it is (lock: " + lockPath + ")"
    let results =
        [ for e in entries do
              if filesOfProgram.Contains e.File then
                  match now |> List.tryFind (fun (c, _) -> c.File = e.File && c.Fn = e.Fn) with
                  | None ->
                      yield Choice1Of2
                          { File = fileOf e.File; Span = { Start = { Line = 1; Col = 1 }; End = { Line = 1; Col = 1 } }; Kind = "contract"
                            Status = "sealed-removed"; Severity = Error; Fn = Some e.Fn; Property = None; Counterexample = []
                            Reason = None; Evidence = None
                            Message = "sealed contract: '" + e.Fn + "' was sealed in " + e.File + " and is no longer there: removing a function drops its contract. " + hint }
                  | Some(c, f) when c.Lines <> e.Lines ->
                      match proposalOf lockPath names e.Lines c.Lines f with
                      | Some p -> yield Choice2Of2 p
                      | None ->
                          let what = describe e.Lines c.Lines
                          yield Choice1Of2
                              { File = fileOf e.File; Span = f.Span; Kind = "contract"
                                Status = "sealed-changed"; Severity = Error; Fn = Some f.Name; Property = None; Counterexample = []
                                Reason = None; Evidence = None
                                Message = "sealed contract changed in '" + f.Name + "': " + String.Join("; ", what) + ". " + hint }
                  | _ -> () ]
    (results |> List.choose (function Choice1Of2 d -> Some d | _ -> None)), (results |> List.choose (function Choice2Of2 p -> Some p | _ -> None))

/// The errors of a program against a lock, proposals left aside (see `examine`).
let diagnose (lockPath: string) (entries: Entry list) (prog: Program) (files: Map<string, string>) (rootFile: string) : Diagnostic list =
    fst (examine lockPath entries prog files rootFile)

/// The diagnostics of a checked program, with its proposals settled: what the refinement lemmas found becomes an error of
/// the function that proposes, in words about the contracts (their warnings are dropped), and a proposal whose lemmas
/// are proved gets a warning: proved, not sealed yet.
let settle (lockPath: string) (rootFile: string) (proposals: Proposal list) (ds: Diagnostic list) : Diagnostic list =
    if proposals.IsEmpty then ds else
    let owner (d: Diagnostic) =
        proposals |> List.tryFind (fun p -> d.Fn.IsSome && (p.RequiresLemma = d.Fn || p.EnsuresLemma = d.Fn))
    let number (d: Diagnostic) =
        match d.Property with
        | Some prop ->
            let m = Text.RegularExpressions.Regex.Match(prop, @"ensures #(\d+)")
            if m.Success then Some(int m.Groups.[1].Value) else None
        | None -> None
    let rewrite (p: Proposal) (d: Diagnostic) =
        let isEnsures = p.EnsuresLemma = d.Fn
        let what =
            match number d with
            | Some k when isEnsures && k <= p.SealedEnsures.Length ->
                "sealed ensures #" + string k + " (`" + p.SealedEnsures.[k - 1] + "`) does not follow from the proposed contract"
                + (if d.Evidence = Some "run" || d.Evidence = Some "solver" then ": the proposed contract accepts the result below, which the sealed one refuses" else "")
            | Some k when not isEnsures ->
                "the proposed requires #" + string k + " does not follow from the sealed requires: a proposal may not ask more of the callers"
                + (if d.Evidence = Some "run" || d.Evidence = Some "solver" then " (the sealed requires accept the arguments below)" else "")
            | _ -> d.Message
        let verdict = if d.Status = "inconclusive" then "is not proved to refine" else "does not refine"
        { d with
            Fn = Some p.Fn
            Property = Some("refinement of the sealed contract")
            Counterexample = d.Counterexample |> List.map (fun (n, v) -> (if n = resultName then "result" else n), v)
            Message =
                "the proposed contract of '" + p.Fn + "' " + verdict + " the sealed one: " + what
                + ". A sealed contract is only made stronger: keep what it guarantees and add to it, or put it back as sealed (lock: " + lockPath + ")" }
    let rewritten =
        ds |> List.choose (fun d ->
            match owner d with
            | Some p when d.Severity = Error -> Some(rewrite p d)
            | Some _ -> None
            | None -> Some d)
    let failed = rewritten |> List.choose (fun d -> if d.Property = Some "refinement of the sealed contract" then d.Fn else None) |> Set.ofList
    let proved =
        [ for p in proposals do
              if not (failed.Contains p.Fn) then
                  let lemma = p.Lemmas |> List.tryHead
                  yield { File = rootFile; Span = (match lemma with Some l -> l.Span | None -> { Start = { Line = 1; Col = 1 }; End = { Line = 1; Col = 1 } })
                          Kind = "contract"; Status = "sealed-proposal"; Severity = Warning; Fn = Some p.Fn; Property = None; Counterexample = []
                          Reason = None; Evidence = None
                          Message =
                              "proposal: the contract of '" + p.Fn + "' differs from the sealed one (" + String.Join("; ", p.Changes)
                              + "), and it is proved to refine it: every caller keeps what the sealed contract guaranteed. It is not sealed yet: "
                              + "the person who holds the seal reads it, with its completeness verdict, and accepts it with `quod seal --accept` (lock: " + lockPath + ")" } ]
    rewritten @ proved

/// How many sealed contracts apply to the program (the entries of the lock for its files), and how many of them are
/// unchanged.
let sealedState (lockPath: string) (entries: Entry list) (prog: Program) (files: Map<string, string>) (rootFile: string) : int * int =
    let now = currentBlocks lockPath prog files rootFile
    let filesOfProgram = now |> List.map (fun (e, _) -> e.File) |> Set.ofList |> Set.add (relativeTo lockPath rootFile)
    let ours = entries |> List.filter (fun e -> filesOfProgram.Contains e.File)
    let unchanged = ours |> List.filter (fun e -> now |> List.exists (fun (c, _) -> c = e))
    unchanged.Length, ours.Length

/// The functions of the program that the lock seals.
let sealedNames (lockPath: string) (entries: Entry list) (prog: Program) (files: Map<string, string>) (rootFile: string) : Set<string> =
    let now = currentBlocks lockPath prog files rootFile
    now |> List.filter (fun (c, _) -> entries |> List.exists (fun e -> c.File = e.File && c.Fn = e.Fn)) |> List.map (fun (_, f) -> f.Name) |> Set.ofList

/// A contract that does not determine its result, when it is sealed: the advice to add clauses or a `loose` is a
/// proposal there, and the message says so (an agent that has not read about seals would otherwise stop, or weaken).
let annotate (sealedFns: Set<string>) (ds: Diagnostic list) : Diagnostic list =
    ds |> List.map (fun d ->
        match d.Fn with
        | Some f when d.Kind = "completeness" && d.Severity = Error && sealedFns.Contains f ->
            { d with
                Message =
                    d.Message + ". This contract is sealed: a stronger one is written in its place, keeping the sealed clauses and adding to them, "
                    + "and it is checked as a proposal that a person accepts (a `loose` is a change of the contract too: the person reads it the same way)" }
        | _ -> d)

/// What `quod seal` records for a program: the functions with an `ensures` that are not private, or those named. The entries of the
/// lock that stay are the others (other files, functions not sealed this time).
let seal (lockPath: string) (existing: Entry list) (prog: Program) (files: Map<string, string>) (rootFile: string) (named: string list) (removed: string list) : Entry list * string list =
    let now = currentBlocks lockPath prog files rootFile
    let chosen =
        now |> List.filter (fun (e, f) ->
            if named.IsEmpty then not f.Ensures.IsEmpty && not f.IsPrivate else List.contains e.Fn named || List.contains f.Name named)
        |> List.map fst
    let missing = named |> List.filter (fun n -> not (now |> List.exists (fun (e, f) -> e.Fn = n || f.Name = n)))
    let key (e: Entry) = e.File, e.Fn
    let replaced = chosen |> List.map key |> Set.ofList
    let kept =
        let removedKeys = now |> List.filter (fun (e, f) -> List.contains e.Fn removed || List.contains f.Name removed) |> List.map (fst >> key) |> Set.ofList
        existing |> List.filter (fun e -> not (replaced.Contains(key e)) && not (List.contains e.Fn removed) && not (removedKeys.Contains(key e)))
    kept @ chosen, missing
