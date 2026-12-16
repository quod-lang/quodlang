/// Capabilities (design note capacites.fr.md): a function writes to the console only through a
/// `console.Console` it receives. The model is the list of the lines written, which contracts read as
/// `console.written(c)`; for that model to be true of the real console, a capability is used once
/// (each operation hands back the next one), cannot be built by a program, and cannot be read in code.
/// The module `console` of the standard library is trusted: its own functions are not checked.
module Quod.Capabilities

open Quod.Syntax
open Quod.Typed
open Quod.Diagnostics

/// The console, by its flattened name.
let capabilityType = "console.Console"

/// The files, by their flattened name.
let filesType = "files.Files"

/// The clock, by its flattened name.
let clockType = "clock.Clock"

/// The source of random numbers, by its flattened name.
let randType = "rand.Rand"

/// The network, by its flattened name.
let netType = "net.Net"

/// Other programs, by their flattened name.
let processType = "process.Process"

/// Every capability type: a struct of a module of the standard library, which only that module builds.
let capabilityTypes = set [ capabilityType; filesType; clockType; randType; netType; processType ]

/// The functions that read the model: contracts only.
let private modelFunctions = set [ "console.written"; "console.pending"; "files.contents"; "clock.last"; "net.sent"; "process.ran"; "process.started"; "process.sent" ]

let private isCapabilityData (t: Ty) = match t with TyData d -> capabilityTypes.Contains d.DataName | _ -> false

/// Is a capability held by a value of this type (itself, or a tuple that holds one)?
let rec isCapability (t: Ty) =
    match t with
    | TyData d -> capabilityTypes.Contains d.DataName
    | TyTuple ts -> List.exists isCapability ts
    | _ -> false

/// A type that keeps a capability where it could be copied or forgotten: a collection, a type argument, a field.
let rec private storesCapability (t: Ty) =
    match t with
    | TySeq e | TySet e -> isCapability e || storesCapability e
    | TyMap(k, v) -> isCapability k || isCapability v || storesCapability k || storesCapability v
    | TyTuple ts -> ts |> List.exists storesCapability
    | TyData d when capabilityTypes.Contains d.DataName -> false
    | TyData d -> d.TypeArgs |> List.exists (fun a -> isCapability a || storesCapability a)
    | _ -> false

let private inModule (name: string) =
    name.StartsWith "console." || name.StartsWith "files." || name.StartsWith "clock." || name.StartsWith "rand." || name.StartsWith "net." || name.StartsWith "process."

let private children (e: TExpr) : TExpr list =
    match e.Kind with
    | EInt _ | EBool _ | EVar _ | EResult -> []
    | ESeq xs | ETuple xs | ECons(_, xs) | ECol(_, xs) | ECall(_, xs) -> xs
    | EIndex(a, b) | EConcat(a, b) | EArith(_, a, b) | ECmp(_, a, b) | EEq(a, b) | ELogic(_, a, b) -> [ a; b ]
    | ESlice(s, lo, hi) -> s :: Option.toList lo @ Option.toList hi
    | EProj(x, _) | EField(x, _, _) | ELen x | ENeg x | ENot x | EToNat x | EConvert x -> [ x ]
    | EQuantIn(_, _, c, b) -> [ c; b ]
    | EQuant(_, _, lo, hi, b) -> [ lo; hi; b ]
    | EIf(c, a, b) -> [ c; a; b ]
    | EMatch(x, arms) -> x :: (arms |> List.map (fun (_, _, b) -> b))

/// The errors about the capabilities of a checked program.
let check (file: string) (prog: TProgram) : Diagnostic list =
    let errors = ResizeArray<Diagnostic>()
    let error (fn: string) (span: Span) (message: string) =
        errors.Add { File = file; Span = span; Kind = "type"; Status = "error"; Severity = Error; Fn = Some fn
                     Property = None; Counterexample = []; Reason = None; Evidence = None; Message = message }
    // a capability is kept nowhere but in a variable, a parameter, a result or a tuple
    for d in prog.Types do
        if not (capabilityTypes.Contains d.DataName) && d.DataCases |> List.exists (fun c -> c.Fields |> List.exists (fun (_, t) -> isCapability t || storesCapability t)) then
            let span = { Start = { Line = 1; Col = 1 }; End = { Line = 1; Col = 1 } }
            error d.DataName span ("'" + d.DataName + "' holds a capability (a Console, a Files, a Clock, a Rand, a Net) in a field: a capability is passed and returned, not stored")
    for f in prog.Fns do
        if not (inModule f.Name) && not f.IsLemma then
            let fn = f.Name
            let consumed: Set<string> ref = ref Set.empty
            let dead = ref false
            // the types
            for p in f.Params do
                if storesCapability p.Ty then error fn p.Span "a capability (a Console, a Files, a Clock, a Rand, a Net) cannot be put in a sequence, a map, a set or a type argument: it is passed and returned"
            if storesCapability f.Ret then error fn f.Span "a capability (a Console, a Files, a Clock, a Rand, a Net) cannot be put in a sequence, a map, a set or a type argument: it is passed and returned"
            let taken (key: string) =
                let whole = key.Split('.').[0]
                consumed.Value |> Set.exists (fun k -> k = key || k = whole || k.StartsWith(key + "."))
            let take (key: string) (span: Span) =
                if taken key then
                    error fn span ("'" + key + "' is a capability that has already been used: a capability is used once, so go on with the one that the previous call returned, as in 'let c2 = console.say(c, ...)'")
                consumed.Value <- consumed.Value.Add key
            let release (name: string) =
                consumed.Value <- consumed.Value |> Set.filter (fun k -> k <> name && not (k.StartsWith(name + ".")))
            // one branch among several: what is used in any is used after, and a branch that returns counts for nothing
            let join (states: (Set<string> * bool) list) =
                let live = states |> List.filter (fun (_, d) -> not d)
                if live.IsEmpty then dead.Value <- true
                else
                    dead.Value <- false
                    consumed.Value <- live |> List.map fst |> Set.unionMany
            let rec code (e: TExpr) =
                match e.Kind with
                | EVar n when isCapability e.Ty -> take n e.Span
                | EProj({ Kind = EVar n; Ty = TyTuple ts }, k) when isCapability (TyTuple ts) ->
                    if isCapability ts.[k] then take (n + "." + string k) e.Span
                    elif consumed.Value.Contains n then error fn e.Span ("'" + n + "' has already been used")
                | ECall(name, args) when modelFunctions.Contains name ->
                    error fn e.Span ("'" + name + "' reads the model of a capability, for contracts: code cannot read it (what was written, what is left to read, what the files hold, the last reading of the clock, the requests sent)")
                    ignore args
                | ECons(_, args) when isCapabilityData e.Ty ->
                    error fn e.Span "a capability (a Console, a Files, a Clock, a Rand, a Net) cannot be built: a program receives it, from whoever runs it"
                    ignore args
                | EField(x, _, _) when isCapabilityData x.Ty ->
                    error fn e.Span "the model of a capability (the lines of a Console, the files of a Files, the last reading of a Clock, the requests of a Net) is read in contracts, with console.written(c), files.contents(f), clock.last(c) or net.sent(n); code cannot read it"
                | EIf(c, a, b) ->
                    code c
                    let start = consumed.Value
                    code a
                    let sa = consumed.Value
                    consumed.Value <- start
                    code b
                    join [ sa, false; consumed.Value, false ]
                | EMatch(x, arms) ->
                    code x
                    let start = consumed.Value
                    let states =
                        [ for _, _, b in arms do
                              consumed.Value <- start
                              code b
                              yield consumed.Value, false ]
                    join states
                | _ -> for c in children e do code c
            let rec stmts (items: TStmt list) =
                for s in items do
                    if not dead.Value then stmt s
            and stmt (s: TStmt) =
                match s.Kind with
                | SLet(_, n, _, _) when isLemmaBinding n -> ()
                | SLet(_, n, ty, v) ->
                    if storesCapability ty then error fn s.Span "a capability (a Console, a Files, a Clock, a Rand, a Net) cannot be put in a sequence, a map, a set or a type argument: it is passed and returned"
                    code v
                    release n
                | SAssign(n, v) ->
                    code v
                    release n
                | SIf(c, a, b) ->
                    code c
                    let start = consumed.Value
                    stmts a
                    let sa = consumed.Value, dead.Value
                    dead.Value <- false
                    consumed.Value <- start
                    stmts b
                    let sb = consumed.Value, dead.Value
                    join [ sa; sb ]
                | SWhile(c, _, _, body) ->
                    let entry = consumed.Value
                    code c
                    let afterTest = consumed.Value
                    stmts body
                    // what the body declared is gone at the end of the turn (`let r = read_line(d)`, then `d = r.0`)
                    let rec declared (items: TStmt list) =
                        [ for st in items do
                              match st.Kind with
                              | SLet(_, n, _, _) -> yield n
                              | SIf(_, a, b) -> yield! declared a; yield! declared b
                              | SWhile(_, _, _, b) -> yield! declared b
                              | _ -> () ]
                    let local = set (declared body)
                    let isLocal (k: string) = local.Contains(k.Split('.').[0]) && not (Set.contains k entry)
                    consumed.Value <- consumed.Value |> Set.filter (fun k -> not (isLocal k))
                    if not dead.Value && not (Set.isSubset consumed.Value entry) then
                        error fn s.Span "this loop uses a capability and does not hand it back: end the body by assigning the capability it went on with (c = ...), so that each turn starts with one that can be used"
                    dead.Value <- false
                    consumed.Value <- afterTest
                | SAssert _ -> ()
                | SReturn e ->
                    code e
                    dead.Value <- true
            match f.Body with
            | TExprBody e -> code e
            | TStmtBody items -> stmts items
    List.ofSeq errors

// --- the module `console` in the generated code -------------------------------------------------
// Not generated from stdlib/console.quod: there a Console is a list of lines, the model; in the code
// it writes to a stream. What the proofs say of `say` (one more line written) is what this does.

/// console.py: `Console()` writes to the standard output, `Console(stream)` to any text stream.
let pythonRuntime =
    String.concat "\n"
        [ "# Written by quod, with the program: the console capability (stdlib/console.quod). Not generated from Quod."
          "from __future__ import annotations"
          ""
          "import queue as _quod_queue"
          "import sys as _quod_sys"
          "import threading as _quod_threading"
          ""
          ""
          "import option as _quod_option"
          ""
          ""
          "class Console:"
          "    \"\"\"Where a program writes and reads. Console() is the standard output, input and error output;"
          "    Console(stream, source, errors), any text streams (a test gives io.StringIO objects). say(c, line),"
          "    say_error(c, line), ready(c) and read_line(c) return the same Console: the proofs call it the next one,"
          "    because a Console is used once.\"\"\""
          ""
          "    def __init__(self, stream=None, source=None, errors=None):"
          "        self._stream = _quod_sys.stdout if stream is None else stream"
          "        self._source = _quod_sys.stdin if source is None else source"
          "        self._errors = _quod_sys.stderr if errors is None else errors"
          "        # once ready() is asked of the standard input: the lines that a thread reads from it, and the next one"
          "        self._lines = None"
          "        self._next = None"
          ""
          "    def _read_ahead(self):"
          "        while True:"
          "            line = self._source.readline()"
          "            self._lines.put(line)"
          "            if line == \"\":"
          "                return"
          ""
          "    def _line(self):"
          "        if self._lines is None:"
          "            return self._source.readline()"
          "        line = self._lines.get() if self._next is None else self._next"
          "        self._next = \"\" if line == \"\" else None"
          "        return line"
          ""
          ""
          "def say(c: Console, line: str) -> Console:"
          "    if not isinstance(c, Console):"
          "        raise TypeError(\"a Console is expected\")"
          "    if not isinstance(line, str):"
          "        raise TypeError(\"a string is expected, not \" + type(line).__name__)"
          "    c._stream.write(line + \"\\n\")"
          "    return c"
          ""
          ""
          "def say_error(c: Console, line: str) -> Console:"
          "    if not isinstance(c, Console):"
          "        raise TypeError(\"a Console is expected\")"
          "    if not isinstance(line, str):"
          "        raise TypeError(\"a string is expected, not \" + type(line).__name__)"
          "    c._errors.write(line + \"\\n\")"
          "    c._errors.flush()"
          "    return c"
          ""
          ""
          "def ready(c: Console):"
          "    if not isinstance(c, Console):"
          "        raise TypeError(\"a Console is expected\")"
          "    if c._source is not _quod_sys.stdin:"
          "        return (c, True)"
          "    if c._lines is None:"
          "        c._lines = _quod_queue.Queue()"
          "        _quod_threading.Thread(target=c._read_ahead, daemon=True).start()"
          "    if c._next is None:"
          "        try:"
          "            c._next = c._lines.get_nowait()"
          "        except _quod_queue.Empty:"
          "            return (c, False)"
          "    return (c, True)"
          ""
          ""
          "def read_line(c: Console):"
          "    if not isinstance(c, Console):"
          "        raise TypeError(\"a Console is expected\")"
          "    line = c._line()"
          "    if line == \"\":"
          "        return (c, _quod_option.Option__string_None())"
          "    if line.endswith(\"\\n\"):"
          "        line = line[:-1]"
          "    if line.endswith(\"\\r\"):"
          "        line = line[:-1]"
          "    return (c, _quod_option.Option__string_Some(line))"
          ""
          ""
          "__all__ = [\"Console\", \"say\", \"say_error\", \"ready\", \"read_line\"]"
          "" ]

/// ConsoleModule.cs, in the namespace of the program: `new ConsoleModule.Console()` writes to the standard
/// output, `new ConsoleModule.Console(writer)` to any TextWriter (a test gives a StringWriter).
let csharpRuntime (ns: string) =
    String.concat "\n"
        [ "// Written by quod, with the program: the console capability (stdlib/console.quod). Not generated from Quod."
          "#pragma warning disable"
          "using System;"
          "using System.Collections.Generic;"
          "using System.IO;"
          ""
          "namespace " + ns
          "{"
          "    public static class ConsoleModule"
          "    {"
          "        /// <summary>Where a program writes and reads. Say and ReadLine return the same Console: the proofs call it the next one, because a Console is used once.</summary>"
          "        public sealed class Console"
          "        {"
          "            internal readonly TextWriter _out;"
          "            internal readonly TextReader _in;"
          "            internal readonly TextWriter _err;"
          "            // once Ready is asked of the standard input: the lines that a thread reads from it (null at its end), and the next one"
          "            internal System.Collections.Concurrent.BlockingCollection<string> _lines;"
          "            internal bool _held;"
          "            internal string _next;"
          ""
          "            public Console() : this(System.Console.Out, System.Console.In, System.Console.Error) { }"
          ""
          "            public Console(TextWriter output) : this(output, System.Console.In, System.Console.Error) { }"
          ""
          "            public Console(TextWriter output, TextReader input) : this(output, input, System.Console.Error) { }"
          ""
          "            public Console(TextWriter output, TextReader input, TextWriter error)"
          "            {"
          "                if (output == null) throw new ArgumentNullException(\"output\");"
          "                if (input == null) throw new ArgumentNullException(\"input\");"
          "                if (error == null) throw new ArgumentNullException(\"error\");"
          "                _out = output;"
          "                _in = input;"
          "                _err = error;"
          "            }"
          "        }"
          ""
          "        public static Console Say(Console c, string line)"
          "        {"
          "            if (c == null) throw new ArgumentNullException(\"c\");"
          "            if (line == null) throw new ArgumentNullException(\"line\");"
          "            c._out.WriteLine(line);"
          "            return c;"
          "        }"
          ""
          "        internal static Console _quod_pub_say(Console c, IReadOnlyList<int> line)"
          "        {"
          "            if (c == null) throw new ArgumentNullException(\"c\");"
          "            if (line == null) throw new ArgumentNullException(\"line\");"
          "            var b = new System.Text.StringBuilder(line.Count);"
          "            for (int i = 0; i < line.Count; i++) b.Append(char.ConvertFromUtf32(line[i]));"
          "            c._out.WriteLine(b.ToString());"
          "            return c;"
          "        }"
          ""
          "        /// <summary>One more line on the error output: outside the model, the proofs know nothing of it.</summary>"
          "        public static Console SayError(Console c, string line)"
          "        {"
          "            if (c == null) throw new ArgumentNullException(\"c\");"
          "            if (line == null) throw new ArgumentNullException(\"line\");"
          "            c._err.WriteLine(line);"
          "            c._err.Flush();"
          "            return c;"
          "        }"
          ""
          "        internal static Console _quod_pub_say_error(Console c, IReadOnlyList<int> line)"
          "        {"
          "            if (c == null) throw new ArgumentNullException(\"c\");"
          "            if (line == null) throw new ArgumentNullException(\"line\");"
          "            var b = new System.Text.StringBuilder(line.Count);"
          "            for (int i = 0; i < line.Count; i++) b.Append(char.ConvertFromUtf32(line[i]));"
          "            c._err.WriteLine(b.ToString());"
          "            c._err.Flush();"
          "            return c;"
          "        }"
          ""
          "        /// <summary>Whether ReadLine would answer at once: a line is there, or the input has ended. It does not wait.</summary>"
          "        public static (Console, bool) Ready(Console c)"
          "        {"
          "            if (c == null) throw new ArgumentNullException(\"c\");"
          "            if (!ReferenceEquals(c._in, System.Console.In) || c._held) return (c, true);"
          "            if (c._lines == null)"
          "            {"
          "                var lines = new System.Collections.Concurrent.BlockingCollection<string>(new System.Collections.Concurrent.ConcurrentQueue<string>());"
          "                c._lines = lines;"
          "                var input = c._in;"
          "                var reader = new System.Threading.Thread(() =>"
          "                {"
          "                    while (true)"
          "                    {"
          "                        string line = input.ReadLine();"
          "                        lines.Add(line);"
          "                        if (line == null) return;"
          "                    }"
          "                });"
          "                reader.IsBackground = true;"
          "                reader.Start();"
          "            }"
          "            c._held = c._lines.TryTake(out c._next);"
          "            return (c, c._held);"
          "        }"
          ""
          "        internal static (Console, bool) _quod_pub_ready(Console c)"
          "        {"
          "            return Ready(c);"
          "        }"
          ""
          "        /// <summary>The next line and the console that follows; None when there is nothing left to read.</summary>"
          "        public static (Console, Option.Option_string) ReadLine(Console c)"
          "        {"
          "            if (c == null) throw new ArgumentNullException(\"c\");"
          "            string line;"
          "            if (c._lines == null) line = c._in.ReadLine();"
          "            else"
          "            {"
          "                line = c._held ? c._next : c._lines.Take();"
          "                // the end stays the end"
          "                c._held = line == null;"
          "                c._next = null;"
          "            }"
          "            if (line == null) return (c, new Option.Option_string.None());"
          "            return (c, new Option.Option_string.Some(line));"
          "        }"
          ""
          "        internal static (Console, Option.Option_string) _quod_pub_read_line(Console c)"
          "        {"
          "            return ReadLine(c);"
          "        }"
          "    }"
          "}"
          "" ]

/// files.py: `Files(root)` reads and writes the files under `root` (the current directory by default), as UTF-8 text
/// without any change of the line ends. A path that is empty, absolute or that leaves the root is refused (ValueError).
/// `Files.unrooted()` is the whole disk, for a host that trusts the program with it (a compiler).
let pythonFilesRuntime =
    String.concat "\n"
        [ "# Written by quod, with the program: the files capability (stdlib/files.quod). Not generated from Quod."
          "from __future__ import annotations"
          ""
          "import os as _quod_os"
          "import option as _quod_option"
          ""
          ""
          "class Files:"
          "    \"\"\"The files under a directory. Files(root) is rooted there; a path that leaves the root is refused."
          "    Files.unrooted() is the whole disk: any path but the empty one, a relative one from the current directory."
          "    The functions return the same Files: the proofs call it the next one, because a Files is used once.\"\"\""
          ""
          "    def __init__(self, root=\".\"):"
          "        self._root = _quod_os.path.abspath(root)"
          ""
          "    @classmethod"
          "    def unrooted(cls):"
          "        f = cls()"
          "        f._root = None"
          "        return f"
          ""
          "    def _resolve(self, path):"
          "        if not isinstance(path, str):"
          "            raise TypeError(\"a string is expected, not \" + type(path).__name__)"
          "        if self._root is None:"
          "            if path == \"\":"
          "                raise ValueError(\"the empty path is not a file\")"
          "            return _quod_os.path.abspath(path)"
          "        full = _quod_os.path.abspath(_quod_os.path.join(self._root, path))"
          "        try:"
          "            inside = path != \"\" and not _quod_os.path.isabs(path) and _quod_os.path.commonpath([self._root, full]) == self._root and full != self._root"
          "        except ValueError:"
          "            inside = False"
          "        if not inside:"
          "            raise ValueError(\"the path \" + repr(path) + \" is not a file under the root of this Files\")"
          "        return full"
          ""
          ""
          "def read_file(f: Files, path: str):"
          "    if not isinstance(f, Files):"
          "        raise TypeError(\"a Files is expected\")"
          "    full = f._resolve(path)"
          "    if not _quod_os.path.isfile(full):"
          "        return (f, _quod_option.Option__string_None())"
          "    with open(full, encoding=\"utf-8\", newline=\"\") as handle:"
          "        return (f, _quod_option.Option__string_Some(handle.read()))"
          ""
          ""
          "def write_file(f: Files, path: str, text: str) -> Files:"
          "    if not isinstance(f, Files):"
          "        raise TypeError(\"a Files is expected\")"
          "    if not isinstance(text, str):"
          "        raise TypeError(\"a string is expected, not \" + type(text).__name__)"
          "    full = f._resolve(path)"
          "    _quod_os.makedirs(_quod_os.path.dirname(full), exist_ok=True)"
          "    with open(full, \"w\", encoding=\"utf-8\", newline=\"\") as handle:"
          "        handle.write(text)"
          "    return f"
          ""
          ""
          "def delete_file(f: Files, path: str) -> Files:"
          "    if not isinstance(f, Files):"
          "        raise TypeError(\"a Files is expected\")"
          "    full = f._resolve(path)"
          "    if _quod_os.path.isfile(full):"
          "        _quod_os.remove(full)"
          "    return f"
          ""
          ""
          "def try_write(f: Files, path: str, text: str):"
          "    if not isinstance(f, Files):"
          "        raise TypeError(\"a Files is expected\")"
          "    if not isinstance(text, str):"
          "        raise TypeError(\"a string is expected, not \" + type(text).__name__)"
          "    full = f._resolve(path)"
          "    # written beside, then put in place: a write that fails half way leaves the file as it was"
          "    beside = full + \".\" + str(_quod_os.getpid()) + \".tmp\""
          "    try:"
          "        _quod_os.makedirs(_quod_os.path.dirname(full), exist_ok=True)"
          "        with open(beside, \"w\", encoding=\"utf-8\", newline=\"\") as handle:"
          "            handle.write(text)"
          "        _quod_os.replace(beside, full)"
          "        return (f, True)"
          "    except OSError:"
          "        try:"
          "            _quod_os.remove(beside)"
          "        except OSError:"
          "            pass"
          "        return (f, False)"
          ""
          ""
          "def try_read(f: Files, path: str):"
          "    if not isinstance(f, Files):"
          "        raise TypeError(\"a Files is expected\")"
          "    f._resolve(path)"
          "    try:"
          "        return read_file(f, path)"
          "    except (OSError, UnicodeError):"
          "        return (f, _quod_option.Option__string_None())"
          ""
          ""
          "def try_delete(f: Files, path: str):"
          "    if not isinstance(f, Files):"
          "        raise TypeError(\"a Files is expected\")"
          "    full = f._resolve(path)"
          "    try:"
          "        if _quod_os.path.isfile(full):"
          "            _quod_os.remove(full)"
          "        return (f, True)"
          "    except OSError:"
          "        return (f, not _quod_os.path.isfile(full))"
          ""
          ""
          "def list_files(f: Files, dir: str):"
          "    if not isinstance(f, Files):"
          "        raise TypeError(\"a Files is expected\")"
          "    if not isinstance(dir, str):"
          "        raise TypeError(\"a string is expected, not \" + type(dir).__name__)"
          "    if dir.endswith(\"/\"):"
          "        raise ValueError(\"list_files requires a directory that does not end with /\")"
          "    full = (f._root or _quod_os.path.abspath(\".\")) if dir == \"\" else f._resolve(dir + \"/\")"
          "    if not _quod_os.path.isdir(full):"
          "        return (f, [])"
          "    # a name that is not text (a lone surrogate) cannot be said in Quod"
          "    names = [x for x in _quod_os.listdir(full) if not any(\"\\ud800\" <= c <= \"\\udfff\" for c in x)]"
          "    return (f, sorted(x for x in names if _quod_os.path.isfile(_quod_os.path.join(full, x))))"
          ""
          ""
          "__all__ = [\"Files\", \"read_file\", \"write_file\", \"delete_file\", \"try_read\", \"try_write\", \"try_delete\", \"list_files\"]"
          "" ]

/// FilesModule.cs, in the namespace of the program: `new FilesModule.Files(root)`.
let csharpFilesRuntime (ns: string) =
    String.concat "\n"
        [ "// Written by quod, with the program: the files capability (stdlib/files.quod). Not generated from Quod."
          "#pragma warning disable"
          "using System;"
          "using System.Collections.Generic;"
          "using System.IO;"
          "using System.Linq;"
          "using System.Text;"
          ""
          "namespace " + ns
          "{"
          "    public static class FilesModule"
          "    {"
          "        /// <summary>The files under a directory, read and written as UTF-8 text. A path that is empty, rooted or that leaves the directory is refused (ArgumentException). Files.Unrooted() is the whole disk: any path but the empty one, a relative one from the current directory. The functions return the same Files: the proofs call it the next one, because a Files is used once.</summary>"
          "        public sealed class Files"
          "        {"
          "            private readonly string _root;"
          ""
          "            public Files() : this(\".\") { }"
          ""
          "            public Files(string root)"
          "            {"
          "                if (root == null) throw new ArgumentNullException(\"root\");"
          "                _root = Path.GetFullPath(root).TrimEnd(Path.DirectorySeparatorChar, Path.AltDirectorySeparatorChar);"
          "            }"
          ""
          "            private Files(bool rooted) { _root = null; }"
          ""
          "            /// <summary>The whole disk, for a host that trusts the program with it.</summary>"
          "            public static Files Unrooted() { return new Files(false); }"
          ""
          "            internal string _directory(string dir)"
          "            {"
          "                if (dir == null) throw new ArgumentNullException(\"dir\");"
          "                if (dir.EndsWith(\"/\", StringComparison.Ordinal)) throw new ArgumentException(\"ListFiles requires a directory that does not end with /\");"
          "                return dir.Length == 0 ? (_root == null ? Path.GetFullPath(\".\") : _root + Path.DirectorySeparatorChar) : _resolve(dir + \"/\");"
          "            }"
          ""
          "            internal string _resolve(string path)"
          "            {"
          "                if (path == null) throw new ArgumentNullException(\"path\");"
          "                if (_root == null)"
          "                {"
          "                    if (path.Length == 0) throw new ArgumentException(\"the empty path is not a file\");"
          "                    return Path.GetFullPath(path);"
          "                }"
          "                if (path.Length == 0 || Path.IsPathRooted(path)) throw new ArgumentException(\"the path '\" + path + \"' is not a file under the root of this Files\");"
          "                string full = Path.GetFullPath(Path.Combine(_root, path));"
          "                if (!full.StartsWith(_root + Path.DirectorySeparatorChar, StringComparison.Ordinal)) throw new ArgumentException(\"the path '\" + path + \"' is not a file under the root of this Files\");"
          "                return full;"
          "            }"
          "        }"
          ""
          "        private static string _text(IReadOnlyList<int> xs)"
          "        {"
          "            if (xs == null) throw new ArgumentNullException(\"xs\");"
          "            var b = new StringBuilder(xs.Count);"
          "            for (int i = 0; i < xs.Count; i++) b.Append(char.ConvertFromUtf32(xs[i]));"
          "            return b.ToString();"
          "        }"
          ""
          "        /// <summary>The text of a file, or None if there is no such file; the Files that follows.</summary>"
          "        public static (Files, Option.Option_string) ReadFile(Files f, string path)"
          "        {"
          "            if (f == null) throw new ArgumentNullException(\"f\");"
          "            string full = f._resolve(path);"
          "            if (!File.Exists(full)) return (f, new Option.Option_string.None());"
          "            return (f, new Option.Option_string.Some(new UTF8Encoding(false, true).GetString(File.ReadAllBytes(full))));"
          "        }"
          ""
          "        /// <summary>The Files, with the text written at the path (the file is created, or replaced).</summary>"
          "        public static Files WriteFile(Files f, string path, string text)"
          "        {"
          "            if (f == null) throw new ArgumentNullException(\"f\");"
          "            if (text == null) throw new ArgumentNullException(\"text\");"
          "            string full = f._resolve(path);"
          "            Directory.CreateDirectory(Path.GetDirectoryName(full));"
          "            File.WriteAllText(full, text, new UTF8Encoding(false));"
          "            return f;"
          "        }"
          ""
          "        /// <summary>The Files, without the file (nothing happens if there was none).</summary>"
          "        public static Files DeleteFile(Files f, string path)"
          "        {"
          "            if (f == null) throw new ArgumentNullException(\"f\");"
          "            string full = f._resolve(path);"
          "            if (File.Exists(full)) File.Delete(full);"
          "            return f;"
          "        }"
          ""
          "        /// <summary>The Files, with the text written at the path if the disk allows it, and whether it did; if not, the file is as it was.</summary>"
          "        public static (Files, bool) TryWrite(Files f, string path, string text)"
          "        {"
          "            if (f == null) throw new ArgumentNullException(\"f\");"
          "            if (text == null) throw new ArgumentNullException(\"text\");"
          "            string full = f._resolve(path);"
          "            // written beside, then put in place: a write that fails half way leaves the file as it was"
          "            string beside = full + \".\" + Guid.NewGuid().ToString(\"N\") + \".tmp\";"
          "            try"
          "            {"
          "                Directory.CreateDirectory(Path.GetDirectoryName(full));"
          "                File.WriteAllText(beside, text, new UTF8Encoding(false));"
          "                if (File.Exists(full)) File.Replace(beside, full, null); else File.Move(beside, full);"
          "                return (f, true);"
          "            }"
          "            catch (Exception e) when (e is IOException || e is UnauthorizedAccessException)"
          "            {"
          "                try { File.Delete(beside); } catch (Exception d) when (d is IOException || d is UnauthorizedAccessException) { }"
          "                return (f, false);"
          "            }"
          "        }"
          ""
          "        /// <summary>The text of a file, or None if there is no such file or if it cannot be read.</summary>"
          "        public static (Files, Option.Option_string) TryRead(Files f, string path)"
          "        {"
          "            if (f == null) throw new ArgumentNullException(\"f\");"
          "            f._resolve(path);"
          "            try { return ReadFile(f, path); }"
          "            catch (Exception e) when (e is IOException || e is UnauthorizedAccessException || e is DecoderFallbackException) { return (f, new Option.Option_string.None()); }"
          "        }"
          ""
          "        /// <summary>The Files, without the file if the disk allows it, and whether it did.</summary>"
          "        public static (Files, bool) TryDelete(Files f, string path)"
          "        {"
          "            if (f == null) throw new ArgumentNullException(\"f\");"
          "            string full = f._resolve(path);"
          "            try { if (File.Exists(full)) File.Delete(full); return (f, true); }"
          "            catch (Exception e) when (e is IOException || e is UnauthorizedAccessException) { return (f, !File.Exists(full)); }"
          "        }"
          ""
          "        private static int _compare(byte[] a, byte[] b)"
          "        {"
          "            for (int i = 0; i < a.Length && i < b.Length; i++) if (a[i] != b[i]) return a[i] - b[i];"
          "            return a.Length - b.Length;"
          "        }"
          ""
          "        private static byte[] _utf8(string s)"
          "        {"
          "            // a name that is not text (a lone surrogate) cannot be said in Quod"
          "            try { return new UTF8Encoding(false, true).GetBytes(s); } catch (EncoderFallbackException) { return null; }"
          "        }"
          ""
          "        /// <summary>The names of the files directly in a directory (\"\" for the root), in ascending order; none if there is no such directory.</summary>"
          "        public static (Files, IReadOnlyList<string>) ListFiles(Files f, string dir)"
          "        {"
          "            if (f == null) throw new ArgumentNullException(\"f\");"
          "            string full = f._directory(dir);"
          "            if (!Directory.Exists(full)) return (f, new List<string>());"
          "            var names = Directory.GetFiles(full).Select(x => _utf8(Path.GetFileName(x))).Where(x => x != null).ToList();"
          "            names.Sort(_compare);"
          "            return (f, names.Select(x => Encoding.UTF8.GetString(x)).ToList());"
          "        }"
          ""
          "        private static IReadOnlyList<int> _chars(string s)"
          "        {"
          "            var xs = new List<int>(s.Length);"
          "            for (int i = 0; i < s.Length; i++)"
          "            {"
          "                int c = char.ConvertToUtf32(s, i);"
          "                if (c > 0xFFFF) i++;"
          "                xs.Add(c);"
          "            }"
          "            return xs;"
          "        }"
          ""
          "        internal static (Files, Option.Option_string) _quod_pub_read_file(Files f, IReadOnlyList<int> path) { return ReadFile(f, _text(path)); }"
          "        internal static Files _quod_pub_write_file(Files f, IReadOnlyList<int> path, IReadOnlyList<int> text) { return WriteFile(f, _text(path), _text(text)); }"
          "        internal static Files _quod_pub_delete_file(Files f, IReadOnlyList<int> path) { return DeleteFile(f, _text(path)); }"
          "        internal static (Files, Option.Option_string) _quod_pub_try_read(Files f, IReadOnlyList<int> path) { return TryRead(f, _text(path)); }"
          "        internal static (Files, bool) _quod_pub_try_delete(Files f, IReadOnlyList<int> path) { return TryDelete(f, _text(path)); }"
          "        internal static (Files, bool) _quod_pub_try_write(Files f, IReadOnlyList<int> path, IReadOnlyList<int> text) { return TryWrite(f, _text(path), _text(text)); }"
          "        internal static (Files, IReadOnlyList<IReadOnlyList<int>>) _quod_pub_list_files(Files f, IReadOnlyList<int> dir)"
          "        {"
          "            var r = ListFiles(f, _text(dir));"
          "            return (r.Item1, r.Item2.Select(_chars).ToList());"
          "        }"
          "    }"
          "}"
          "" ]

// --- the modules `clock` and `rand` in the generated code ------------------------------------------

/// clock.py: `Clock()` reads the host's clocks; `Clock(ticks=f, unix=g)` any functions (a test gives its own).
/// What the proofs rely on is kept here: a reading of `ticks` is never less than the one before.
let pythonClockRuntime =
    """# Written by quod, with the program: the clock capability (stdlib/clock.quod). Not generated from Quod.
from __future__ import annotations

import time as _quod_time


class Clock:
    # What a program reads the time with. Clock() is the host's clocks; Clock(ticks=f, unix=g), any functions
    # that return whole numbers (a test gives its own). ticks and unix return the same Clock: the proofs
    # call it the next one, because a Clock is used once.

    def __init__(self, ticks=None, unix=None):
        self._ticks = ticks if ticks is not None else (lambda: _quod_time.monotonic_ns() // 1000000)
        self._unix = unix if unix is not None else (lambda: int(_quod_time.time()))
        self._last = None


def ticks(c: Clock):
    if not isinstance(c, Clock):
        raise TypeError("a Clock is expected")
    t = int(c._ticks())
    # the proofs rely on a clock that never goes back: whatever the function given returns, this one does not
    if c._last is not None and t < c._last:
        t = c._last
    c._last = t
    return (c, t)


def unix(c: Clock):
    if not isinstance(c, Clock):
        raise TypeError("a Clock is expected")
    return (c, int(c._unix()))


__all__ = ["Clock", "ticks", "unix"]
"""

/// rand.py: `Rand()` draws from the system's entropy, `Rand(seed)` from a generator that a seed fixes (a test).
let pythonRandRuntime =
    """# Written by quod, with the program: the random capability (stdlib/rand.quod). Not generated from Quod.
from __future__ import annotations

import random as _quod_random


class Rand:
    # Where a program draws random numbers. Rand() uses the system's entropy; Rand(seed), a generator that the
    # seed fixes (a test). below returns the same Rand: the proofs call it the next one, because a Rand is used once.

    def __init__(self, seed=None):
        self._rng = _quod_random.Random(seed)


def below(r: Rand, n: int):
    if not isinstance(r, Rand):
        raise TypeError("a Rand is expected")
    if not isinstance(n, int) or isinstance(n, bool):
        raise TypeError("a whole number is expected, not " + type(n).__name__)
    if n <= 0:
        raise ValueError("below needs n > 0")
    return (r, r._rng.randrange(n))


__all__ = ["Rand", "below"]
"""

/// ClockModule.cs, in the namespace of the program: `new ClockModule.Clock()` reads the host's clocks.
let private csharpClockRuntimeTemplate =
    """// Written by quod, with the program: the clock capability (stdlib/clock.quod). Not generated from Quod.
#pragma warning disable
using System;
using System.Diagnostics;

namespace NAMESPACE
{
    public static class ClockModule
    {
        /// <summary>What a program reads the time with. Clock() is the host's clocks; Clock(ticks, unix) any functions (a test gives its own). Ticks and Unix return the same Clock: the proofs call it the next one, because a Clock is used once.</summary>
        public sealed class Clock
        {
            internal readonly Func<long> _ticks;
            internal readonly Func<long> _unix;
            internal long _last = long.MinValue;

            public Clock() : this(null, null) { }

            public Clock(Func<long> ticks, Func<long> unix)
            {
                _ticks = ticks ?? (() => Stopwatch.GetTimestamp() * 1000 / Stopwatch.Frequency);
                _unix = unix ?? (() => (long)(DateTime.UtcNow - new DateTime(1970, 1, 1, 0, 0, 0, DateTimeKind.Utc)).TotalSeconds);
            }
        }

        /// <summary>A reading of the monotonic clock, in milliseconds. Never less than the one before, whatever the function given returns: the proofs rely on it.</summary>
        public static (Clock, long) Ticks(Clock c)
        {
            if (c == null) throw new ArgumentNullException("c");
            long t = c._ticks();
            if (t < c._last) t = c._last;
            c._last = t;
            return (c, t);
        }

        /// <summary>The date and time of the day, in seconds since 1 January 1970 (UTC): the host's wall clock.</summary>
        public static (Clock, long) Unix(Clock c)
        {
            if (c == null) throw new ArgumentNullException("c");
            return (c, c._unix());
        }
    }
}
"""

let csharpClockRuntime (ns: string) = csharpClockRuntimeTemplate.Replace("NAMESPACE", ns)

/// RandModule.cs, in the namespace of the program: `new RandModule.Rand()` draws from a system generator.
let private csharpRandRuntimeTemplate =
    """// Written by quod, with the program: the random capability (stdlib/rand.quod). Not generated from Quod.
#pragma warning disable
using System;

namespace NAMESPACE
{
    public static class RandModule
    {
        /// <summary>Where a program draws random numbers. Rand() is a system generator; Rand(seed), one that a seed fixes (a test). Below returns the same Rand: the proofs call it the next one, because a Rand is used once.</summary>
        public sealed class Rand
        {
            internal readonly Random _rng;

            public Rand() { _rng = new Random(); }

            public Rand(int seed) { _rng = new Random(seed); }
        }

        /// <summary>A whole number from 0 to n - 1, drawn at random (n must be positive), and the Rand that follows.</summary>
        public static (Rand, long) Below(Rand r, long n)
        {
            if (r == null) throw new ArgumentNullException("r");
            if (n <= 0) throw new ArgumentOutOfRangeException("n", "Below needs n > 0");
            if (n <= int.MaxValue) return (r, r._rng.Next((int)n));
            // no bias: draws above the largest multiple of n are drawn again
            ulong un = (ulong)n;
            ulong bound = ulong.MaxValue - (ulong.MaxValue % un + 1) % un;
            var bytes = new byte[8];
            ulong v;
            do
            {
                r._rng.NextBytes(bytes);
                v = BitConverter.ToUInt64(bytes, 0);
            } while (v > bound);
            return (r, (long)(v % un));
        }
    }
}
"""

let csharpRandRuntime (ns: string) = csharpRandRuntimeTemplate.Replace("NAMESPACE", ns)

// --- the module `net` in the generated code ----------------------------------------------------------

/// net.py: `Net(allowed_hosts)` sends HTTP requests to those hosts only (a request to another one raises a ValueError),
/// follows no redirect, and gives a time limit of 30 s and 10 MB; `Net(hosts, send=f)` sends them through `f(method,
/// url, header_lines, body)`, which returns (status, text): a test gives its own. What the proofs rely on is kept here:
/// a status is 0 (the request failed, the text says why) or from 100 to 599.
let pythonNetRuntime =
    """# Written by quod, with the program: the network capability (stdlib/net.quod). Not generated from Quod.
from __future__ import annotations

import urllib.error as _quod_error
import urllib.parse as _quod_parse
import urllib.request as _quod_request


class _NoRedirect(_quod_request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def _quod_send(method, url, headers, body):
    data = None if body is None else body.encode("utf-8")
    parts = _quod_parse.urlsplit(url)
    target = url
    host_header = None
    # "localhost" is the IPv4 loopback address: a connection refused on ::1 takes about 2 s to fail on Windows, per request
    if (parts.hostname or "").lower() == "localhost":
        netloc = "127.0.0.1" + (":" + str(parts.port) if parts.port else "")
        target = _quod_parse.urlunsplit(parts._replace(netloc=netloc))
        host_header = parts.netloc
    request = _quod_request.Request(target, data=data, method=method)
    if host_header is not None:
        request.add_header("Host", host_header)
    for line in headers:
        name, _, value = line.partition(":")
        if name.strip() != "":
            request.add_header(name.strip(), value.strip())
    opener = _quod_request.build_opener(_NoRedirect)
    try:
        with opener.open(request, timeout=30) as response:
            return response.status, response.read(10000000).decode("utf-8", errors="replace")
    except _quod_error.HTTPError as e:
        return e.code, e.read(10000000).decode("utf-8", errors="replace")
    except Exception as e:
        return 0, str(e)


class Net:
    # What a program sends requests through. Net(allowed_hosts) contacts those hosts only (http and https, no redirect
    # followed); Net(allowed_hosts, send=f) sends through f(method, url, header_lines, body) -> (status, text), which a test
    # supplies. get and post return the same Net: the proofs call it the next one, because a Net is used once.

    # headers={host: ["Name: value", ...]} are what the host adds to every request to that host: a secret that the program
    # never sees (the lines go over https only, or to a server of this machine; they replace a header of the same name).

    def __init__(self, allowed_hosts=(), send=None, headers=None):
        self._allowed = frozenset(h.lower() for h in allowed_hosts)
        self._send = send if send is not None else _quod_send
        self._headers = {h.lower(): list(lines) for h, lines in (headers or {}).items()}


def _quod_request_of(n, url, headers):
    if not isinstance(n, Net):
        raise TypeError("a Net is expected")
    if not isinstance(url, str):
        raise TypeError("a string is expected, not " + type(url).__name__)
    parts = _quod_parse.urlsplit(url)
    if parts.scheme not in ("http", "https") or not parts.hostname:
        raise ValueError("the url " + repr(url) + " is not an http or https address")
    if parts.hostname.lower() not in n._allowed:
        raise ValueError("the host " + repr(parts.hostname) + " is not one that this Net may contact")
    host = parts.hostname.lower()
    mine = n._headers.get(host, [])
    if not mine:
        return list(headers)
    if parts.scheme != "https" and host not in ("localhost", "127.0.0.1", "::1"):
        raise ValueError("the headers set for " + repr(host) + " hold a secret: they go over https only (or to a server of this machine)")
    names = {line.partition(":")[0].strip().lower() for line in mine}
    return [line for line in headers if line.partition(":")[0].strip().lower() not in names] + list(mine)


def _quod_reply(n, status, text):
    status = int(status)
    # the proofs rely on a status that is 0 or an HTTP status, whatever the function given returns
    if status != 0 and not (100 <= status <= 599):
        return (n, 0, "status " + str(status) + " is not an HTTP status")
    return (n, status, text if isinstance(text, str) else str(text))


def get(n: Net, url: str, headers):
    lines = _quod_request_of(n, url, headers)
    status, text = n._send("GET", url, lines, None)
    return _quod_reply(n, status, text)


def post(n: Net, url: str, headers, body: str):
    lines = _quod_request_of(n, url, headers)
    if not isinstance(body, str):
        raise TypeError("a string is expected, not " + type(body).__name__)
    status, text = n._send("POST", url, lines, body)
    return _quod_reply(n, status, text)


__all__ = ["Net", "get", "post"]
"""

let private csharpNetRuntimeTemplate =
    """// Written by quod, with the program: the network capability (stdlib/net.quod). Not generated from Quod.
#pragma warning disable
using System;
using System.Collections.Generic;
using System.Linq;
using System.Net.Http;
using System.Text;

namespace NAMESPACE
{
    public static class NetModule
    {
        /// <summary>What a program sends requests through. Net(allowedHosts) contacts those hosts only (http and https, no redirect followed, 30 s); Net(allowedHosts, send) sends through a function (a test gives its own). Get and Post return the same Net: the proofs call it the next one, because a Net is used once.</summary>
        public sealed class Net
        {
            internal readonly HashSet<string> _allowed;
            internal readonly Func<string, string, IReadOnlyList<string>, string, (long, string)> _send;
            internal readonly Dictionary<string, IReadOnlyList<string>> _headers = new Dictionary<string, IReadOnlyList<string>>();

            public Net(IEnumerable<string> allowedHosts) : this(allowedHosts, null, null) { }

            public Net(IEnumerable<string> allowedHosts, Func<string, string, IReadOnlyList<string>, string, (long, string)> send) : this(allowedHosts, send, null) { }

            /// <summary>The headers are, by host, what the host adds to every request to that host: a secret that the program never sees (over https only, or to a server of this machine; they replace a header of the same name).</summary>
            public Net(IEnumerable<string> allowedHosts, Func<string, string, IReadOnlyList<string>, string, (long, string)> send, IReadOnlyDictionary<string, IReadOnlyList<string>> headers)
            {
                if (allowedHosts == null) throw new ArgumentNullException("allowedHosts");
                _allowed = new HashSet<string>(allowedHosts.Select(h => h.ToLowerInvariant()));
                _send = send ?? Send;
                if (headers != null) foreach (var kv in headers) _headers[kv.Key.ToLowerInvariant()] = kv.Value;
            }
        }

        // one client per request: a connection that a server has closed, kept in a pool and used again, fails a POST, which is not tried again
        private static HttpClient NewClient() { return new HttpClient(new HttpClientHandler { AllowAutoRedirect = false }) { Timeout = TimeSpan.FromSeconds(30) }; }

        private static (long, string) Send(string method, string url, IReadOnlyList<string> headers, string body)
        {
            try
            {
                // "localhost" is the IPv4 loopback address: a connection refused on ::1 takes about 2 s to fail on Windows, per request
                var uri = new Uri(url);
                string target = url;
                string hostHeader = null;
                if (uri.Host.ToLowerInvariant() == "localhost")
                {
                    target = new UriBuilder(uri) { Host = "127.0.0.1" }.Uri.ToString();
                    hostHeader = uri.Authority;
                }
                var request = new HttpRequestMessage(new HttpMethod(method), target);
                if (hostHeader != null) request.Headers.Host = hostHeader;
                // one connection per request: a pooled one that the server has closed would fail a POST, which is not tried again
                request.Headers.ConnectionClose = true;
                if (body != null) request.Content = new StringContent(body, new UTF8Encoding(false));
                foreach (var line in headers)
                {
                    int colon = line.IndexOf(':');
                    if (colon <= 0) continue;
                    string name = line.Substring(0, colon).Trim();
                    string value = line.Substring(colon + 1).Trim();
                    if (request.Headers.TryAddWithoutValidation(name, value)) continue;
                    if (request.Content == null) continue;
                    request.Content.Headers.Remove(name);
                    request.Content.Headers.TryAddWithoutValidation(name, value);
                }
                using (var client = NewClient())
                using (var response = client.SendAsync(request).GetAwaiter().GetResult())
                {
                    string text = response.Content.ReadAsStringAsync().GetAwaiter().GetResult();
                    return ((long)(int)response.StatusCode, text);
                }
            }
            catch (Exception e)
            {
                return (0, e.Message);
            }
        }

        private static void Check(Net n, string url, IReadOnlyList<string> headers)
        {
            if (n == null) throw new ArgumentNullException("n");
            if (url == null) throw new ArgumentNullException("url");
            if (headers == null) throw new ArgumentNullException("headers");
            Uri uri;
            if (!Uri.TryCreate(url, UriKind.Absolute, out uri) || (uri.Scheme != "http" && uri.Scheme != "https"))
                throw new ArgumentException("the url '" + url + "' is not an http or https address");
            if (!n._allowed.Contains(uri.Host.ToLowerInvariant()))
                throw new ArgumentException("the host '" + uri.Host + "' is not one that this Net may contact");
        }

        private static string HeaderName(string line)
        {
            int colon = line.IndexOf(':');
            return (colon < 0 ? line : line.Substring(0, colon)).Trim().ToLowerInvariant();
        }

        // the lines of a request: the program's, without those that the host sets itself, then the host's
        private static IReadOnlyList<string> Lines(Net n, string url, IReadOnlyList<string> headers)
        {
            var uri = new Uri(url);
            string host = uri.Host.ToLowerInvariant();
            IReadOnlyList<string> mine;
            if (!n._headers.TryGetValue(host, out mine) || mine.Count == 0) return headers;
            if (uri.Scheme != "https" && host != "localhost" && host != "127.0.0.1" && host != "[::1]" && host != "::1")
                throw new ArgumentException("the headers set for '" + host + "' hold a secret: they go over https only (or to a server of this machine)");
            var names = new HashSet<string>(mine.Select(HeaderName));
            return headers.Where(l => !names.Contains(HeaderName(l))).Concat(mine).ToList();
        }

        private static (Net, long, string) Reply(Net n, (long, string) r)
        {
            // the proofs rely on a status that is 0 or an HTTP status, whatever the function given returns
            if (r.Item1 != 0 && (r.Item1 < 100 || r.Item1 > 599)) return (n, 0, "status " + r.Item1 + " is not an HTTP status");
            return (n, r.Item1, r.Item2 ?? "");
        }

        /// <summary>A GET of the url, with header lines `Name: value`: the Net that follows, the status (0 if the request failed) and the body, or the reason it failed.</summary>
        public static (Net, long, string) Get(Net n, string url, IReadOnlyList<string> headers)
        {
            Check(n, url, headers);
            return Reply(n, n._send("GET", url, Lines(n, url, headers), null));
        }

        /// <summary>A POST of the body to the url; the same results as Get.</summary>
        public static (Net, long, string) Post(Net n, string url, IReadOnlyList<string> headers, string body)
        {
            Check(n, url, headers);
            if (body == null) throw new ArgumentNullException("body");
            return Reply(n, n._send("POST", url, Lines(n, url, headers), body));
        }

        private static string _text(IReadOnlyList<int> xs)
        {
            if (xs == null) throw new ArgumentNullException("xs");
            var b = new StringBuilder(xs.Count);
            for (int i = 0; i < xs.Count; i++) b.Append(char.ConvertFromUtf32(xs[i]));
            return b.ToString();
        }

        private static IReadOnlyList<int> _points(string s)
        {
            var r = new List<int>(s.Length);
            for (int i = 0; i < s.Length; i++)
            {
                if (char.IsHighSurrogate(s[i]) && i + 1 < s.Length && char.IsLowSurrogate(s[i + 1])) { r.Add(char.ConvertToUtf32(s[i], s[i + 1])); i++; }
                else if (char.IsSurrogate(s[i])) r.Add(0xFFFD);
                else r.Add(s[i]);
            }
            return r;
        }

        private static IReadOnlyList<string> _lines(IReadOnlyList<IReadOnlyList<int>> xs)
        {
            if (xs == null) throw new ArgumentNullException("xs");
            return xs.Select(_text).ToList();
        }

        internal static (Net, long, IReadOnlyList<int>) _quod_pub_get(Net n, IReadOnlyList<int> url, IReadOnlyList<IReadOnlyList<int>> headers)
        {
            var r = Get(n, _text(url), _lines(headers));
            return (r.Item1, r.Item2, _points(r.Item3));
        }

        internal static (Net, long, IReadOnlyList<int>) _quod_pub_post(Net n, IReadOnlyList<int> url, IReadOnlyList<IReadOnlyList<int>> headers, IReadOnlyList<int> body)
        {
            var r = Post(n, _text(url), _lines(headers), _text(body));
            return (r.Item1, r.Item2, _points(r.Item3));
        }
    }
}
"""

/// NetModule.cs, in the namespace of the program: `new NetModule.Net(hosts)`. On .NET Framework, System.Net.Http is a reference of the project.
let csharpNetRuntime (ns: string) = csharpNetRuntimeTemplate.Replace("NAMESPACE", ns)

// --- the module `process` in the generated code ------------------------------------------------------

/// hash.py: sha256 as hashlib computes it (the Quod text of stdlib/hash.quod is its definition).
let pythonHashRuntime =
    """# Written by quod, with the program: the hash module (stdlib/hash.quod). Not generated from Quod.
from __future__ import annotations

import hashlib as _quod_hashlib


def sha256(s: str) -> str:
    # the SHA-256 of the UTF-8 bytes of s, in upper-case hex
    if not isinstance(s, str):
        raise TypeError("a str is expected")
    return _quod_hashlib.sha256(s.encode("utf-8")).hexdigest().upper()


__all__ = ["sha256"]
"""

/// Hash.g.cs, in the namespace of the program: sha256 as System.Security.Cryptography computes it.
let private csharpHashRuntimeTemplate =
    """// Written by quod, with the program: the hash module (stdlib/hash.quod). Not generated from Quod.
#pragma warning disable
using System;
using System.Collections.Generic;
using System.Text;
namespace NAMESPACE
{
    public static class Hash
    {
        /// <summary>The SHA-256 of the UTF-8 bytes of s, in 64 hex digits, upper case.</summary>
        public static string Sha256(string s)
        {
            if (s == null) throw new ArgumentNullException("s");
            using (var sha = System.Security.Cryptography.SHA256.Create())
            {
                var bytes = sha.ComputeHash(new UTF8Encoding(false).GetBytes(s));
                var b = new StringBuilder(64);
                foreach (var x in bytes) b.Append(x.ToString("X2"));
                return b.ToString();
            }
        }
        internal static IReadOnlyList<int> _quod_pub_sha256(IReadOnlyList<int> s)
        {
            if (s == null) throw new ArgumentNullException("s");
            var t = new StringBuilder(s.Count);
            for (int i = 0; i < s.Count; i++) t.Append(char.ConvertFromUtf32(s[i]));
            var h = Sha256(t.ToString());
            var r = new List<int>(h.Length);
            foreach (char c in h) r.Add(c);
            return r;
        }
    }
}
"""

/// Hash.g.cs, in the namespace of the program.
let csharpHashRuntime (ns: string) = csharpHashRuntimeTemplate.Replace("NAMESPACE", ns)

/// process.py: `Process(programs)` runs the programs of the dict, by name (name -> path of the executable); a name that
/// is not there does not run (exit code -1, the error output says why); `Process(programs, run=f)` runs them through
/// `f(path, args, input)`, which returns (code, output, error output): a test gives its own.
let pythonProcessRuntime =
    """# Written by quod, with the program: the process capability (stdlib/process.quod). Not generated from Quod.
from __future__ import annotations

import os as _quod_os
import queue as _quod_queue
import subprocess as _quod_subprocess
import threading as _quod_threading

import option as _quod_option


def _quod_start(path, args, text):
    # the input is written while the outputs are read, so that none of them waits on a full pipe
    try:
        done = _quod_subprocess.run([path] + list(args), input=text.encode("utf-8"), capture_output=True)
    except Exception as e:
        return (-1, "", "the program cannot start: " + str(e))
    return (done.returncode, done.stdout.decode("utf-8", errors="replace"), done.stderr.decode("utf-8", errors="replace"))


class _QuodSession:
    # A program in a dialogue: a thread reads its output, line by line, into a queue, so that read_line can wait for
    # a line no longer than it is told to.

    def __init__(self, path, args):
        self._proc = _quod_subprocess.Popen([path] + list(args), stdin=_quod_subprocess.PIPE,
                                            stdout=_quod_subprocess.PIPE, stderr=_quod_subprocess.DEVNULL)
        self._lines = _quod_queue.Queue()
        self._ended = False
        _quod_threading.Thread(target=self._read, daemon=True).start()

    def _read(self):
        for raw in self._proc.stdout:
            self._lines.put(raw.decode("utf-8", errors="replace").rstrip("\r\n"))
        self._lines.put(None)

    def write(self, text):
        try:
            self._proc.stdin.write(text.encode("utf-8"))
            self._proc.stdin.flush()
        except Exception:
            pass

    def read_line(self, ms):
        if self._ended:
            return None
        try:
            line = self._lines.get(timeout=ms / 1000.0)
        except _quod_queue.Empty:
            return None
        if line is None:
            self._ended = True
        return line

    def stop(self):
        try:
            self._proc.stdin.close()
        except Exception:
            pass
        try:
            return self._proc.wait(timeout=2)
        except _quod_subprocess.TimeoutExpired:
            # the programs that it started are stopped with it
            end = ["taskkill", "/T", "/F", "/PID"] if _quod_os.name == "nt" else ["pkill", "-KILL", "-P"]
            try:
                _quod_subprocess.run(end + [str(self._proc.pid)], stdin=_quod_subprocess.DEVNULL, stdout=_quod_subprocess.DEVNULL, stderr=_quod_subprocess.DEVNULL)
            except OSError:
                pass
            self._proc.kill()
            self._proc.wait()
            return -1


class Process:
    # What a program runs other programs through. Process(programs) runs those of the dict, by name (name -> path of
    # the executable): a name that is not there does not run (exit code -1); Process(programs, run=f) runs them
    # through f(path, args, input), which returns (code, output, error output), and Process(programs, start=g)
    # starts the sessions through g(path, args), which returns an object with write(text), read_line(ms) (a str, or
    # None) and stop() (the exit code): a test gives its own. The functions return the same Process: the proofs call
    # it the next one, because a Process is used once.

    def __init__(self, programs, run=None, start=None):
        self._programs = dict(programs)
        self._start = _quod_start if run is None else run
        self._open = _QuodSession if start is None else start
        self._sessions = {}


def run(p: Process, name: str, args, input: str):
    if not isinstance(p, Process):
        raise TypeError("a Process is expected")
    if not isinstance(name, str) or not isinstance(input, str):
        raise TypeError("a str is expected")
    path = p._programs.get(name)
    if path is None:
        return (p, -1, "", "the program '" + name + "' is not one that this Process may run")
    code, out, err = p._start(path, list(args), input)
    return (p, code, out, err)


def start(p: Process, name: str, args):
    if not isinstance(p, Process):
        raise TypeError("a Process is expected")
    if not isinstance(name, str):
        raise TypeError("a str is expected")
    path = p._programs.get(name)
    if path is None:
        return (p, -1)
    try:
        session = p._open(path, list(args))
    except Exception:
        return (p, -1)
    id = len(p._sessions) + 1
    p._sessions[id] = session
    return (p, id)


def write(p: Process, id: int, text: str):
    if not isinstance(p, Process):
        raise TypeError("a Process is expected")
    if not isinstance(text, str):
        raise TypeError("a str is expected")
    session = p._sessions.get(id)
    if session is not None:
        session.write(text)
    return p


def read_line(p: Process, id: int, ms: int):
    if not isinstance(p, Process):
        raise TypeError("a Process is expected")
    session = p._sessions.get(id)
    line = None if session is None else session.read_line(ms)
    if line is None:
        return (p, _quod_option.Option__string_None())
    return (p, _quod_option.Option__string_Some(line))


def stop(p: Process, id: int):
    if not isinstance(p, Process):
        raise TypeError("a Process is expected")
    session = p._sessions.pop(id, None)
    if session is None:
        return (p, -1)
    return (p, session.stop())


__all__ = ["Process", "run", "start", "write", "read_line", "stop"]
"""

/// ProcessModule.cs, in the namespace of the program: `new ProcessModule.Process(programs)` runs the programs of the
/// dictionary, by name (name -> path of the executable).
let private csharpProcessRuntimeTemplate =
    """// Written by quod, with the program: the process capability (stdlib/process.quod). Not generated from Quod.
#pragma warning disable
using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Text;
using System.Threading.Tasks;
namespace NAMESPACE
{
    public static class ProcessModule
    {
        /// <summary>What a program runs other programs through. Process(programs) runs those of the dictionary, by name (name to path of the executable): a name that is not there does not run (exit code -1); Process(programs, run) runs them through a function (a test gives its own). Run returns the same Process: the proofs call it the next one, because a Process is used once.</summary>
        public sealed class Process
        {
            internal readonly Dictionary<string, string> _programs;
            internal readonly Func<string, IReadOnlyList<string>, string, (long, string, string)> _run;
            internal readonly Func<string, IReadOnlyList<string>, ISession> _open;
            internal readonly Dictionary<long, ISession> _sessions = new Dictionary<long, ISession>();
            internal long _count;
            public Process(IReadOnlyDictionary<string, string> programs) : this(programs, null) { }
            public Process(IReadOnlyDictionary<string, string> programs, Func<string, IReadOnlyList<string>, string, (long, string, string)> run)
            {
                if (programs == null) throw new ArgumentNullException("programs");
                _programs = programs.ToDictionary(kv => kv.Key, kv => kv.Value);
                _run = run ?? Start;
                _open = Open;
            }
            /// <summary>As Process(programs, run), the sessions started through a function (a test gives its own): it returns the session, or throws if the program does not start.</summary>
            public Process(IReadOnlyDictionary<string, string> programs, Func<string, IReadOnlyList<string>, string, (long, string, string)> run, Func<string, IReadOnlyList<string>, ISession> start)
                : this(programs, run)
            {
                _open = start ?? Open;
            }
        }
        /// <summary>A program in a dialogue: Write gives it text, ReadLine the next line of its output (null at its end or past the wait), Stop ends it and returns its exit code.</summary>
        public interface ISession
        {
            void Write(string text);
            string ReadLine(long ms);
            long Stop();
        }
        // a thread reads the output, line by line, into a queue, so that ReadLine waits no longer than it is told to
        private sealed class Session : ISession
        {
            private readonly System.Diagnostics.Process _p;
            private readonly BlockingCollection<string> _lines = new BlockingCollection<string>();
            private bool _ended;
            private static readonly string End = new string('\0', 1);
            internal Session(string path, IReadOnlyList<string> args)
            {
                var utf8 = new UTF8Encoding(false);
                var info = new System.Diagnostics.ProcessStartInfo(path, string.Join(" ", args.Select(Quote)))
                {
                    UseShellExecute = false, CreateNoWindow = true,
                    RedirectStandardInput = true, RedirectStandardOutput = true, RedirectStandardError = true,
                    StandardOutputEncoding = utf8, StandardErrorEncoding = utf8
                };
                _p = System.Diagnostics.Process.Start(info);
                _p.ErrorDataReceived += (s, e) => { };
                _p.BeginErrorReadLine();
                var thread = new System.Threading.Thread(() =>
                {
                    try { string line; while ((line = _p.StandardOutput.ReadLine()) != null) _lines.Add(line); }
                    catch (Exception) { }
                    _lines.Add(End);
                });
                thread.IsBackground = true;
                thread.Start();
            }
            public void Write(string text)
            {
                try { var bytes = new UTF8Encoding(false).GetBytes(text); _p.StandardInput.BaseStream.Write(bytes, 0, bytes.Length); _p.StandardInput.BaseStream.Flush(); }
                catch (Exception) { }
            }
            public string ReadLine(long ms)
            {
                if (_ended) return null;
                string line;
                if (!_lines.TryTake(out line, (int)Math.Min(ms, int.MaxValue))) return null;
                if (ReferenceEquals(line, End)) { _ended = true; return null; }
                return line;
            }
            public long Stop()
            {
                try { _p.StandardInput.Close(); } catch (Exception) { }
                if (_p.WaitForExit(2000)) return _p.ExitCode;
                // the programs that it started are stopped with it
                try
                {
                    bool windows = System.IO.Path.DirectorySeparatorChar == '\\';
                    var end = new System.Diagnostics.ProcessStartInfo(windows ? "taskkill" : "pkill", (windows ? "/T /F /PID " : "-KILL -P ") + _p.Id)
                        { UseShellExecute = false, CreateNoWindow = true, RedirectStandardOutput = true, RedirectStandardError = true };
                    using (var q = System.Diagnostics.Process.Start(end)) q.WaitForExit();
                }
                catch (Exception) { }
                try { _p.Kill(); } catch (Exception) { }
                _p.WaitForExit();
                return -1;
            }
        }
        private static ISession Open(string path, IReadOnlyList<string> args) { return new Session(path, args); }
        // an argument as the program reads it back from its command line (the rules of the C runtime, which .NET follows on every system)
        private static string Quote(string a)
        {
            if (a.Length > 0 && a.IndexOfAny(new[] { ' ', '\t', '\n', '\v', '"' }) < 0) return a;
            var b = new StringBuilder("\"");
            int slashes = 0;
            foreach (char c in a)
            {
                if (c == '\\') { slashes++; continue; }
                if (c == '"') b.Append('\\', slashes * 2 + 1);
                else b.Append('\\', slashes);
                slashes = 0;
                b.Append(c);
            }
            b.Append('\\', slashes * 2).Append('"');
            return b.ToString();
        }
        // the input is written while the outputs are read, so that none of them waits on a full pipe
        private static (long, string, string) Start(string path, IReadOnlyList<string> args, string input)
        {
            try
            {
                var utf8 = new UTF8Encoding(false);
                var info = new System.Diagnostics.ProcessStartInfo(path, string.Join(" ", args.Select(Quote)))
                {
                    UseShellExecute = false, CreateNoWindow = true,
                    RedirectStandardInput = true, RedirectStandardOutput = true, RedirectStandardError = true,
                    StandardOutputEncoding = utf8, StandardErrorEncoding = utf8
                };
                using (var p = System.Diagnostics.Process.Start(info))
                {
                    var error = p.StandardError.ReadToEndAsync();
                    var feed = Task.Run(() =>
                    {
                        try { var bytes = utf8.GetBytes(input); p.StandardInput.BaseStream.Write(bytes, 0, bytes.Length); p.StandardInput.Close(); }
                        catch (Exception) { }
                    });
                    string output = p.StandardOutput.ReadToEnd();
                    p.WaitForExit();
                    feed.Wait();
                    return (p.ExitCode, output, error.Result);
                }
            }
            catch (Exception e)
            {
                return (-1, "", "the program cannot start: " + e.Message);
            }
        }
        /// <summary>Runs the program allowed under the name with the arguments, gives it the input and waits for its end: the Process that follows, the exit code (-1 if the name is not allowed or the program does not start), the output and the error output.</summary>
        public static (Process, long, string, string) Run(Process p, string name, IReadOnlyList<string> args, string input)
        {
            if (p == null) throw new ArgumentNullException("p");
            if (name == null) throw new ArgumentNullException("name");
            if (args == null) throw new ArgumentNullException("args");
            if (input == null) throw new ArgumentNullException("input");
            string path;
            if (!p._programs.TryGetValue(name, out path)) return (p, -1, "", "the program '" + name + "' is not one that this Process may run");
            var r = p._run(path, args, input);
            return (p, r.Item1, r.Item2 ?? "", r.Item3 ?? "");
        }
        /// <summary>Starts the program allowed under the name with the arguments, for a dialogue: the Process that follows and the number of the session (1 or more), or -1 if the name is not allowed or the program does not start.</summary>
        public static (Process, long) Start(Process p, string name, IReadOnlyList<string> args)
        {
            if (p == null) throw new ArgumentNullException("p");
            if (name == null) throw new ArgumentNullException("name");
            if (args == null) throw new ArgumentNullException("args");
            string path;
            if (!p._programs.TryGetValue(name, out path)) return (p, -1);
            ISession session;
            try { session = p._open(path, args); }
            catch (Exception) { return (p, -1); }
            if (session == null) return (p, -1);
            p._count++;
            p._sessions[p._count] = session;
            return (p, p._count);
        }
        /// <summary>Writes the text to the input of the session, as it is; nothing happens for a session that has ended or that is not one.</summary>
        public static Process Write(Process p, long id, string text)
        {
            if (p == null) throw new ArgumentNullException("p");
            if (text == null) throw new ArgumentNullException("text");
            ISession session;
            if (p._sessions.TryGetValue(id, out session)) session.Write(text);
            return p;
        }
        /// <summary>The next line that the session writes, without its end of line: None at its end, for a session that is not one, or when no line came within ms milliseconds.</summary>
        public static (Process, Option.Option_string) ReadLine(Process p, long id, long ms)
        {
            if (p == null) throw new ArgumentNullException("p");
            ISession session;
            string line = p._sessions.TryGetValue(id, out session) ? session.ReadLine(ms) : null;
            if (line == null) return (p, new Option.Option_string.None());
            return (p, new Option.Option_string.Some(line));
        }
        /// <summary>Ends the session: its input is closed and the program is given 2 seconds to end before it is stopped; the exit code (-1 if it was stopped, or for a session that is not one).</summary>
        public static (Process, long) Stop(Process p, long id)
        {
            if (p == null) throw new ArgumentNullException("p");
            ISession session;
            if (!p._sessions.TryGetValue(id, out session)) return (p, -1);
            p._sessions.Remove(id);
            return (p, session.Stop());
        }
        private static string _text(IReadOnlyList<int> xs)
        {
            if (xs == null) throw new ArgumentNullException("xs");
            var b = new StringBuilder(xs.Count);
            for (int i = 0; i < xs.Count; i++) b.Append(char.ConvertFromUtf32(xs[i]));
            return b.ToString();
        }
        private static IReadOnlyList<int> _points(string s)
        {
            var r = new List<int>(s.Length);
            for (int i = 0; i < s.Length; i++)
            {
                if (char.IsHighSurrogate(s[i]) && i + 1 < s.Length && char.IsLowSurrogate(s[i + 1])) { r.Add(char.ConvertToUtf32(s[i], s[i + 1])); i++; }
                else if (char.IsSurrogate(s[i])) r.Add(0xFFFD);
                else r.Add(s[i]);
            }
            return r;
        }
        internal static (Process, long, IReadOnlyList<int>, IReadOnlyList<int>) _quod_pub_run(Process p, IReadOnlyList<int> name, IReadOnlyList<IReadOnlyList<int>> args, IReadOnlyList<int> input)
        {
            if (args == null) throw new ArgumentNullException("args");
            var r = Run(p, _text(name), args.Select(_text).ToList(), _text(input));
            return (r.Item1, r.Item2, _points(r.Item3), _points(r.Item4));
        }
        internal static (Process, long) _quod_pub_start(Process p, IReadOnlyList<int> name, IReadOnlyList<IReadOnlyList<int>> args)
        {
            if (args == null) throw new ArgumentNullException("args");
            return Start(p, _text(name), args.Select(_text).ToList());
        }
        internal static Process _quod_pub_write(Process p, long id, IReadOnlyList<int> text)
        {
            return Write(p, id, _text(text));
        }
        internal static (Process, Option.Option_string) _quod_pub_read_line(Process p, long id, long ms)
        {
            return ReadLine(p, id, ms);
        }
    }
}
"""

/// ProcessModule.cs, in the namespace of the program.
let csharpProcessRuntime (ns: string) = csharpProcessRuntimeTemplate.Replace("NAMESPACE", ns)
