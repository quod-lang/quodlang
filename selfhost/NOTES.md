# A compiler of Quod in Quod: notes

Each part is checked with `quod check`; the parser and the type checker need `--budget 1800`.

## The lexer (December 2026, Quod 0.15)

`lexer.quod` is the lexer of Quod, written in Quod: about 320 lines and 35 declarations, verified
in about 27 seconds (346 proof obligations; the first version, with guards instead of properties,
took 6).

**It matches the lexer of the compiler** (`src/Quod/Lexer.fs`). Compiled to Python and run on the
41 `.quod` files of the repository (about 16,800 tokens), it gives the same tokens as the compiler,
with the same kinds, values and positions. On 12 erroneous inputs, it gives the same message at
the same position. It differs on purpose in one way: it stops with a `Bad` token after the tokens
before the error, where the compiler raises an exception.

It is written as functions of one expression. Each step is computed by `step`, which does not
call itself. `lex_from` calls itself last in every case, so it runs as a loop whatever the
length of the text. Positions are offsets in the text; lines and columns can be computed from them.

### What it showed

1. **A fact about an expression function had no place to go.** An expression function is known
   by its definition, and the definition determines its result. Yet an `ensures` that states a
   fact about it (`i < n` for the position after a step) was refused as underspecified, unless the
   contract determined the result on its own. A lemma could not carry the fact either: a lemma is
   called from a statement, and an expression function has none. The first version of the lexer
   checked in `lex_from` that each step moves forward, a guard that never fires.
   **Since 0.15.1, `property`** states such a fact: proved, known to callers, outside the
   completeness check. Treating every `ensures` of an expression function this way was tried
   first, and dropped: a weak contract would then pass silently, where the completeness check
   makes an agent state what it means, and finds the bug in the body. `ensures` keeps that role.
   The lexer now has 8 `property` clauses and no guard in `lex_from`.
   One guard remains, in `symbol_token`: no symbol is empty, but the solver does not prove it of
   the literal list of 30 strings (`forall k in 0..len(symbols()): len(symbols()[k]) >= 1`).
2. **Quantifiers are for contracts only.** `exists k in 0..len(keywords()): keywords()[k] == w`
   cannot be computed. A search is written as a recursion on an index (`keyword_from`), with its
   measure. This is expected, but it is the most common small cost.
3. **The Python of a call to another module was quadratic.** Quod code called the public function
   of the other module, which checks its arguments again, including a scan of each string for
   lone surrogates. Each `strings.occurs_at(s, ...)` scanned the whole text. Lexing the 41 files
   took 16.4 s. Since 0.15.1, a proved caller calls the implementation of the other module, and
   the same run takes 0.16 s. C# already did this.
4. **What was not missing.** The language needed no new feature. `string` as `seq<char>`, slices,
   `code` and `char_of` (with its obligation that a `\u{...}` escape is a scalar value), enums with
   string fields, the `match` expression and statement, and measures on indices were enough.

## The parser (December 2026, Quod 0.15.1)

`parser.quod` is the parser of Quod, written in Quod. It has about 2,000 lines (the compiler's
`Parser.fs` has 860), with 151 functions and 22 types. It is verified in about 4 min 30 s
(1,382 proof obligations, the lexer's included); this is above the default time budget of a
check, so it is checked with `--budget 1800`.

**It matches the parser of the compiler.** Both trees were printed as S-expressions, with every
span as line:col. The comparison covered four sets of inputs:
- **The 41 `.quod` files of the repository:** the same trees, node for node and span for span.
  The Python takes 0.32 s for all of them.
- **12 inputs with lexing errors:** the same messages at the same positions.
- **656 mutants of these files** (a token removed, inserted or replaced; 574 of them are errors):
  the same result for every one.
- **69 inputs written by hand,** one for each rare message (`var`, `for`, `:=`, a generic lemma,
  a duplicate clause, a late `import`, a `match` statement whose case is not a block, ...): the
  same result for every one.

Together they produce 45 different messages. The lexer's tokens get an end marker,
`lexer.End`, which the lexer itself never produces.

It is written like the lexer: functions of one expression. Each function reads from a position
and gives what it read with the next position (`Got`), or a message and an offset (`Stuck`).

### What it showed

1. **The recursion of a parser is mutual, and its measure has two parts.** An expression holds
   expressions, a block holds statements that hold blocks. Each function has
   `decreases len(ts) - i, LEVEL`. A call either moves forward, or stays at the same position
   with a lower level (`expr` 30 > `iff` 29 > ... > `primary` 20). The measures in parts of 0.14
   were enough for this.
2. **Each function says that it moves forward, with a `property`.** 120 functions have
   `property match result { Got(_, n) => i < n && n < len(ts), Stuck(_, _) => true }`. Without
   this property, no call after a read could be proved to decrease the measure. The property
   added in 0.15.1 for the lexer is what makes this parser possible.
3. **The solver needs short functions.** These cases ran out of time or hit an internal limit:
   - a long `if` chain whose branches hold nested `match`es;
   - a function with two recursive calls that each append to a sequence;
   - a property with a subtraction on a `nat`.
   Each case was fixed by giving every compound branch its own function. The parser is longer for
   this reason: `loop_clauses`, `loop_clause` and `loop_body` do the work of one F# `while`.
   A counterexample was never what blocked; the time limit was.
4. **Backtracking is free.** The compiler reads a `match` statement by marking its position,
   trying, and restoring. Here, `match_probe` reads ahead and gives a `bool`. Nothing is
   restored, since nothing changed. If the probe fails, the `match` is read as an expression,
   which stops on the same error, if there is one.
5. **A struct has no update syntax.** To add a clause to a function's contract, all six fields of
   `Clauses` must be rebuilt (`with_expr`, `loose_relation`, ...). This is the main source of
   boilerplate, and a candidate for the language.
6. **Python renames `case`.** A field named `case` becomes `case__q` in Python, since `case` is
   a keyword there. The renaming works; a reader of the generated objects only has to know it.

Since the type checker, the types of the tree are in `tree.quod`, which the parser imports: a
module that reads the tree does not import, and prove again, the parser. The parser now has 1,398
proof obligations.

## The type checker (December 2026, Quod 0.15.1)

`typecheck.quod` is the type checker of Quod, written in Quod: about 3,900 lines, with 369
functions and 33 types; the compiler's `Typecheck.fs` has 1,290 lines. It reads the tree of the
parser and builds the typed tree of `typed.quod`, as `Typecheck.fs` builds the one of `Typed.fs`.
It is verified in about 7 min 30 s (1,780 proof obligations, with those of the modules it imports).

It covers the whole language:
- expressions and statements, `match` expressions and statements;
- contracts, `run_by`, lemma calls;
- the graph of calls and its cycles;
- the check that every type has a finite value;
- generics, checked as the compiler does: a copy of each generic function and type for each list
  of type arguments it is used with (`Option__int`, `first__seq__int`).

`modules.quod` (650 lines, 615 proof obligations, proved at the first try) does what `Modules.fs`
does. It reads the graph of imports and reports cycles, missing modules and a local file that
hides a module of the standard library. It checks each call against the module it names: a call
by the short name or the full name, a missing `import`, a private function, a function that does
not exist. Then it flattens the program, so that a function of module `m` is named `m.f`. The
host reads the files and gives every module the program may import, already parsed.

**It matches the type checker of the compiler.** Both sides printed the errors (with function,
message and span) and the typed tree, node for node, with every type and span. The comparison
gave the same output on:
- **the 31 `.quod` files of the repository without `import`, and 620 mutants of them;**
- **122 inputs written by hand,** for the rare messages;
- **38 programs with generics and 759 mutants of them;**
- **38 programs with modules written by hand** (each a folder: cycles, missing and shadowing
  modules, syntax errors in a module, private functions, qualified cases, generics across
  modules, ...), **760 mutants of them** (one token changed in one of their files), and
  **the 70 files of the repository that import**, this checker among them.

Together these inputs reach every message of `Typecheck.fs` and `Modules.fs`.

Before 0.15.2, one difference was left on purpose: an error in a type of an imported module was
reported by the compiler in the program's file (see 4 below). Both now put it in the module's file.
The Python takes 3 s to check the 70 files.

The state of the checker is a value. The compiler keeps it in mutable fields: the errors, the
scopes, the counters that name locals, the copies of generics still to check. Here each function
takes a `St` and gives it back with what it built. A `match` on the pair names both parts, as a
`let` would.

### What it showed about the compiler (all four fixed in 0.15.2)

1. **A generic used with `Opt<nat>` was refused.** With `fn is_yes<T>(o: Opt<T>) -> bool`,
   `is_yes(a)` for `a: Opt<nat>` gave "argument 'o' has type Opt__nat, but Opt__int is
   expected". The type argument is inferred as `int`, since `nat` becomes `int` when two types
   are joined. A `nat` alone is accepted where an `int` is expected; a type that holds one is not.
   Now a `nat` stays a `nat` inside the arguments of a data type.
2. **Polymorphic recursion made `quod check` run forever.** A generic function that calls
   itself through another one with a larger type argument needs a new copy at each level. The
   compiler stops at 8 levels for types, but not for functions; it ran out of memory (25 GB) on
   one such program. Both checkers now stop at 8 levels for functions too.
3. **Two types of the same name were accepted.** The last one won, without an error. They are now
   refused.
4. **An error in a type of an imported module was put in the wrong file.** Such an error has no
   function, so `Modules.inFile` kept the program's file, while the span is that of the module.
   The message then pointed at a line of the program that has nothing to do with it. The checker
   now keeps, with the place where a type is written, the function or the type that wrote it, and
   reports the error in the file of its module.

### What it showed about the language and the solver

5. **A function of 7 lines can make `quod check` hang.** The per-query time limit does not stop it.
   It is this one:
   ```
   fn missing(names: seq<string>, seen: map<nat, bool>, k: nat) -> string
     decreases len(names) - k
   {
     if k >= len(names) { "" }
     else if k in seen { missing(names, seen, k + 1) }
     else { "'" + names[k] + "'" + (if missing(names, seen, k + 1) == "" { "" } else { ", " + missing(names, seen, k + 1) }) }
   }
   ```
   It was rewritten with a helper that takes the result of the recursive call as an argument.
6. **A large struct in the state makes the solver give up.** Keeping whole function declarations
   in `St` (for the copies of generics) produced axioms of 800 KB, and z3 hit its resource limit.
   Each `nat` deep in a struct adds a well-formedness fact. The copies are now kept as names, and
   the declarations are found again when they are checked.
7. **Proofs are fragile when a shared type changes.** Adding the place of each `import` to the
   tree made two functions of the parser run out of time; one of them had not changed. One was
   split, the other got a guard that is always true (`sym(ts, k, "}") && k + 1 < len(ts)`) to say
   again a fact of a property. A function that is proved is not proved for good: a change
   elsewhere can undo it. Also, a recursive function whose result is a `nat` is not known to be
   `>= 0` when the recursive call is used in an arithmetic expression; the result needed a
   property.
8. **Imported modules are proved again at each check.** A check of the type checker proves
   `tree.quod`, `typed.quod`, `option` and `strings` again. `--function` does not narrow the
   check. Most of the cost of a change is in what was not changed.
9. **Two builds in one output folder overwrite each other's modules.** The parser and the type
   checker both write `option.py`, each with the copies of the generics it uses; the second build
   removes the copies of the first. The test harness merges them.

### Next

- An agent trial on the same problem: can an agent write the lexer, or a part of the parser, from
  the reference alone?
- The proof obligations: the checker builds the typed tree; the next piece turns it into what the
  solver reads.

## The Python generator (December 2026, Quod 0.15.3)

`codegen.quod` turns the typed tree into Python, as `CodegenPython.fs` and the parts of
`Codegen.fs` it uses do: about 2,330 lines, verified with `--timeout 60` in about 5 min 30 s
(1,478 proof obligations, with those of the modules it imports). It covers the whole language:
expressions, statements, `match`, loops and the rewriting of a tail call as a loop, updates in
place of a list or map that is not used again, the checks of contracts at run time, records and
sums, generics, modules and the four preludes. `module_code(p, m, source, version, mode)` gives
the Python of one module; `mode` is `proved`, `checked` or `allrequires`, as in the compiler.

**It matches the generator of the compiler.** Both sides generated the Python of each module of
each program, in the three modes, and the outputs were compared as text. They are the same on:
- **the 103 files of the repository that check;**
- **2,369 more files**: the programs and mutants of the comparison of the type checker that type-check;
- **a file written by hand** for the forms the corpus does not reach (`.extend(`, `.pop(`,
  `sorted` with a key);
- **the files of this folder**, this generator among them (5.5 MB of Python).

**It reaches a fixpoint.** The Python that this generator writes for the compiler of Quod in Quod
(lexer, parser, modules, type checker, generator) runs, and given the same files it writes the
same Python again, byte for byte. The compiler in Quod now compiles itself to Python; the F#
compiler is needed only for the proofs.

### What it showed

1. **`--function` made the work possible.** A change to one function was checked in seconds
   instead of minutes; the whole file was checked at the end of each part.
2. **One function needed more than the default time limit.** `gen_items`, which glues a block of
   statements together, proves in 1 min 24 s with `--timeout 60`; at 10 s its measure and an
   index were not proved. It was split once (`glued`), and a `match` was moved into it; the rest
   was time.
3. **Arithmetic on `nat` in a large function makes the solver time out.** About 40 obligations
   of the form `n + fresh_count(e) >= 0` timed out in the functions that generate statements.
   Small helpers that hold the sum (`after(n, e)`, `lo_after`, `arms_after`), each with its own
   contract, removed all of them.
4. **Structural recursion through a generic accessor works.** The tree has many kinds of node;
   instead of one function per kind, `parts(e)` and `part(e, k)` give the children of any node,
   and the functions that walk the tree decrease `e, 0, parts(e) - k`. The solver proves these
   measures quickly, and refused a deliberate fault in one.
5. **Mutable counters become a mirror function.** The compiler names its temporaries with a
   counter it increments while it writes. Here `fresh_count(e)` says how many names an
   expression takes, in the order the compiler takes them, and each statement returns the text
   and the next free number (`Out { text, n }`).
6. **Error hints of the parser look inside strings.** After a real syntax error, the hint
   "Quod has no 'for' loop" was given for the word `for` inside a string literal of the
   generated text. To fix in the compiler.
7. **Two forms were refused that a writer reaches for:** `match (if ...)` does not parse, and
   `set_of` takes only a literal list. Each needed a helper.

## Struct update (December 2026)

`p with { x: 1 }` was added to the language and to both compilers in the same change. The
compiler in Quod follows the F# one: its parser reads the new form, `modules.quod` renames the
calls inside it, and its type checker lowers it the same way. Nothing changed in the two
generators: the form becomes a constructor call, `P(1, p.y)`, when `p` is a variable or a field of
one, and a `match` that reads the value once otherwise. Both compilers give the same Python, the
same errors and the same typed trees on a set of programs that use it, and the fixpoint holds.

### What it showed

1. **Adding to the language costs about twice the work, and the second half is checked.** The
   mirror was written after the F# change, and the comparison found no difference.
2. **A value passed as an argument is no longer known to be part of the tree.** `with_field`
   first took the value of the field as a parameter; its measure (`decreases e, ...`) could not
   be proved, because nothing said that the value was inside `e`. It now reads the value from
   `e` itself.
3. **Repeated large terms make the solver time out.** `with_parts` named the place of the field
   (`field_index(struct_fields(...), ...)`) five times, and two of its preconditions needed 60 s.
   Moving the work on one field into `with_field`, which takes that place as a parameter, made
   every obligation pass within the default time limit.
4. **`in` works on maps and sets, not on sequences.** A search function (`place_in`) took its
   place.
5. **The compiler in Quod now uses it.** 42 places rebuilt a struct field by field to change one
   or two fields: 25 in the type checker (most on its state `St`, 8 fields), 10 in the parser,
   4 in `modules.quod`, 3 in the generator. A script rewrote them as `with`; it skipped the
   places where the variable was of another type with fields of the same names (`R(fail(e),
   ms.st)`). Every file was proved again at the first try, with the same counts of obligations
   (629, 1,428, 1,873, 1,478), and the fixpoint holds. Two `nat` fields side by side
   (`key_start`, `key_stop`) can no longer be swapped by mistake in these places.

## The verifier (December 2026, Quod 1.0.0)

The verifier is the last part of the compiler written in Quod. With it, Quod goes from the text
of a program to its verdict with its own compiler: `selfhost/quod.quod` imports every part, and
`selfhost/host/selfquod.py check FILE` prints the reports of `quod check`.

It is four modules:
- **`smt.quod`** (3,755 lines) writes what z3 reads, as `Vcgen.fs` and `Smt.fs` do: sorts and
  axioms, datatypes and their sizes, the prelude of each program, expressions, statements, loops,
  definitions, termination, the checks of each function, completeness and `loose`, and the
  inputs a `requires` pins (`--require-contracts`). It also reads z3's answers: the values of a
  model become counterexamples, and each answer becomes a verdict and its message.
- **`eval.quod`** (1,448 lines) runs a program on given inputs, as `Eval.fs` does.
- **`concrete.quod`** (2,326 lines) runs each function on many inputs before the proof, as the
  compiler does, to find a counterexample the solver did not give, or to confirm one it gave.
  Its random inputs are those of .NET's `Random(7)`, drawn in the same order, so both sides try
  the same inputs. When few inputs satisfy a `requires`, it asks z3 for some.
- **`style.quod`** (778 lines) classifies each contract (properties, model, restated body,
  missing) and lists what a reviewer must read, as `ContractStyle.fs` does.

**The host runs z3; Quod decides.** A program in Quod cannot start a process, and the verifier
did not get a capability for it. `smt.quod` gives the commands in stages; the host
(`selfhost/host/selfquod.py`, about 500 lines of Python) sends them to z3, and gives each answer
back to a function of `smt.quod` or `concrete.quod`. The host holds no rule of the language: it
reads the files, keeps z3's frames to retry a check on a fresh solver, as `Smt.fs` does, and
prints. All the parts together hold 9,054 proof obligations, with the modules of the standard
library they import; checked one module at a time, through the cache, they take 56 minutes. Its
Python modules are built by `quod build selfhost/quod.quod --target python --timeout 60
--budget 30000 -o selfhost/host/py`, which proves every part of the compiler in Quod first.

**It matches the compiler.** It was compared in three stages:
- **the text sent to z3**: the same commands as `quod check --smt-log` on the files of the
  repository, piece by piece (axioms, expressions on 103 files, 25,815 lines; the prelude on 104
  files, 21,055 lines; definitions and the checks of each function on the files that verify);
- **the runs**: 26,851 random runs of the evaluator give the same results as `Eval.fs`, and the
  runs before the proofs the same inputs and the same outcomes as the compiler's;
- **the reports**: on 41 files (programs that verify, the buggy examples, and programs with
  timeouts, `loose`, underspecified contracts), the host gives the same reports as `quod check
  --json`: the same obligations failed, the same messages, counterexamples, witnesses, reasons
  and sources of evidence. The run took 84 minutes. The styles of contracts are the same on the
  103 files of the repository.

**Not covered.** The time budget of a whole check (`--budget`) is not in the host. The inputs a
`requires` pins (`--require-contracts`) are written in Quod but were not compared with the
compiler. `selfquod.py build` writes Python only, and refuses a program that uses the console,
files, clock, random numbers or the network: their runtimes are Python text inside the compiler,
not Quod. Sealed contracts, proposals, `quod run` and the MCP server stay in F# (the C# generator followed in 1.0.1).

### What it showed

1. **A dialogue does not need a capability.** The verifier talks to z3: it asks for the values
   of a model, then reads them. Writing it as functions that take the last answer and return the
   next commands kept the language as it is.
2. **Mutually recursive functions on fuel need measures in tiers.** The functions that read a
   value of a model call each other on the elements, the lists and the fields. The measure
   `(fuel, 0)` for an element, `(fuel, 1, len - k)` for a list and `(fuel, 2, ...)` above made
   every call decrease; two functions at the same tier needed one more part.
3. **Large functions time out; splitting them works.** The evaluator's `ev_binary` and the
   verifier's `expr` were split into helpers, each with its own contract, until every obligation
   passed at the default time limit.
4. **The verifier is heavy on large programs.** The type checker in Quod sends z3 a stream of
   1.4 GB, most of it facts about the types of the parameters of the parse tree. The compiler
   does the same; it is a place to make both faster.
5. **A defect of the compiler.** In a long session z3 counts its resource limit from the start,
   so the limit can run out on a command that is not a check; `quod check` then reports an
   internal error instead of a timeout. Seen with `--timeout 5` on `smt.quod`. To fix.

### Next

- The C# generator in Quod, with the choice of the version of C#.
- The time budget and the pinned inputs in the host, compared with the compiler.

## The C# generator (December 2026, after 1.0.0)

Written in one day, 9 December 2026, by the plan below; what was done is at the end of the
section. The plan, from a reading of `CodegenCSharp.fs`:

**Size.** `CodegenCSharp.fs` is 1,311 lines, more than twice `CodegenPython.fs` (584). The
Python generator in Quod took 2,330 lines for 584 + the parts of `Codegen.fs` it uses; the C#
one should take 4,000 to 5,000, in a module of its own, `csharp.quod`, that imports
`codegen.quod` for what both share: `module_view`, `without_contract_only_helpers`,
`imported_modules` and the work on names.

**What is new compared with Python.**
- **State.** The F# generator is a class with mutable state: the helpers used (`used`), the
  equality functions to write, in the order they were needed (`eqs`, `eqOrder`), and the names in
  scope, each declaration getting a name of its own because C# refuses a name declared again in an
  inner block (`names`, `types`, `taken`). In Quod this is a state record threaded through the
  generation, as `Out { text, n }` is in the Python generator, with `with` to update it.
- **Types.** `csType` and the conversions at the public boundary: `fromCaller`, `toCaller`,
  `frozen`, `exposed`, `hashOf`, `widen` / `narrowType` (lists of `int` exposed as `long` or
  `BigInteger`). Each is a recursion on the type with a depth for the lambda names.
- **The runtime text.** About 200 lines of C# helpers (`helpers`), written only when used. Long
  string literals are constants for the solver, so they cost nothing to prove.
- **The C# version.** `modernize` rewrites the text for C# 8 (`#nullable enable`) and C# 10 (file
  namespace, one level less indentation); `parseLangVersion` reads `7.3`, `12`, `latest`.
- **The class.** `generateInner` (about 270 lines): name clashes between a function and a type
  (`Level` / `LevelOf`), the namespace check, records and sums as classes, public wrappers that
  check `requires` at the boundary, the root class shared with the imported modules.
- **Not in Quod.** The C# runtimes of the console, files, clock, random numbers and network
  (`Capabilities.fs`) are C# text; as for Python, a program that uses them is refused.

**Steps, each with its comparison against the F# generator** (same harness as for Python: the
text of each module of each program, in the modes `proved`, `checked` and `allrequires`):
1. names, `csType`, `literal`, `xml`, `modernize`, `parseLangVersion`: compared on lists of names,
   types and versions;
2. the state record and the expressions (`Expr`, `Call`, `Collection`, `Eq`, `NatTest`):
   compared through small programs whose bodies are single expressions;
3. statements and loops (`Stmt`, `Block`, `Check`, in-place updates);
4. the boundary conversions and the class (`generateInner`): the whole text, on the 103 files of
   the repository and the mutants of the comparison of the Python generator, for C# 7.3, 9, 10
   and 14;
5. `dotnet build` of a sample of the generated files, as the tests of the compiler do, and
   `selfquod.py build --target csharp`.

**Cost.** By the Python generator: about a week of sessions. Each step should be checked with
`--function` while it is written, then with one check of the module at its end, one module at a
time, with a progress file.

### What was done

`csharp.quod`, about 2,900 lines (less than planned: the conversions at the boundary are short
recursions on the type, and the helpers are one table). It is verified on its own with
`--timeout 60 --budget 30000`, like the rest of selfhost (2,670 obligations, 1,476 of them in the
modules it imports).

- **State.** `G { used, eqs, names, types, taken, ntaken, refused }` is threaded through the
  generation; every function returns `R(text, g)`. The order of `eqs` is the numbering of the
  equality functions, so the walk keeps the compiler's order of evaluation exactly: a value is
  written before the name it is bound to, except for a map or a set changed in place.
- **Refusals.** The compiler raises `Refused` and stops; here the first refusal is kept in
  `g.refused` and the generation goes on, its text thrown away. The first one is the compiler's,
  because the refusals are recorded in its order (the parameter types of a signature before the
  body).
- **The helpers.** Their table (31 helpers, 8,600 characters of C#) is generated from the
  compiler's, read from `Quod.dll`, so the text cannot drift by a copy.
- **The entry points.** `generate`, `generate_in` (one module of a flattened program),
  `collision` (two files that would be one class or one file) and `module_csharp`;
  `selfquod.py build --target csharp`, with `--namespace`, `--csharp-version` and
  `--check-requires all`.

**Comparison with the F# generator.** At each step, on the 516 distinct programs of the
repository without imports and the 240 programs written in the tests of the compiler:
1. names, types and versions: the same results on 1,818 inputs;
2. expressions: the same text for 3,545 expression bodies and 1,946 contracts checked at run time;
3. statements: the same body for 5,346 functions, proved and checked at run time;
4. the whole file: identical for 3,642 files (proved and checked, C# 7.3 and 14, and with
   `--check-requires all`), and the same 42 refusals;
5. `selfquod.py build --target csharp` against `quod build --target csharp` on 9 programs with
   modules (the standard library and modules of their own): every file identical, 11 builds,
   and the same refusal for two files that would be one class. The C# written by the Quod
   version compiles with `dotnet build`, without a warning.

Not compared: the capabilities (console, files, clock, rand, net), whose C# runtimes are not
written in Quod, so `selfquod.py` refuses a program that uses them, as it does for Python.

### What it showed

- The comparison found two real errors, both in the Quod version: two arguments swapped in an
  in-place assignment of a list, and the rule for when a class needs the `with` helper (`if c then
  a; b` on one line, in F#, keeps `b` inside the `if`). Neither was found by the proofs: the
  contracts of a code generator say little about its text.
- The measures were the work of the proofs: of the 295 new functions, 5 needed a precondition
  (`k < parts(e)`) or a depth spent in the right place, and 1 a time limit of 60 s; nothing else.

## The compiler compiled to C# (December 2026)

The compiler in Quod, built with its own C# generator, runs as a .NET program: the bootstrap of the
second target.

### What was done

- **Maps and sets in classes.** The C# generator refused a struct or a sum that holds a map or a
  set. It now keeps its own copy (`_quod_mfreeze` for a map, `new HashSet<>` for a set, in and
  out), compares them by content and hashes them by their count. `csharp.quod` mirrors it (2,691
  obligations).
- **`--int big`.** Quod's `int` and `nat` are a checked `long` in C# by default (`--int 64`): an
  overflow throws. With `--int big` they are a `BigInteger`, exact at any size, and the helpers
  follow. The name is the target's choice, not C#'s: Python's integers are already exact, and a
  Rust target will take the same option. In `csharp.quod`, `selfquod.py` and the MCP server.
- **The host,** `selfhost/host/cs`: `Host.cs` (the command line, the z3 process and the report,
  like `selfquod.py`) and `selfquod.csproj`. The compiler is generated into `gen/`, not committed:

  ```
  quod build quod.quod --target csharp --int big --namespace Quod.Self --skip-proofs -o host/cs/gen
  cd host/cs && dotnet build -c Release
  ```

  It runs the compiler on a thread of 1 GB of stack, as `selfquod.py` raises Python's limit.
- **`quod build --skip-proofs`.** Generates the code without proving it, for this use: modules
  checked one by one, regenerated many times. The output says it was not proved, and nothing goes
  in the proof cache. `check` refuses the option.

### Results

- **The same reports.** `selfquod check` in C# against `quod check` on the 41 programs of the
  verifier's comparison: identical reports on 40 of 41 once the note on the proof
  cache is left out; on the 41st, the F# compiler ran out of its 10 s on one obligation that the C#
  one proved, and that `quod check --reverify` proves too: the solver's timing, not the compiler.
- **Speed** on those 41 programs: the F# compiler 188 s, the C# one with `long` 203 s, with
  `BigInteger` 486 s. With `long`, 11 programs stopped on an overflow inside the compiler: those
  about `i64`, whose bounds of 2^63 take the compiler's own integers past a `long`. So the compiler needs
  `--int big`, and a `long` with a fall-back to `BigInteger` on overflow would recover most of the
  difference.
- **The C# generator in Quod, built to Python,** against the F# one after these changes,
  on 614 programs in eight modes (proved, checked, all requires, `--int big`; C# 7.3 and 14): the
  same text for 4,862 files and the same 50 refusals.

### What it showed

- **Proving the whole compiler again costs a day.** The key of a module in the proof cache is its
  text and the keys of the modules it imports: a change to `typecheck.quod`, low in the graph,
  makes every module above it proved again, and one z3 session proves them one function after
  the other, on one core of sixteen. A `build` of `quod.quod` after the changes of this section
  ran more than seven hours and was stopped. Two other things made it worse: a `check` of a module
  does not record that module in the cache (only the modules it imports), so checking the changed
  modules first did not spare the build; and `--timeout 2` makes z3 stop on its resource limit,
  reported as an internal error (defect 5 above). Hence `--skip-proofs` for regenerating, the full
  proof kept for releases, and next: record the root module in the cache, and prove in parallel.
- **The compiler's stack grows with the program.** Measured in C# (the pages of the stack a thread
  touched stay committed, so the committed part is its peak): 100 KB for a 1 KB program, 2.1 MB for
  `lexer.quod`, 3.2 MB for a program of 12 KB, about 250 bytes of stack per byte of source,
  imports included. In a browser, WebAssembly runs on the engine's stack, which a page cannot
  raise: about 1.3 MB of C# frames on Chromium's main thread and 2.7 MB in a worker. A playground
  in the browser needs the recursions that follow the length of the input turned into loops first.

## The Rust generator (December 2026, after 1.1.0)

The plan, from a reading of `CodegenRust.fs` (10 December 2026):

**Size.** `CodegenRust.fs` is about 1,100 lines, of which about 430 are runtime text and 250 the
capability modules written by hand. The generation itself (`Gen`, `generateIn`) is about 480
lines, smaller than the C# one: no boundary conversions, no version of the language, no
equality functions. Expected size of `rust.quod`: 1,800 to 2,500 lines, importing
`codegen.quod` (`module_view`, `tail_to_loop`, `cheap`, `nat_in_list`, `etext`, names).

**State.** The F# `Gen` keeps `refs` (the names that hold a `&T`), `types` (the type of each
variable, with `"quod result"` for the return type), `counter` (the `quod_f<n>` names, never reset
within a module) and `checking`. In Quod: a record `G { refs, types, counter }` threaded through
the generation as in `csharp.quod`, with `R { text, g }`. Constant for a module: a `Cx` with the
data types, `big` (--int big), `std` (no type of the program hides `Vec`, `Box`...), the
signatures of the whole program, the module and the root, and whether the function is checked.

**The runtime text.** Four functions (`runtime_head`, `runtime_i64`, `runtime_big`,
`runtime_tail`) generated from the compiler by `host/rust_runtime.fsx`, so the text cannot drift.

**Kept or left out.**
- `--runtime-checks`: kept (Check, checked arithmetic, `EToNat`, `EConvert`), as in the C#
  generator, so the whole text compares in the modes `proved` and `checked`; it is small.
- Capability modules: left out, as for Python and C#; `selfquod.py` refuses such a program.
- The literal past 64 bits without `--int big`: the same refusal, as an error text.

**Steps, each compared with the F# generator** (the harness of the C# work, `generateWith` in
place of `CodegenCSharp.generate`, modes `proved`, `checked`, `big`, `big+checked`):
1. names (`rs_name`, keywords, raw identifiers), `path_of`, `type_name`, `holds_by_value`,
   `escaped`, the types, the runtime texts;
2. expressions (`Own`, `Place`, `Ref`, `Value`, `As`, `Operands`, `Collection`);
3. statements, functions, run-time checks, the in-place updates (`push`, `insert`, `remove`);
4. the module (`generate_in`: header, runtime or `use`, types, functions) and
   `selfquod.py build --target rust`;
5. the whole text on the corpus of the C# comparison (764 programs), then `cargo build` of a
   sample, as the Rust tests of the compiler do.

### What was done

- **Step 1 (11 December 2026).** `rust.quod`, about 300 lines: `rs_name` and the keywords,
  `std_name`, a context `Cx { current, root, big, std, data }` in place of the compiler's
  thread-local variables, `path_of`, `type_name`, `rs_type`, `param_type`, `field_type` with
  `holds_by_value` (a walk with a depth, as `codegen.holds`), `escaped` and `text`, `data_decl`
  (the struct or the enum, its cases sorted by the codes of their names) and the runtime texts
  written by `host/rust_runtime.fsx`. Compared with the F# generator (the private functions by
  reflection, the declarations cut out of the whole text of `generateWith`): the same result for
  1,031 inputs (913 types in five contexts, with and without `--int big` and the plain names of
  the standard library, names, paths, literals) and the same declarations for the 614 programs of
  the corpus that load without imports (1,225 texts, `i64` and `big`; 87 programs have types), and
  for two programs written to reach the full paths (`struct Vec`), raw names, boxes inside tuples
  and the order of the cases. Verified with `--timeout 60 --budget 30000`: 1,551 obligations with
  the modules it imports, in 6 min 30 s; no function needed a contract of its own.
- **Step 2 (11 December 2026).** The expressions, about 560 lines: `value`, `place`, `own`,
  `borrowed`, `index_text`, `as_ty`, `ref_as`, the operands of a comparison, the values of cases,
  `match`, the quantifiers, the calls (the types of the parameters from `Cx.sigs`) and the
  operations on maps and sets. The names in scope are a `Sc { refs, types, checking }` given to
  each function; a match arm or a quantifier gives its own to what it holds, so nothing is
  restored. The only state of the compiler that an expression changes is the counter of the
  `quod_f<n>` names (the field of an enum read by a loop made of a tail call): here each part
  gets the counter before it, computed from what the parts written before it take
  (`fresh_count`, in the compiler's order, the sequence of a slice without an upper bound counted
  twice). So the text is a function of the expression, with no state threaded through it. The
  refusal (a literal past 64 bits without `--int big`) is the first one in the same order
  (`refusal`). Compared with the F# generator (`Gen.Value`, and `Gen.As` for an expression body,
  one `Gen` per expression, by reflection): the same text for the 60,906 expressions of the 614
  programs (requires, ensures, expression bodies, the expressions of the statements, also after
  `tail_to_loop`; `i64` or `big`, proved or checked at run time) and the same 6 refusals, then
  for a program written to reach what the corpus does not (`checked_neg`, `div_euclid`, full
  paths, raw names, `'\''`). Proofs: the measures had to be ranked so that a field read goes down
  from `place_path`, and the slice counted twice went through `fresh_before`: the solver could not
  show that the direct recursive value was a `nat`. Verified: 2,074 obligations with the modules
  it imports (598 of its own), in 4 min 40 s.
- **Step 3 (11 December 2026).** The statements and the functions, about 470 lines: `stmt` and
  `block` (a `let` binds an owned value, a block's names end with it), the in-place updates
  (`push`, `extend`, `insert`, `remove` on a local that is not a reference), the checks at run time
  (`check`: the message names the function, the contract by `codegen.etext` and the values of the
  parameters but the capabilities), `return` with the ensures checked, the invariants checked
  before every iteration and after the last, and `function`: the public function (its contracts
  as documentation, the `nat` parameters and the cheap requires asserted, the call) and the
  implementation (a parameter the body assigns copied to a local, the requires checked, the body,
  `unreachable!()` after a block that does not end with a return), after `tail_to_loop` unless it
  is checked. Between statements and from one function to the next the position
  `Pos { n, refused }` is passed on: the counter of names and the first refusal, each expression
  adding its own (`after`). Compared with `Gen.Function` (one `Gen` per program and mode, so that
  the counter goes on as in a module): the same text for the 10,730 functions of the 614 programs
  in four modes (`i64` or `big`, proved or every function checked) and the same 6 refusals.
  Not reached: the comment for a contract that reads the model of a capability (such programs are
  refused before). Verified the first time: 2,278 obligations (802 of its own), in 11 min 30 s.
- **Step 4 (11 December 2026).** The module, about 250 lines: `generate_in` (the header, the
  lemmas left out, `#![allow]`, `use std::collections` when a type or a signature holds a map or a
  set, the runtime in the module of the root file or `use super::<root>::quod_rt` in the others,
  the types, then the functions with the position passed from one to the next), `generate`,
  `module_rust` (what `build` writes for a module of a verified program), `output_file` and
  `collision` (two modules that would be one file where case is ignored). `quod.quod` imports
  `rust`, and `selfquod.py build --target rust [--int big]` writes the `.rs` of the root file and
  of each module it imports; a program that uses a capability is refused, as for the other
  targets. Compared with `CodegenRust.generateIn` (as `Pipeline.generate` calls it): the same
  module for the 614 programs in four modes (2,450 files, and the same 6 refusals), and for the
  three written for the earlier steps. Then `selfquod.py build --target rust` against `quod build
  --target rust` on 9 programs with modules (the standard library, modules of their own), in
  `i64` and `big`: every file identical, 18 builds; the collision rule gives the compiler's
  message on lists of names. A sample of these files (`i64` and `big`, three programs) compiles
  with `rustc` as a library crate without an error. Verified: 2,407 obligations (931 of its own).
  The C# host (`host/cs/gen`) was not regenerated: it does not need the Rust generator.

## Towards a playground in the browser (11 December 2026)

The compiler in Quod, built to Rust (`quod build quod.quod --target rust --skip-proofs`, 16 modules,
4 MB of Rust), compiles with `cargo` for the native target and for `wasm32-unknown-unknown`
(2.5 MB of WebAssembly). Building it found three defects of the Rust generator that no program of
the corpus had shown, fixed in `CodegenRust.fs` and in `rust.quod` alike: a `match` on a struct
was written `R::R { .. }` (it is `R { .. }`); a Copy field of a case, read after a tail call made a
loop, was a `&i64` where an `i64` was wanted; a field bound to its own name was written `a: a`,
which `-D warnings` refuses. A test covers the three. The two generators still agree: the 2,450
modules of the corpus and the 16 of the compiler are identical.

A host of 80 lines of Rust (`host.rs`, in the scratchpad) runs the front end: parse, load the
imports from a bundle of texts, type-check, then write the Python and the Rust of the program. In
Chromium (the browser pane of the desktop app), on the 41 programs measured for the C# host,
standard library and modules of their own included: all run, on the main thread and in a worker,
the largest (12 KB) in 1.6 s. The stack was the fear (see "The compiler's stack grows with the
program"): Rust frames are far smaller than those of C#, and a program a person writes stays far
from the limit. Synthetic programs: 13 KB of statements in one function, 33 KB of functions, 1,024
terms in one sum all run; what breaks is nesting, past 768 parentheses on the main thread and 400
in a worker, as a `RangeError` the page can catch and report. Two costs grow faster than the
length: the functions of a program and the statements of a function (about four times the time
for twice the length: 16 KB of functions take 4.5 s), and the terms of one expression (seven
times: 2,048 terms take 6.8 s).

What a playground still lacks is the proof: `selfquod.py` drives z3 as a process (the frames, a
second solver for isolated obligations, the counterexamples asked back). In a browser z3 is a
WebAssembly module of its own, and the driving written in Python has to move into the page.

**z3 in WebAssembly (11 December 2026).** Built by us from the sources of z3 4.12.1, the version
Quod drives natively, single-threaded, with Emscripten (`playground/z3`: the build script, the
patch, a wrapper of 40 lines). `z3_eval(text)` takes SMT-LIB commands and returns z3's answers,
as `z3 -in` does; one context between calls. 14.6 MB, 4.6 MB compressed; it loads in 80 ms. Two
things to change in the sources: four latent errors in templates never instantiated, which a
recent clang refuses (later versions of z3 fixed them), and the timer of a query, which starts a
thread: without threads there is no timer, and the resource limit Quod sets on each query
(`rlimit`, deterministic) is the only bound. The test: the commands Quod sent to z3 for five
programs (six sessions, 403 answers), replayed in the browser and by the native z3. Every
verdict is the same; the only difference is the values of one model (a witness that a contract
lets two results through: both models are valid). Speed: the longest session (168 obligations)
takes 10.0 s in the browser, 8.5 s natively.

Next: the driving of z3 that `selfquod.py` does (the frames, the second solver, the
counterexamples), moved into the host in Rust, which calls z3 through the page; then the page.

**Driving z3 from the host in Rust (11 December 2026, in progress).** `selfquod.py`'s Session, Run,
verify and summary, ported line for line to Rust (`driver.rs`, in the scratchpad for now), with z3
behind one function of text: a process natively (an `echo` marks the end of each answer), z3.wasm
through an import in a page. The report is identical to `selfquod.py check` on the programs tried,
natively and in Chromium. The compiler must be built with `--int big`: an `int` of Quod has no
bound, and the runs of a program with large numbers overflowed 64 bits. It was slower than Python,
from two copies Python does not make:

- A tail call made a loop copied every parameter at each call, the program (`cx`) included, even
  those the call passes unchanged (`let t = p; ... p = t;`). Those pairs now go (`dropSame` in
  `CodegenRust.fs`, `drop_same` in `rust.quod`): `prefix_sums` 40.7 s -> 3.6 s (Python: 6.6 s).
- `cx with { depth: ... }` in `eval.run` copies the context of the evaluator, which holds the
  whole program, at every call of a function run: 675 s of the 1,054 s a program of the bench
  spends running `price` (Python: 288 s in all). Python shares what a `with` does not change.

The plan for the second, chosen over splitting `eval.Cx` because it holds for every program built
to Rust: sequences, maps and sets become `quod_rt::Seq<T>`, `Map<K, V>` and `Set<T>`, an `Rc` of
`Vec`, `BTreeMap` and `BTreeSet`. A copy copies a pointer; reading goes through `Deref` (indexing,
`len`, `iter` unchanged); writing through `DerefMut` with `Rc::make_mut`, which copies only what
is shared. The generator changes the names of the three types (`vec`, `map`, `set` in `Gen`, the
same names in `rust.quod`), the literals (`vec![...]` and the collected maps and sets), and the
runtime's signatures (what it returns is a `Seq`, a `Map`, a `Set`). The public functions of a
generated module then take and return these types; `From<Vec<T>>` and the like convert.

Done the same day. `quod_rt::Seq`, `Map` and `Set` hold an `Rc`; the runtime and both generators
write them, and a change in place now computes its arguments before it borrows the collection (a
`DerefMut` has no two-phase borrow: `m.insert(k, m[&k] + 1)` no longer compiles as it was). The
corpus (2,450 modules) and the compiler's 16 modules are still identical between the two
generators; the Rust tests pass. `prefix_sums` verifies in 0.96 s (Python: 6.6 s); the program of
the bench that took 1,177 s, in 30 s (Python: 288 s), with the same report.

The same comparisons once more (11 December 2026, afternoon). Natively, the 44 programs give the
report of `selfquod.py check`, line for line; on the programs of the bench the Rust host takes 7 s
to 98 s where Python takes 46 s to 945 s. In Chromium (z3.wasm), of 41 programs: 36 give the native
report (three with the path of an imported module written relative), 3 differ by one obligation
at the time limit (z3.wasm has no timer: only the resource limit stops it), and 2 stop on the
browser's limit of the call stack (`Maximum call stack size exceeded`): `concrete.newlines` counted
the lines of a source with one call per character, not a tail call. Made a tail call (a loop in
every target), the two give the native report too: 38 of 41. One defect
found on the way: once a resource limit stops z3.wasm, its context cancels the next commands, even
after a `(reset)` (`push canceled`); the host in the browser now starts a new context
(`z3_reset`) and asks once more.

**The playground page (11 December 2026).** `playground/web/index.html` and `worker.js`: an editor, a
Check button (Ctrl+Enter), the report with each `main.quod(line,col)` a link to that place; the
standard library can be imported. The check runs in a worker, so the page stays usable; the
program is kept in the browser (localStorage) and sent nowhere. `playground/build.sh` builds the
compiler to WebAssembly and gathers the page, z3.wasm, the standard library and five examples
into `playground/dist` (about 10 MB, not committed). Tried in Chromium: binary_search verified in
0.3 s, the buggy max_index shows its three errors and their counterexamples, a program importing
`strings` checks in 7.7 s. Not yet on the site: `pages.yml` publishes `site/` as it is in the
repository, so the built files have to be committed there or built by the workflow.

## Towards a native `quod` from the compiler in Quod (11 December 2026)

The decision: ship the compiler written in Quod, built to Rust, as a native `quod`, with no Python
and in time no F#. It shows the language compiles itself, and it is faster (7 to 10 times
`selfquod.py` on the programs of the bench). The steps, each compared before the next:

1. The crate leaves the playground for `selfhost/rust` (the playground builds from there), and a
   binary `quod` does what `selfquod.py` does: `check` and `build` (Python, C#, Rust), with its
   options (`--timeout`, `--z3`, `--json`, `--require-contracts`, `--smt-log`, `-o`, `--target`,
   `--int`, `--namespace`, `--csharp-version`, `--check-requires`), its texts on stdout and stderr
   and its exit codes.
2. The same output as `selfquod.py`, program by program (the 44 of the comparisons), by batches; the
   same generated files on the examples.
3. What the F# `quod` has and `selfquod.py` has not, one at a time: `--function`, `--budget`, the
   proof cache, `--format msbuild`, `--skip-proofs`, `--output-file`, then `run`, `reference`,
   `seal`, `contract` and `mcp`.
4. The release builds it for Windows, Linux and macOS, first next to the F# `quod`, then in its
   place once the tests and the bench give the same results.

Step 1 is done: `selfhost/rust` holds the crate, and `cargo build --release --bin quod` gives a
`quod` of 10 MB with the standard library inside (`build.rs`), z3 taken beside it, from
`$QUOD_Z3` or the PATH. On the 44 programs of the comparisons, `quod check` prints what
`selfquod.py check` printed, line for line, in 0 to 98 s; `--json` is the same on five cases
(witness, counterexample, `loose`, a parse error, a type error), and `quod build` writes the same
files for Python, C# and Rust on two examples, and the same refusals.

Step 3 begun: `--function`, `--budget` and the proof cache (`driver::Settings`; `verify` keeps
selfquod.py's behaviour for the playground and the comparisons). As in Pipeline.fs and Vcgen.fs:
the functions not asked for (`--function`) and those of an imported module whose entry is in
`.quod-cache/proofs` are neither proved nor run, their contracts taken as true; past the budget
(300 s by default), an obligation is not sent to the solver, a function is not run, its
completeness not checked, and each function says how many of its obligations were not attempted.
`--reverify` leaves the cache out. Compared with the F# `quod` 1.1.0: `--function` gives the same
output on the functions of trees.quod and of a rejected program, and for an unknown name; the
cache the same counts (49 obligations from an earlier check on a program with two local modules),
a changed module proved again; a budget of 5 s ends a check of 98 s in 9 s (a run already started
is not stopped). The entry of a module is named by a SHA-256 of its text and of the modules it
imports (written here: the crate has no dependency), so the two compilers do not share entries.

Then `--format msbuild` (one line per diagnostic, with its code QUOD0001...), `--skip-proofs`
(build only; loaded and type-checked, no solver needed) and `--output-file` (the program's file
itself, its imported modules beside it as `name.g.cs`, as Quod.Build expects). Compared with the
F# `quod` of the repository: the same diagnostic lines in the MSBuild format on five cases, the same
files on three examples for the three targets with `--skip-proofs`, and with `--output-file` on a
program with two local modules, proved or not. One difference remains, from selfquod.py: a program
that does not load ends with `rejected: the program does not load or type-check`, where the F#
`quod` writes nothing after the diagnostics; to settle when the native `quod` replaces the F# one.

Then `quod reference`, `--version`, the usage and the reading of options of the F# `quod`, and
`quod contract` (by eval.quod, with a JSON reader in the host): the same output as the F# `quod`.

What is left before the native `quod` can replace the F# one, as found on 11 December:

- `quod run`: done (src/bin/quod/run.rs). eval.quod has a running mode (Ev.io): statement
  functions run, run_by is used, obligations are not computed again (the program is proved), a
  loop is run_loop, one call in tail position (a loop in the Rust code), and calls nest up to
  10000, as in the F#. The evaluator stays pure: the host answers the clock, rand and the network
  from the answers it gave so far, in order; at the first call it has not answered the run stops,
  the host makes it (the network by curl) and runs the program again from the start with one
  answer more. What console.say writes is printed as it is said. The verdict of a check or a
  build is remembered in `.quod-cache/NAME.verified` with the F# key (each quod reads the other's).
  On the examples (console, stdin, rand and clock, files, net with --allow-host and --header, the
  errors) the output is the F# one. Slower than the F# on long loops: a loop of 3 million turns
  takes 11 s, 1.5 s in the F# (each turn copies the environment and sorts its names, `restricted`).
- `quod parse`: done. printer.quod prints the tree back (Printer.fs: the functions only, a named
  type without its arguments, the fewest parentheses); it is proved (369 obligations). On the 60+
  sources of examples, selfhost and stdlib, and on syntax errors, text and --json, the output is the
  F# one. `--json` on check and build writes the F# diagnostics array.
- Sealed contracts: done. seal.quod holds what Seal.fs does with the tree and the text (the block
  of a function, the lock file read and written, what changed, the proposals and their refinement
  lemmas, `quod seal`'s choice); driver.rs reads the lock, puts the lemmas in the program, settles
  their diagnostics and says the seal note; `quod seal` (--fn, --remove, --lock, --accept) is in
  main.rs. A scenario of 22 commands (seal, weaken, strengthen, ask more, accept, signature,
  removal, a changed definition, --lock, --json) and 8 MCP calls give the F# output.
- Also done: the habit hints after a syntax error (Parser.habits, hand-written matchers for its
  regular expressions, in driver.rs), and z3 looked for only when the proofs start. A module
  imported from a folder is named `dir\m.quod` on Windows, as Path.GetDirectoryName gives it, and
  `rejected: the program does not load or type-check` (a line of selfquod.py) is no longer written.
- `quod build` of a program that uses a capability: done. The runtimes are texts of
  selfhost/runtimes.quod (taken from what the F# quod writes: Python, C# 7.3 made modern by
  csharp.modernize, Rust with marks for 64-bit or big integers); 36 builds (5 programs, 6 targets
  and options) give the same files and lines as the F# quod. `--runtime-checks` (and
  `runtime_checks` of quod_build) too, with the refusals of Pipeline.generate: 21 builds (refused,
  checked at run time, a local module not proved, --check-requires all) identical to the F# quod;
  before, the native build took an underspecified contract for a failed proof, and ignored
  --check-requires all in Python.
- The proof cache has the F# key now (the module's name, its file as the F# names it, its text as
  written, the keys of its imports): the native quod and the F# one read each other's entries.
- `quod mcp`: done (src/bin/quod/mcp.rs). On a session of 33 messages (the protocol, every tool,
  errors of the caller) the responses are those of the F# `quod`, byte for byte, but two: quod_build
  of a program that uses a capability is refused (the runtimes above), and quod_build to Rust gets
  a response (the F# one stops on an incomplete match and sends none). Progress is told before and
  after each function, as the F# does (not its tick for a solver call that lasts more than a
  second); a cancelled call kills its z3 and sends nothing. The end of a syntax or type error is
  the end of the token where it starts (the Quod parser and type checker give no end).
- `quod seal`, the lock read by check, build, run and mcp (proposals, refinement lemmas), and
  `quod parse`: they print the program as source (Printer.fs), which has no counterpart in Quod.

## Speed of the native quod (2026-12-12)

Measured with the profiler of Visual Studio (VSDiagnostics, then xperf on its trace; a build with
`CARGO_PROFILE_RELEASE_DEBUG=true CARGO_PROFILE_RELEASE_STRIP=false`). `quod run` on a loop of
3,000,000 turns took 11.3 s (F#: 1.5 s): 70% of it was allocation, copies and drops in the
generated Rust. What changed:

- mimalloc as the allocator of the native binary (not of the WebAssembly module): 11.3 -> 7.1 s.
- The Rust generator (CodegenRust.fs and rust.quod, identical on the 2,450 modules of the corpus)
  moves a local read for the last time instead of cloning it: a liveness pass over the statements
  (`liveIn`/`live_from`, a loop read once against the bound of what it reads), a name read once by
  the statement and not after it is moved; quantifier closures move nothing. A map, set or sequence
  that can be given up is changed in place (`put_in`, `concat_in`, `map_remove_in`, `set_add_in`,
  `set_remove_in`). rustc checks every move: a wrong one does not compile. 7.1 -> 6.5 s.
- The fields of a recursive type are `Rc`, not `Box`: the interpreter and the checker copy their
  trees at every step, and a copy of an Rc is a count. 6.5 -> 5.3 s.
- A function without parameters is computed once and shared (`thread_local!` and `OnceCell`): the
  lexer built its lists of keywords and symbols at each comparison. `quod parse` of eval.quod:
  0.49 -> 0.06 s (F#: 0.14 s).
- typecheck.reach_all computed each round of its fixpoint twice. The build of the compiler (to
  Python, --skip-proofs): 14.8 -> 6.8 s (F#: 1.2 s).

Left: the build of a very large program is about 6 times slower than the F# one (the reach sets of
the type checker, unions of sets of names), and `quod run` of a long loop about 3.4 times (the
evaluator builds its state again at each step). For a program of ordinary size the native quod is
faster, since it starts at once. With these changes, three proofs of rust.quod (sub, block, value)
and one of codegen.gen_items need `--timeout 60`.

## Built by itself (2026-12-12, after 1.2.0)

The release workflow no longer needs the F# compiler to build the native one. Stage 0 is the native
quod of the latest release (found from the redirect of releases/latest, for the runner's system):
it writes selfhost/quod.quod as Rust (--int big --skip-proofs), cargo builds it (stage 1), and
stage 1 writes its own Rust. The same Rust: stage 1 is shipped. Another Rust (the Rust generator
changed since the latest release): stage 2 is built from it and must write the same Rust again, or
the workflow fails. When stage 0 cannot read the sources (a construction newer than the latest
release), the F# compiler writes the first Rust, with a warning. The F# compiler is still tested,
and the workflow says whether it writes the same Rust as the compiler in Quod. First run on the three
systems, with quod 1.2.0 as stage 0: no warning (stage 0 read the sources, and the F# compiler
writes the same Rust); on Windows, run by hand: fixpoint at stage 1, the same 19 files as the F#.

## The C# host removed (12 December 2026)

`selfhost/host/cs` (`Host.cs`, `selfquod.csproj`) is gone. It showed that the compiler written in
Quod, generated to C#, runs on .NET: a full-size test of the C# generator, done. It was a third
copy of the driver (with `selfquod.py` and the native shell), untested in CI, and it had not been
built since the Rust generator (11 December): `rust.quod` holds a `map<string, seq<typed.Ty>>`,
which neither C# generator writes yet (map values that are sequences of structured types). The
driver written in Quod (docs/design/process.fr.md, step 4) replaces the hosts; the compiler built
to C# whole, without a host, takes back that test then, and that limit of the C# generator is to
lift on the way.
