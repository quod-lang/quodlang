# A compiler of Quod in Quod: notes

Each part is checked with `quod check`; the parser needs `--budget 1800`.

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

### Next

- An agent trial on the same problem: can an agent write the lexer, or a part of the parser, from
  the reference alone?
- The type checker. It walks the tree, so it needs the trees in this file, and maps from names to
  types.
