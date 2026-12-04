# A compiler of Quod in Quod: notes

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

### Next

- The parser. It builds a tree (recursive types since 0.14), and walks it with `match`.
- After that, an agent trial on the same problem: can an agent write the lexer from the
  reference alone?
