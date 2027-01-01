# Looking for false proofs

`quod check` says `verified`: is it true? This fuzzer makes small programs at random, most of them false on purpose, and looks for
one that Quod still verifies.

```
python tests/fuzz/fuzz.py --seed 1 --minutes 10                     # with $QUOD, or the quod built in selfhost/rust
python tests/fuzz/fuzz.py --seed 1 --count 500 --kinds knot,host    # a number of programs, some kinds only
python tests/fuzz/fuzz.py --seed 1 --only 1234                      # one program again
python tests/fuzz/fuzz.py --judge file.quod                         # a file: what the interpreter and quod say of it
```

Python's standard library is enough (and `dotnet` and `cargo` for `--languages all`). A check is a `quod` and its `z3`:
`--workers 2`, the default, leaves most of the computer free, and they run at a low priority. Nothing is sealed.
The same seed gives the same programs, for the same `--kinds` and `--plain`; the mutants also depend on the programs of the
repository and on those that this quod verifies. `quod` 1.12.0, which accepted the programs of `tests/attacks/unsound`, is a
good control: the fuzzer must find false proofs in it within minutes.

## How

1. `gen.py` makes program number N from the seed and N alone:
   - **knot**: functions, lemmas, laws and methods whose bodies and contracts call each other at random;
   - **ring**: functions in a circle that all say the same false thing, each proved from the next one;
   - **host**: claims about readings of the clock, draws, writes that may fail;
   - **context**: a body full of calls that are valid only where they are made, then a false claim;
   - **theory**: a law of sequences, maps, sets, numbers or types, changed a little;
   - **mutant**: a program of `examples/` or `tests/` with one to three changes.
2. `interp.py` runs it. This interpreter was written apart from Quod and shares no code with it: it looks at every `requires`,
   `ensures`, `property`, invariant, `assert`, measure, index, division and bound, on inputs that the `requires` accept. What
   the host gives is drawn at random, not taken from the model of the standard library.
3. A program that it breaks is given to `quod check`: **`verified` is then a false proof.** What small inputs already break is
   mostly left out, since `quod check` runs the functions too and would not ask the solver. So the errors are hidden under
   conditions such as `7 * a == 259`, whose solution is not written in the program.
4. A part of the programs where nothing false was seen is checked too (`--plain`). When verified, they are run on more inputs,
   a second result is looked for that the contract accepts (it must determine its result), and the generated Python, the
   evaluator of `quod run`, and with `--languages all` the generated C# and Rust, must give the results of the interpreter.
5. What is found goes to `out/` (not in git), with a smaller program that shows the same (`reduce.py`).

A false proof that is fixed belongs in `tests/attacks/unsound`.

## What it does not cover

- It shows false proofs; finding none is not a proof that there is none.
- The opposite error, a true program that is refused, is not looked at.
- `net` and `process`, `run_by`, several modules, the cache of proofs, seals and `quod diff` are not generated.
- Loops and quantifiers are simple, except in the mutants. `i32` and `i64` appear little.
- A contract that leaves the result open, and that Quod accepts with the warning `completeness not decided`, is not counted as
  a false proof: it is written in `out/warned-*.quod`.
- The interpreter can be wrong, or stop on a run that is too long: read a finding before believing it.
