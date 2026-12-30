# The language in more detail

The [README](../README.md) says what Quod is for; this page says how it is made. To write some, start with [your first rule](first-rule.md). The [reference](../spec/quodlang.md) has all of it.

## Thesis

The bottleneck is no longer writing code, it is **trusting** it. Everything that is expensive
for a human (exhaustive contracts, loop invariants, declared effects) is nearly free for an
agent. So Quod requires what humans refuse to write, and in exchange you get code that is
verified rather than merely plausible.

Quod is independent of any LLM: the judge is a solver (SMT), the compiler never calls a model,
and a human can write Quod too, just more tediously.

## What Quod adds

Verified languages such as Dafny, F\*, Lean or Verus prove that code keeps its contract. Quod
does that too (with Z3, as Dafny does), and adds what matters when an **agent writes both the code
and the contract**, and a person must be able to trust the result without reading every line:

- **A contract must say enough.** A contract that verifies but leaves the result open is refused,
  with a witness: an input and two different results that both satisfy it
  (`witness: s = [5, 5], x = 5, result_a = 1, result_b = 0`). Freedom is allowed only when it is
  declared (`loose`), and then reported. `quod check` also reports the
  [style of every contract](../spec/quodlang.md#contract-style) and warns when one only restates the body.
- **A person seals the promises.** `quod seal` writes `contracts.lock`, a text file next to the
  program, to commit with it. From then on `check`, `build`, `run` and the MCP server refuse a
  program that breaks a seal, before any proof. An agent may rewrite the bodies freely; a
  different contract is a **proposal**: `quod check` proves it refines the sealed one, and only a
  person accepts it (`quod seal --accept`). One CODEOWNERS line on `contracts.lock` (or your
  forge's equivalent) reserves it to the people who approve promises.
- **What the code may touch is in its signature.** A function reaches the console, files, the
  clock, random numbers, the network or other programs only through a
  capability it receives, and the hosts and programs are allowed on the command line by whoever
  runs it (`--allow-host`, `--allow-program`).
- **Built for agents.** `quod mcp` serves the compiler to agents (one line of configuration for
  Claude Code), diagnostics come as JSON, and the reference is written to be learned from: agents
  that had never seen Quod wrote verified programs of up to 300 lines from it alone.
- **One source, three targets.** The same proved functions compile to Python, C# (with an
  MSBuild package for .NET projects) and Rust.
- **The compiler is written in Quod, and verified by Quod.** About 46,000 lines in 47 modules,
  from the command line to the verifier and the three generators. In release 1.12.0, all of its
  4,489 functions are proved like any Quod program: every index is in bounds, no division is by zero,
  every call meets the preconditions of what it calls, and every loop and recursion ends. About 290 of them,
  most in the lexer and the parser, also state a fact about their result (`ensures` or `property`), proved too. The `quod` you download is that compiler, compiled to native code,
  and the playground runs it in the browser. It rebuilds itself to the same code; the translation to Python, C# and Rust is validated
  by tests.

**A core of proved rules in an ordinary application.** A desktop application, a site, a game or a
service keeps its usual technology. Quod holds the rules that must be right in every case (prices,
rights, quotas, dates), and the application calls the generated Python, C# or Rust like any other
code. A whole program can be written in Quod too, since its input and output go through
capabilities: the largest one is its own compiler.

**Who does what.** The person decides what is wanted; Quod makes sure that it is said without
ambiguity, then that it is kept. What is left to review is a contract, not the code.

**Composition, not inheritance.** With inheritance, the method a call runs depends on a class
that may be written later, and a proof about the caller has to hold for every override. Quod
builds with functions, structs, enums, generics and interfaces. An interface carries contracts, each
implementation is proved to keep them, and a caller is proved once, for all of them, those written
later included:

```rust
interface Rate {
  open fn price(self, base: nat) -> nat
    property result <= base                  // no discount raises a price
}

struct Reduced { percent: nat }

implement Rate for Reduced {                 // proved to keep it
  fn price(self, base: nat) -> nat {
    if self.percent >= 100 { 0 } else { base - base * self.percent / 100 }
  }
}

fn saved(rate: Rate, base: nat) -> nat       // proved once, for every discount
  ensures result + rate.price(base) == base
{
  base - rate.price(base)
}
```

It becomes an interface in C#, a class in Python and an enum with methods in Rust
([reference](../spec/quodlang.md#interfaces)).

## Quod in one program

```rust
fn binary_search(xs: seq<int>, target: int) -> int
  requires forall i in 0..len(xs): forall j in i..len(xs): xs[i] <= xs[j]   // sorted
  ensures -1 <= result < len(xs)
  ensures result >= 0 ==> xs[result] == target
  ensures result == -1 ==> forall i in 0..len(xs): xs[i] != target
  loose (r1, r2) => (r1 == -1) == (r2 == -1)   // any index of a duplicate will do
{
  let mut lo = 0;
  let mut hi = len(xs);
  while lo < hi
    invariant 0 <= lo <= hi <= len(xs)
    invariant forall i in 0..lo: xs[i] < target
    invariant forall i in hi..len(xs): xs[i] > target
    decreases hi - lo
  {
    let mid = lo + (hi - lo) / 2;
    if xs[mid] < target { lo = mid + 1; }
    else if xs[mid] > target { hi = mid; }
    else { return mid; }
  }
  return -1;
}
```

```
$ quod check binary_search.quod
verified: 34 proof obligation(s) proved; 2 of 2 contract(s) determine their result (1 of them up to a declared 'loose'); how the contracts are stated: 2 by properties; loose: binary_search (xs = [5, 5], target = 5: 0 or 1)
```

(The file also holds two small helpers, `sum` and `max_of`, hence "2 of 2". The witness after `loose` shows what the freedom is: two results the contract accepts, here 0 or 1.)

Every index, every invariant, termination and the postconditions are proved. And the contract
is **complete**: two different results cannot both satisfy it, except where `loose` declares the
freedom (duplicates). A contract that says too little does not compile, and the compiler shows why:

```rust
fn clamp(x: int, lo: int, hi: int) -> int
  requires lo <= hi
  ensures lo <= result <= hi
{
  if x < lo { lo } else if x > hi { hi } else { x }
}
```

```
$ quod check clamp_weak.quod
clamp_weak.quod(1,1): error: in clamp: the contract accepts two different results for the same input: add ensures clauses until only the intended result is allowed, or declare the freedom with 'loose'
    witness: x = 0, lo = 0, hi = 1, result_a = 1, result_b = 0
rejected: 1 proof obligation(s) proved; 0 of 1 contract(s) determine their result, 1 underspecified; how the contracts are stated: 1 by properties
```

For `x = 0` in `[0, 1]`, both `0` (the right answer) and `1` satisfy the contract: it lacks
"`result == x` when `x` is already in range".

`quod build file.quod --target python` then generates a Python module: proved contracts become
documentation, not run-time checks. `--target csharp` generates C# in the version you ask for with `--csharp-version` (the newest by default; `7.3` for .NET Framework 4.7.2); to build it with a .NET project, see [Quod.Build](../packaging/Quod.Build/README.md) (so .NET Framework 4.7.2 as well
as .NET): Quod's `int` is a `long` computed in `checked`, and an overflow throws instead of returning a wrong
result (`i32` and `i64` have their bounds proved); `--int big` makes it a `BigInteger`, exact at any size.

`--target rust` generates Rust: one file per module (`app.rs`, with `option.rs`, `strings.rs`... for what it
imports), to declare side by side in a crate (`mod app; mod option;` in `main.rs` or `lib.rs`); the small runtime
is in the file of the root module. Quod's `int` is an `i64` computed with checked operations (an overflow
panics), or with `--int big` an exact `Int` of the runtime; a string is a sequence of `char`; a parameter is
borrowed. Only Rust's standard library is needed, except for the network: a program that imports `net`
needs `ureq = "2"` (HTTPS through rustls) in its `Cargo.toml`, and `quod build` says so.

## Capabilities

A Quod function is pure unless it receives a capability. Since 0.6 the console is one: `console.say` writes a line and `console.read_line` reads one, and the contract says what is written and what is left to read. Since 0.7 so are files: `files.read_file`, `files.write_file` and `files.delete_file`, in a directory chosen by whoever runs the program, with a contract that says what becomes of the files (`quod run` runs a program on the standard input and on a directory; the generated Python and C# take streams and a root). Since 0.8 so are the clock and random numbers: `clock.ticks` reads a monotonic clock (a contract can rely on it never going back, so a duration is never negative), `clock.unix` the date, and `rand.below` draws a number in a range, with nothing else known of it: a function that returns a draw declares its freedom with `loose`. Since 0.10 so is the network: `net.get` and `net.post` send an HTTP request through a `Net` that whoever runs the program made with the hosts it may contact (`quod run --allow-host api.example.com`; none by default; `--header api.example.com "Authorization: Bearer ${TOKEN}"` adds a secret that the program never sees, read from the environment), and a contract says exactly which requests a function sends (`net.sent(result) == net.sent(n) + [("GET", url, "")]`). Since 1.3, other programs too: `process.run` and sessions (`start`, `write`, `read_line`, `stop`) run only the programs whoever runs it allowed (`--allow-program NAME=PATH`). See the [design note](design/capacites.fr.md) (in French).

## What is proved, what is tested

- **Proved, for every input the contract accepts:** the postconditions, the loop invariants, termination, every index and every division, and the bounds of `i32` and `i64`. The contract itself is checked too: it must determine the result, or declare its freedom. Z3 decides, on the rules the verifier gives it, and no answer from Z3 means not proved.
- **Tested: the translation to Python, C# and Rust.** The tests run on every release draw random inputs, run the generated code in the three languages and compare its results with Quod's evaluator. They exercise the generators of the first compiler; those written in Quod, which you download, were compared with them when they were written: the same output, file by file, on more than 2,400 files for each language. The generators are proved free of run-time errors, but their contracts do not state that the translation keeps the meaning of a program. The compiler itself is the largest test: translated to Rust, it rebuilds itself to the same code.
- **Decided by a person:** that the contract says what was wanted. That is what the seal is for.

`quod check` remembers the proofs of unchanged imported modules to save time while working; `quod build` and `quod run` prove the whole program again, so what is built or run always comes from a proof made now.

When a contract must also be watched where the code runs, `quod build --check-requires all` checks the preconditions on entry, and `--runtime-checks` covers the functions that are not proved.

## Good to know

- **Composition instead of class inheritance:** structs, enums, `match`, generics, and interfaces whose contracts every implementation is proved to keep ([why](#what-quod-adds)).
- **A proof that fails does not block a delivery.** Some correct programs (nonlinear arithmetic, deep quantifiers) need a lemma or an `assert` to be proved, which is the agent's work. Until then, `quod build --runtime-checks` still builds the program: it names the functions that are not proved, and their contracts are checked at run time, so a broken promise raises an error instead of returning a wrong result. Without that option, only a proved program is built. A contract that says too little is refused either way.
- **Time:** checking takes seconds to a minute on programs of a few hundred lines.
- **Platforms:** Windows x64, Linux x64 and macOS on Apple silicon. Every release is built and its tests run on all three by CI; most use by hand has been on Windows, so tell us if something does not work elsewhere.

## Related work

- **Dafny, F\*, Lean, Verus**: languages with built-in verification; Dafny is the reference
  point of Phase 0, and Quod's encoding of sequences follows its axioms.
- **Specification quality for LLM-written code**: Lahiri's symbolic testing of Dafny
  specifications ([FMCAD 2024](https://arxiv.org/abs/2406.09757)) is the direct ancestor of the
  witness search; see also MutDafny, nl2postcond, Clover and the intent-formalization agenda,
  summarized in [docs/related-work.md](related-work.md).
- **Unison**: content-addressed code.
- **[Warrant](https://github.com/mv2a/warrant)**: a language-agnostic evidence protocol for
  agent-written code. Very close in intent; Quod sits one layer below (the language itself) and
  could be a producer of proofs for it.
