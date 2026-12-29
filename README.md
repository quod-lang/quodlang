# Quodlang, a verified language for AI agents

*English · [Français](README.fr.md)*

Quodlang is its full name, **Quod** for short; the command is `quod`. Site: [quod-lang.github.io/quodlang](https://quod-lang.github.io/quodlang/).

*Quod erat demonstrandum*: a programming language designed to be **written by AI agents** and
**checked by machines**. The program comes with its proof.

[![Quod in a real Claude Code session: the agent writes the proof, you approve the promise (video, 2 min 18)](site/video.png)](https://www.youtube.com/watch?v=spH4C0h6qOw)

*A real session, 2 min 18: the agent writes the code and its proof, a person seals the contract, and a later request that
contradicts it stops there.*

> **Status: Quod 1.12.0, a young language that is moving.**
> `pip install quodlang`, or [download it](https://github.com/quod-lang/quodlang/releases/latest) (Windows, Linux, macOS; z3 is included), or
> [try it in the browser](https://quod-lang.github.io/quodlang/playground/): write a rule, or
> [change one and see who pays more](https://quod-lang.github.io/quodlang/diff/).
> The [VS Code extension](https://marketplace.visualstudio.com/items?itemName=quod-lang.quodlang) has Quod and z3 inside, and an example in one click: nothing else to install.
> New here? [Your first rule](docs/first-rule.md) takes ten minutes, and starts in the browser.
> **Feedback and bug reports are what helps it most.**

## What works today

- **Proofs.** The compiler checks types, proves contracts with Z3, and checks that every contract determines its result.
- **Three targets.** Proved code compiles to Python, C# and Rust.
- **The language.** Maps and sets, recursive types, `match`, modules, interfaces that carry contracts and laws. Functions are pure, except those that receive a
  capability: the console, files, the clock, random numbers, the network or other programs.
- **Its own compiler.** It is written in Quod and verified ([selfhost/](selfhost/)): the `quod` you download is that
  compiler, compiled to native code.
- **Agents.** From the reference alone, they wrote programs of up to 300 lines in it. What was measured is
  [below](#what-we-learned-so-far). Quod works with any agent that can start a local MCP server: Claude Code has a
  [plugin](plugins/quod/README.md), and the MCP guide has the [configuration for Codex CLI, Cursor, VS Code and
  Gemini CLI](docs/mcp.md#other-agents).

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
  [style of every contract](spec/quodlang.md#contract-style) and warns when one only restates the body.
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
([reference](spec/quodlang.md#interfaces)).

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
clamp_weak.quod(4,1): error: in clamp: the contract accepts two different results for the same input: add ensures clauses until only the intended result is allowed, or declare the freedom with 'loose'
    witness: x = 0, lo = -1, hi = 0, result_a = 0, result_b = -1
rejected: 1 proof obligation(s) proved; 0 of 1 contract(s) determine their result, 1 underspecified; how the contracts are stated: 1 by properties
```

For `x = 0` in `[-1, 0]`, both `0` (the right answer) and `-1` satisfy the contract: it lacks
"`result == x` when `x` is already in range".

`quod build file.quod --target python` then generates a Python module: proved contracts become
documentation, not run-time checks. `--target csharp` generates C# in the version you ask for with `--csharp-version` (the newest by default; `7.3` for .NET Framework 4.7.2); to build it with a .NET project, see [Quod.Build](packaging/Quod.Build/README.md) (so .NET Framework 4.7.2 as well
as .NET): Quod's `int` is a `long` computed in `checked`, and an overflow throws instead of returning a wrong
result (`i32` and `i64` have their bounds proved); `--int big` makes it a `BigInteger`, exact at any size.

`--target rust` generates Rust: one file per module (`app.rs`, with `option.rs`, `strings.rs`... for what it
imports), to declare side by side in a crate (`mod app; mod option;` in `main.rs` or `lib.rs`); the small runtime
is in the file of the root module. Quod's `int` is an `i64` computed with checked operations (an overflow
panics), or with `--int big` an exact `Int` of the runtime; a string is a sequence of `char`; a parameter is
borrowed. Only Rust's standard library is needed, except for the network: a program that imports `net`
needs `ureq = "2"` (HTTPS through rustls) in its `Cargo.toml`, and `quod build` says so.

## Capabilities

A Quod function is pure unless it receives a capability. Since 0.6 the console is one: `console.say` writes a line and `console.read_line` reads one, and the contract says what is written and what is left to read. Since 0.7 so are files: `files.read_file`, `files.write_file` and `files.delete_file`, in a directory chosen by whoever runs the program, with a contract that says what becomes of the files (`quod run` runs a program on the standard input and on a directory; the generated Python and C# take streams and a root). Since 0.8 so are the clock and random numbers: `clock.ticks` reads a monotonic clock (a contract can rely on it never going back, so a duration is never negative), `clock.unix` the date, and `rand.below` draws a number in a range, with nothing else known of it: a function that returns a draw declares its freedom with `loose`. Since 0.10 so is the network: `net.get` and `net.post` send an HTTP request through a `Net` that whoever runs the program made with the hosts it may contact (`quod run --allow-host api.example.com`; none by default; `--header api.example.com "Authorization: Bearer ${TOKEN}"` adds a secret that the program never sees, read from the environment), and a contract says exactly which requests a function sends (`net.sent(result) == net.sent(n) + [("GET", url, "")]`). Since 1.3, other programs too: `process.run` and sessions (`start`, `write`, `read_line`, `stop`) run only the programs whoever runs it allowed (`--allow-program NAME=PATH`). See the [roadmap](#roadmap) and the [design note](docs/design/capacites.fr.md) (in French).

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

## What is here

| Folder of this repository | Content |
|---|---|
| [selfhost/](selfhost/) | The compiler **written in Quod** and verified, which is the `quod` you download: from the lexer to the verifier, and the Python, C# and Rust generators; compiled to native code through its own Rust generator ([notes](selfhost/NOTES.md)) |
| [src/Quod/](src/Quod/) | The first compiler, in **F#**, kept as it was at 1.3 and still tested: parser, type checker, verifier (Z3 through SMT-LIB), completeness check, Python, C# and Rust backends, MCP server |
| [tests/](tests/) | The compiler's tests (xUnit), among them differential tests of the generated Python and Rust against the evaluator |
| [spec/](spec/) | The language: [reference](spec/quodlang.md) (what exists, kept up to date), [kernel draft](spec/kernel.md) (where it is going) |
| [examples/](examples/) | Programs that verify, [programs that must be rejected](examples/bugs/), [a Tetris with its rules proved](examples/tetris/) and [a business quote](examples/quote/), in Python, C# and Rust, and [a gift card on a database](examples/giftcard/) that two tills use at once, and [the gate in front of an agent](examples/refund/) that asks for refunds |
| [bench/](bench/) | **VerifBench**: Phase 0 (Python vs Dafny, written by agents), and [the six tasks in Quod](bench/quod/), by hand and by an agent |

## Install and try

With Python on your machine:

```bash
pip install quodlang
```

You get the `quod` command (z3 is inside, and what Quod generates does not need the package), for Windows x64, macOS on Apple silicon and
Linux x64 (glibc 2.35 or later: Ubuntu 22.04, Debian 12). Start with [your first rule](docs/first-rule.md).

Without Python: [download the package for your system](https://github.com/quod-lang/quodlang/releases/latest) (Windows x64, Linux x64,
macOS on Apple silicon), unpack it, and run `quod` from that folder: z3 is next to it, nothing else
to install. `quod` is not on your `PATH`: from the unpacked folder, run `./quod` (`.\quod` in PowerShell), or add the folder to your `PATH`. The `examples/` below are in the package. On macOS the binaries are not signed: run `xattr -d com.apple.quarantine quod z3` in
the folder first.

```bash
./quod check examples/binary_search.quod
./quod build examples/prefix_sums.quod --target python
```

Then write one of your own: [Your first rule](docs/first-rule.md).

From an AI agent, without a shell: `quod mcp` is an MCP server. The [guide](docs/mcp.md) has the configuration for
each agent, and a [section to copy into AGENTS.md](docs/mcp.md#for-the-agent-a-section-for-agentsmd-or-claudemd). We use
Quod with Claude Code and Claude Desktop; if you try it with another agent, [tell us how it went](https://github.com/quod-lang/quodlang/issues).

The `quod` of the releases is the compiler in [selfhost/](selfhost/), built by the release workflow. What follows
builds the first compiler, in F#, which gives the same results. To build it from source, you need the [.NET 10 SDK](https://dotnet.microsoft.com/download) and the
native toolchain that Native AOT uses (on Windows, the C++ tools of Visual Studio), and
[Z3](https://github.com/Z3Prover/z3/releases) to verify (on the `PATH`, next to `quod`, or in
`QUOD_Z3`; the releases use 4.12.1, also on PyPI as `z3-solver`).

```bash
dotnet publish src/Quod -c Release -r win-x64 -o artifacts/aot
```

Use `linux-x64` or `osx-arm64` for another system. Then:

```bash
artifacts/aot/quod check examples/binary_search.quod
```

Without access to NuGet (offline, or a restricted network), Native AOT is out of reach: it needs
the ILCompiler package. Build a plain .NET program instead, which needs no package to download
(FSharp.Core comes with the SDK, in `sdk/<version>/FSharp/library-packs`), and run it with the
.NET 10 runtime:

```bash
dotnet build src/Quod -c Release -p:PublishAot=false
dotnet src/Quod/bin/Release/net10.0/quod.dll check examples/binary_search.quod
```

## What we learned so far

*The idea, the measurements and what is missing: [A compiler that refuses a contract that says too little](https://dev.to/malek_aitouaret_f026758c/a-compiler-that-refuses-a-contract-that-says-too-little-5521) (dev.to). Phase 0 in full: [Green proofs, empty promises: when AI agents write their own specifications](https://dev.to/malek_aitouaret_f026758c/green-proofs-empty-promises-when-ai-agents-write-their-own-specifications-59lf) (dev.to).*

- **Phase 0, Dafny.** Asked to write *verified* Dafny, a smaller model produced contracts that
  verify but barely say anything: 5 of 8 only constrained a length, a format or a shape. One of
  those methods was wrong, and the proof did not notice. Hence Quod's
  [pillar 5](spec/kernel.md#5-complete-specifications): every contract must determine its result.
- **Quod 0.1, by an agent.** Given only the [language reference](spec/quodlang.md#the-language),
  an agent wrote the six VerifBench tasks without strings; all six verify and pass the hidden
  tests ([run quod1](bench/quod/README.md#an-agent-writes-them)). No weak contract got through.
- **A complete contract can still say how rather than what.** In that run, four of the six
  defined the result by a second implementation, or restated the body. `quod check` now reports
  the [style of every contract](spec/quodlang.md#contract-style) (properties, model, restated,
  missing), with a warning for the last two.
- **A smaller agent finds the holes.** A Haiku run found three ways around the completeness
  check (a contract no solver model could refute, a `loose` that accepts everything, no ensures
  at all), each now caught.
- **Larger programs.** Two models wrote billing engines of about 300 lines over three modules:
  24 of 24 verified and pass an oracle ([report](bench/runs/t9-billing/report.md)). Rules and
  oracle have the same author as the compiler, so a test written by someone else is the next step.
- **Held-out tasks: asked for, or enforced.** In 72 runs on six new tasks
  ([report](bench/runs/t7-heldout/report.md)), every prompt, in Dafny as in Quod, told the agent to
  write contracts that fully capture the result, and on those tasks it did: no accepted contract
  was unsound, in any arm. What separated the arms is what could be checked: all 33 accepted Quod
  contracts could be tested against wrong results, against 25 of 36 in Dafny, and the tool
  itself established that 26 of 33 determine their result (or declare their freedom), against 12
  of 36 for Dafny's. Dafny has no such check: those 12 were found by applying Quod's own to the Dafny
  contracts ([instrument](bench/dafny-complete/)), which one of the two Dafny arms had to use while writing
  (4 of 18 without it, 8 of 18 with it). Phase 0 shows what happens when the prompt does not ask: 5 of 8 contracts
  said almost nothing, and they verified. Quod does not depend on the prompt: a contract that says
  too little does not compile. Whether the contract says what was wanted is the person's part,
  and that is what the seal is for: a person checks the intent
  once, the prover holds the code to it.
- **The verifier is reviewed in the open.** Four adversarial reviews (by a language model, with
  replayable programs) looked for false proofs. They found some, among them a length axiom that
  was too strong and a z3 that answered `unsat` after an interrupted check; each was fixed. The
  fourth, of 0.4.0, found none in the default build. As for any verifier, more reviews are welcome.

## Roadmap

0. **Measure** (done): does verification reduce escaped bugs, and at what cost?
1. **Quod 0.1** ([released](https://github.com/quod-lang/quodlang/releases/tag/v0.1.0)): pure functions on integers, booleans,
   sequences and tuples, with contracts, lemmas (proofs erased from the generated code), the
   completeness check and a Python backend; since 0.1.1, an MCP server, so that agents write and
   check Quod as a tool ([docs/mcp.md](docs/mcp.md)).
2. **Quod 0.2** ([released](https://github.com/quod-lang/quodlang/releases/tag/v0.2.0)): a C# backend and an MSBuild package, to deliver proved functions into existing .NET code bases, and a more reliable dialogue with the solver.
3. **Quod 0.3** ([released](https://github.com/quod-lang/quodlang/releases/tag/v0.3.0)): modules, characters and strings with a standard library in Quod, `i32` and `i64`, structs, enums, `match` and generics.
4. **Quod 0.4** ([released](https://github.com/quod-lang/quodlang/releases/tag/v0.4.0)): C# integers as a checked `long`, limits counted in solver operations instead of time. What this line announced before (capabilities, sealed contracts, maps and sets, general refinement types) moves to 0.5 and 0.6.
5. **Quod 0.5** ([released](https://github.com/quod-lang/quodlang/releases/tag/v0.5.0)): `map<K, V>` and `set<T>`, with `sorted` as the one way to walk them, and a `maps` library in Quod.
6. **Quod 0.6** ([released](https://github.com/quod-lang/quodlang/releases/tag/v0.6.0)): capabilities, first the console (no ambient authority: a function writes and reads only through a `Console` it receives, used once), `quod run`, and proofs about long strings that no longer time out.
7. **Quod 0.7** ([released](https://github.com/quod-lang/quodlang/releases/tag/v0.7.0)): files as a capability, and strings or lists of numbers as the values of a map in C#.
8. **Quod 0.8 to 0.13** ([released](https://github.com/quod-lang/quodlang/releases)): the clock and random numbers (0.8), the C# version (0.9), the network (0.10, with secrets kept by the host in 0.11), sealed contracts (0.12: `quod seal` records a contract, and a program whose contract differs is refused before anything is proved), proposals (0.13: an agent writes a stronger contract in place of a sealed one, `quod check` proves that it refines it, a person accepts it with `quod seal --accept`).
9. **Quod 0.14** ([released](https://github.com/quod-lang/quodlang/releases/tag/v0.14.0)): recursive types (trees, lists, an expression and a statement that hold each other), with `decreases t` on a tree and measures in parts, `decreases a, b`: what a compiler written in Quod needs first.
   **Quod 0.15** ([released](https://github.com/quod-lang/quodlang/releases/tag/v0.15.0)): `match` as a statement, whose cases are blocks: a proof by induction on a tree calls itself on the parts each case names.
   **Quod 0.15.1**: the lexer of Quod, written in Quod and verified ([selfhost/lexer.quod](selfhost/lexer.quod)), gives the same tokens as the compiler's on every `.quod` file of the repository; `property` states a fact about the definition of an expression function.
   **Quod 0.15.3**: an imported module that has not changed is not proved again, and `quod check --function NAME` proves one function. **Quod 0.15.2**: the parser and the type checker of Quod, written in Quod and verified ([selfhost/](selfhost/)), give the same trees, errors and typed trees as the compiler's; writing them found four defects of the compiler, fixed. Since then, the generator of Python in Quod ([selfhost/codegen.quod](selfhost/codegen.quod), verified) gives the same Python as the compiler, and the compiler of Quod in Quod compiles itself: the Python it writes for itself writes the same Python again.
10. **Quod 1.0** ([released](https://github.com/quod-lang/quodlang/releases/tag/v1.0.0)): the compiler of Quod is written in Quod and verified, from the text of a program to its verdict: lexer, parser, modules, type checker, verifier and Python generator ([selfhost/](selfhost/), [notes](selfhost/NOTES.md)). The verifier in Quod writes what z3 reads and turns z3's answers into the reports; a small Python host runs z3 and prints. On 41 programs it gives the same reports as `quod check`.
   **Quod 1.0.1** ([released](https://github.com/quod-lang/quodlang/releases/tag/v1.0.1)): the C# generator in Quod, the same C# as the compiler's, byte for byte; a crash of the verifier fixed.
   **Quod 1.1** ([released](https://github.com/quod-lang/quodlang/releases/tag/v1.1.0)): a Rust backend, towards native code and WASM: modules, the capabilities (the network through rustls), `--int big` and `--runtime-checks`.
   **Quod 1.2** ([released](https://github.com/quod-lang/quodlang/releases/tag/v1.2.0)): the `quod` you download is the compiler written in Quod, compiled to native code through its own Rust generator (written in Quod too); the [playground](https://quod-lang.github.io/quodlang/playground/) runs the same compiler and Z3 in the browser, as WebAssembly.
   **Quod 1.3** ([released](https://github.com/quod-lang/quodlang/releases/tag/v1.3.0)): the whole `quod` is written in Quod, from the command line to the exit code; about 200 lines of Rust give it its capabilities. The compiler is built by itself: the `quod` of the latest release writes it as Rust, the result writes it again, and the Rust must not change. The capability `process` (run a program allowed by whoever runs yours, or hold a dialogue with it), the arguments of the command line and the exit code; a time budget that z3 cannot exceed.
   **Quod 1.4** ([released](https://github.com/quod-lang/quodlang/releases/tag/v1.4.0)): interfaces that carry contracts: each implementation is proved to keep them, a caller is proved once, and a person can seal them. In C#, Python and Rust.
   **Quod 1.5** ([released](https://github.com/quod-lang/quodlang/releases/tag/v1.5.0)): laws, a promise of an interface that links several calls (a discount keeps the order of prices): each implementation proves it, a caller uses it as a proof step, and a person can seal it. Since 1.5.1, `quod run` proves again all that it runs, as `quod build` does.
   **Quod 1.6** ([released](https://github.com/quod-lang/quodlang/releases/tag/v1.6.0)): a contract that contradicts itself is said to, with the clauses that conflict, instead of a proof that fails; `quod run FILE --function NAME -- VALUES` calls one function with values typed on the command line.
   **Quod 1.7** ([released](https://github.com/quod-lang/quodlang/releases/tag/v1.7.0)): the results that a person expects are sealed with the contracts; `quod examples` names the fields of structs and looks inside what a quantifier compares; [a Tetris with its rules proved](examples/tetris/).
   **Quod 1.8** ([released](https://github.com/quod-lang/quodlang/releases/tag/v1.8.0)): a `spec fn` names a rule that says "for all", for the contracts only; a function that only lemmas describe is run to find a wrong result that they accept; [a business quote with its price proved](examples/quote/).
   **Quod 1.9** ([released](https://github.com/quod-lang/quodlang/releases/tag/v1.9.0)): `quod examples` says where each result comes from (the clause that decides, the calculation, the nearest input that changes it); a contract whose result holds several lists is decided field by field; an error of syntax or type shows its line.
   **Quod 1.10** ([released](https://github.com/quod-lang/quodlang/releases/tag/v1.10.0)): `quod examples` shows a choice that changes nothing in the end, such as a discount lost under a cap; a check whose runs loop a lot takes about a third of the time.
   **Quod 1.11** ([released](https://github.com/quod-lang/quodlang/releases/tag/v1.11.0)): `quod diff` says which results change between two versions of a rule, for which inputs, and proves it: between two files, against the sealed rule, or since a version in Git; `quod seal` shows it before it replaces a rule.
   **Quod 1.12** ([released](https://github.com/quod-lang/quodlang/releases/tag/v1.12.0)): `quod check` tells how a program can reach a counterexample, step by step; `quod diff` says where a change comes from; `pip install quodlang`; [a gift card on a database](examples/giftcard/), two tills at once.
11. **Next**: interfaces that contain others.

Development happens in the open. If you write Dafny, or let agents write code you need to trust,
issues and discussions are very welcome.

## License

Quod is and will stay **free**.

- Compiler, tools and benchmark: **[Apache 2.0](LICENSE)**, permissive, with a patent clause
  that protects users.
- Language specification ([spec/](spec/)): **[CC BY 4.0](spec/LICENSE)**, so anyone can write
  their own implementation, with attribution.

## Related work

- **Dafny, F\*, Lean, Verus**: languages with built-in verification; Dafny is the reference
  point of Phase 0, and Quod's encoding of sequences follows its axioms.
- **Specification quality for LLM-written code**: Lahiri's symbolic testing of Dafny
  specifications ([FMCAD 2024](https://arxiv.org/abs/2406.09757)) is the direct ancestor of the
  witness search; see also MutDafny, nl2postcond, Clover and the intent-formalization agenda,
  summarized in [docs/related-work.md](docs/related-work.md).
- **Unison**: content-addressed code.
- **[Warrant](https://github.com/mv2a/warrant)**: a language-agnostic evidence protocol for
  agent-written code. Very close in intent; Quod sits one layer below (the language itself) and
  could be a producer of proofs for it.
