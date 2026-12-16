# Quod for Claude Code

Ask for a function, get one that is proved. Claude writes it in [Quod](https://github.com/quod-lang/quodlang) with a
contract that says what it promises, the compiler proves that the code keeps it, and the result is built to Python, C#
or Rust beside your code.

## Install

1. Download [quod](https://github.com/quod-lang/quodlang/releases/latest) (Windows, Linux, macOS; z3 is included) and
   unpack it.
2. In Claude Code:

   ```
   /plugin marketplace add quod-lang/quodlang
   /plugin install quod@quodlang
   ```

   Give the path of `quod` when it is asked for, or leave `quod` if it is on your PATH.

## Examples

- "Write a proved function that splits an amount in cents between n people: the parts add up to the amount and differ by
  at most one cent. I need it in Python."
- `/quod:prove apply_discount`: a proved version of a function of your project, compared with the original on its tests.
- "Here is a discount rule: 10% from 100 euros, never below the cost price. Is there an order for which it is ambiguous?
  Write it in Quod and show me what it promises."

## What it adds

- **The tools of `quod mcp`**: `quod_check` proves a program, `quod_build` writes it in Python, C# or Rust, `quod_run`
  runs a function on given values, `quod_reference` gives the reference of the language.
- **A skill**, which Claude loads when a function has to be right in every case.
- **`/quod:prove`**, above.
- **Claude writes, you seal.** `quod seal FILE` records the contracts you approve in `contracts.lock`. The compiler then
  refuses a program that weakens one of them, and the plugin stops Claude from editing that file or running `quod seal`
  itself. To protect the file in the repository too, give it an owner in `CODEOWNERS`.

## What it runs, and your data

- It starts one program on your machine, the `quod` you installed, with the argument `mcp`; `quod` starts the z3 that comes
  with it. The plugin downloads nothing.
- Nothing is sent anywhere by the plugin or by `quod mcp`: there is no account, no telemetry and no network access.
- `quod` reads the programs that Claude gives it, with the modules they import. It writes the generated code in the folder that Claude names, and `.quod-cache` beside
  a program checked by its path, to remember the proofs of its modules; you can delete it at any time.
- The hooks look at the edits and commands that Claude is about to make. They answer only for `contracts.lock` and
  `quod seal`, with a fixed text, and record nothing.

## If something goes wrong

- **The tools of quod are missing**: `/mcp` shows the state of the server. Most often the path is wrong: run
  `claude plugin configure quod`, then restart Claude Code. `quod --version` in a terminal says whether it runs.
- **macOS blocks the program**: `xattr -d com.apple.quarantine quod z3` in its folder.
- **A correct function is not proved**: the prover can need a hint, such as an invariant or a lemma; Claude knows where the
  reference explains them.

Questions and defects: [issues](https://github.com/quod-lang/quodlang/issues). Apache 2.0.
