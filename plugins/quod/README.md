# Quod for Claude Code

Ask for a function, get one that is proved. The agent writes it in [Quod](https://github.com/quod-lang/quodlang) with
a contract, the compiler proves it, and it is built to Python, C# or Rust beside your code.

## Install

1. Download [quod](https://github.com/quod-lang/quodlang/releases/latest) (Windows, Linux, macOS; z3 is included) and
   unpack it.
2. In Claude Code:

   ```
   /plugin marketplace add quod-lang/quodlang
   /plugin install quod@quodlang
   ```

   Give the path of `quod` when it is asked for, or leave `quod` if it is on your PATH.

## What it adds

- **The tools of `quod mcp`**: check, build and run Quod programs, and read the reference of the language.
- **A skill**, which the agent loads when a function has to be right in every case.
- **`/quod:prove my_function`**: a proved version of a function of your project, compared with the original.
- **The agent writes, you seal.** `quod seal FILE` records the contracts you approve in `contracts.lock`. The compiler
  then refuses a program that weakens one of them, and the plugin stops the agent from editing that file or running
  `quod seal` itself. To protect the file in the repository too, give it an owner in `CODEOWNERS`.
