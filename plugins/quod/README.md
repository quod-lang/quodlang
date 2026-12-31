# Quod for Claude Code

Ask for a function, get one that is proved. Claude writes it in [Quod](https://github.com/quod-lang/quodlang) with a
contract that says what it promises, the compiler proves that the code keeps it, and the result is built to Python, C#
or Rust beside your code.

## Install

1. Install quod: `pip install quodlang`, or [download it](https://github.com/quod-lang/quodlang/releases/latest)
   (Windows, Linux, macOS) and unpack it. z3 is included.
2. In Claude Code:

   ```
   /plugin marketplace add quod-lang/quodlang
   /plugin install quod@quodlang
   ```

3. When it asks where `quod` is, give the full path of the program, such as `C:\tools\quod\quod.exe` or
   `/opt/quod/quod`. After `pip install`, `where.exe quod` (Windows) or `which quod` tells it. Just `quod` works too when its folder is on the PATH of every program that starts Claude Code.
4. Start a new session, and look at `/mcp`: `quod` is connected.

## With Codex

The same folder is a plugin for OpenAI's Codex, tried with Codex 0.180 on Windows. `quod` must be on the PATH: Codex does
not ask for its path.

```
codex plugin marketplace add quod-lang/quodlang
codex plugin add quod@quodlang
```

Start a new session, then open `/hooks` to review and trust the two guards (`contracts.lock` and `quod seal`): until you do,
Codex does not run them. In place of `/quod:prove`, ask for the skill `quod:prove` and name the function.

## Examples

- "Write a proved function that splits an amount in cents between n people: the parts add up to the amount and differ by
  at most one cent. I need it in Python."
- `/quod:prove apply_discount`: a proved version of a function of your project, compared with the original on its tests.
- "Here is a discount rule: 10% from 100 euros, never below the cost price. Is there an order for which it is ambiguous?
  Write it in Quod and show me what it promises."

## What it adds

- **The tools of `quod mcp`**: `quod_check` proves a program, `quod_diff` says what a change to a sealed rule changes (quod 1.11 or later), `quod_build` writes it in Python, C# or Rust, `quod_run`
  runs a function on given values, `quod_reference` gives the reference of the language.
- **A skill**, which Claude loads when a function has to be right in every case.
- **Questions about what you meant.** A proof does not say whether the contract is the rule you had in mind. For a rule
  given in sentences, Claude asks for one result you expect, then shows cases where two readings of your words differ,
  and you choose. Your answers stay in the program, and each check proves them again.
- **What changed outside the task.** Before a review, Claude fetches the main branch, compares with the commit where the work
  left it, and starts its report with the rules that changed without being asked for. The idea comes from Adrian Pietrzak's article,
  [The agent's report was true. The merge undid three pull requests.](https://pietrzakadrian.com/en/blog/the-agents-report-was-correct-the-merge-undid-three-pull-requests)
  Claude does the sorting, so it also gives the whole comparison (quod 1.11 or later).
- **`/quod:prove`**, above.
- **Claude writes, you seal.** `quod seal FILE` records the contracts you approve in `contracts.lock`. The compiler then
  refuses a program that weakens one of them, and the plugin stops Claude from editing that file or running `quod seal`
  itself. A text that shows the command at the start of a line can be stopped too. The hooks read the text of an edit or
  a command: they keep Claude from sealing by habit or by mistake, not a program written to get around them (a copy of
  `quod` under another name, a script). What holds is a person's review: give `contracts.lock` an owner in `CODEOWNERS`,
  and require that owner's approval on the branch that matters.

## What it runs, and your data

- It starts one program on your machine, the `quod` you installed, with the argument `mcp`; `quod` starts the z3 that comes
  with it. The plugin downloads nothing.
- Nothing is sent anywhere by the plugin or by `quod mcp`: there is no account, no telemetry and no network access.
- `quod` reads the programs that Claude gives it, with the modules they import. It writes the generated code in
  the folder that Claude names, and `.quod-cache` beside a program checked by its path, to remember the proofs of its modules;
  you can delete it at any time.
- The hooks look at the edits and commands that Claude is about to make. They answer only for `contracts.lock` and
  `quod seal`, with a fixed text, and record nothing.

## If something goes wrong

- **The tools of quod are missing**: `/mcp` shows the state of the server. Most often the path is wrong: run
  `claude plugin configure quod` and give the full path. `quod --version` in a terminal says whether it runs.
- **The path is right and the tools are still missing**: after a failure, Claude Code waits up to 15 minutes before it tries
  again, in every session; changing the path makes it try at once. An application that was open before you changed the PATH
  does not see the change: restart it.
- **macOS blocks the program**: `xattr -d com.apple.quarantine quod z3` in its folder.
- **A correct function is not proved**: the prover can need a hint, such as an invariant or a lemma; Claude knows where the
  reference explains them.

Questions and defects: [issues](https://github.com/quod-lang/quodlang/issues). Apache 2.0.
