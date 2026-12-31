---
name: quod
description: Write a function proved correct in Quod and build it to Python, C# or Rust. Use when the user asks for Quod, for a proof, or for a function that must be right in every case (prices, rights, dates, quotas, allocation, parsing), and when a project has .quod files or a contracts.lock.
---

# Proved functions with Quod

In Quod each function carries a contract. The compiler proves that the code keeps it, and refuses a contract that
leaves the result open. You write the code and the proof; the user decides what is promised.

## When it fits

Logic with rules and no framework around it: calculations, decisions, transformations of sequences, strings and maps.
Keep the rest of the project in its language, and call the generated function from it. When nothing was asked about
Quod, propose it in one sentence and let the user choose.

## Steps

1. Read the language once with the tool `quod_reference`. Do not write Quod from memory.
2. Write the contract first. It says **what** the result is (bounds, order, membership, what is kept), not how to
   compute it. The user reads the contract, not the code: prefer clauses that a person can judge, such as
   `result == -1 <==> before(a, b)` with a short `before`, to `result == f(a, b)` where `f` is the algorithm.
   A freedom that is meant is declared with `loose`.
   When the user gives a business rule in sentences, read [intent.md](intent.md) before you write: it says how to
   find the choices you make for them, and how to ask. For other requests, show the contract in plain words when
   something was left open.
   A rule that says "for all" and serves more than once gets a name with `spec fn`, if the reference describes it.
   When several types must keep one rule, or a rule will gain new kinds, an `interface` holds the promise
   ("Interfaces" in the reference, if it has that section): show its promise to the user first. A rule
   between several calls (a discount keeps the order of prices) is a `law` of the interface, if the
   reference describes laws; a caller calls it as a proof step, `rate.ordered(a, b);`.
3. Write the body, then call `quod_check` until the summary starts with `verified`.
   - A counterexample gives inputs that break the code or the contract: correct the one that is wrong.
   - No counterexample and no proof: add an `assert`, a loop invariant or a `lemma` ("Hints and lemmas" in the
     reference). While you work on one function, give its name in `function`.
   - Never weaken a contract to make a check pass.
   - A summary that says `restating the body` is not the end: the contract repeats the code and the user learns nothing
     from it. Say what the result is, and prove that the code gives it.
4. Save the program as a `.quod` file in the project, and check that file by its `path`. Give the tools absolute paths:
   the server may have been started in another folder than the project.
5. Call `quod_build` with the `target` of the project (`python`, `csharp` or `rust`) and, as `output_dir`, the
   folder of the code that calls it: the tool writes the files. Never copy the generated code yourself, nor edit it:
   change the `.quod` file and build again.
6. Show the user the contract, as it is written, then in a few lines: what is promised, what the contracts rely on (the summary says "to review with the
   contracts"), each `loose`, and the choices you made that the user did not
   settle. A proof shows that the code agrees with its contract; whether the contract says what
   was wanted is for the user to judge.

## Sealed contracts

A `contracts.lock` next to the program holds the contracts that a person sealed. You do not write it, and you do not
run `quod seal`.

- Keep a sealed contract as it is, with the signature of its function, and make the code meet it. If that is not
  possible, say what is in the way.
- You may put a stronger contract in its place: `quod_check` proves that it refines the sealed one and says
  `proposal`. The user accepts it with `quod seal FILE --accept`.
- When a sealed rule has to change, call `quod_diff` on the program (quod 1.11 or later; without that tool, go on without
  it). Tell the user in their language whose result changes, in which cases, and what is proved, with one input and
  its two results. Say so too when it could not compare, or found inputs but no condition. Do not say more than the
  answer does. The user decides; the command shows them the same answer before it asks.
- Before you ask for a review of a branch that touches `.quod` files, run `git fetch`, then call `quod_diff` with
  `git: "origin/main"` (the branch it will be merged into: the comparison starts where the work left it) and the folder as `path`, when the tool has a
  `git` parameter. Start your report with the rules that change **outside the task**: those the user did not ask to change, each
  with the program, the function and what changes, or "none" when the answer shows none. Take them from the answer, never
  from memory: a rule that you did not mean to touch is the one to find. When you are not sure that a rule was asked
  for, put it outside. Then say what changes in the rules of the task, name the commit it was compared with, and give the
  whole answer. If the fetch failed or something could not be compared, say so: that is not "none".
- When new contracts are ready, say which of your choices the user has not settled, then give them the command:
  `quod seal FILE`.

## If the tools are missing

The tools come from the program `quod`. When they are not there, tell the user to download it from
https://github.com/quod-lang/quodlang/releases/latest (z3 is included) and to put its folder on the PATH, then to restart
the application. In Claude Code, `claude plugin configure quod` can give its path instead. Do not download it yourself.
