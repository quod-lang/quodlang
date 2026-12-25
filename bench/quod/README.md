# The VerifBench tasks in Quod

[Français](README.fr.md)

The six VerifBench tasks without strings, written in Quod 0.1 by hand (step 6 of
[the 0.1 scope](../../spec/quodlang.md)), before asking an agent to write them from the grammar
alone. Each one verifies, compiles to Python, and passes the VerifBench hidden tests (the same
tests as the Python and Dafny arms of Phase 0).

| Task | Lines | Obligations | Contract determined | Hints | Hidden tests |
|---|---|---|---|---|---|
| [binary_search](binary_search/solution.quod) | 22 | 29 | ✅ (with `loose`) | none | 510/510 |
| [merge_intervals](merge_intervals/solution.quod) | 87 | 168 | ⚠️ not decided | 6 asserts, 2 lemmas | 508/508 |
| [rle_encode](rle_encode/solution.quod) | 39 | 55 | ⚠️ not decided | none | 506/506 |
| [bounded_queue](bounded_queue/solution.quod) | 49 | 69 | ✅ | 3 asserts | 505/505 |
| [max_subarray](max_subarray/solution.quod) | 31 | 64 | ✅ | none | 506/506 |
| [rotate](rotate/solution.quod) | 6 | 10 | ✅ | none | 508/508 |

Lines exclude comments and blank lines. The two ⚠️ are canonical forms (a run-length encoding,
a list of disjoint sorted intervals): their uniqueness needs an induction, and the check says
"not decided" (a warning) rather than guessing. In Phase 0, our completeness check of the Dafny
solutions ([dafny-complete](../dafny-complete)) gave the same false alarm on these two tasks. For comparison, the Dafny solution Opus wrote for merge_intervals is 193
lines.

To run one:

```bash
quod build bench/quod/rotate/solution.quod -o out/rotate
cd bench
python -m verifbench.hidden --task rotate --arm python --dir ../out/rotate
```

## An agent writes them

Run [quod1](../runs/quod1): the default model of Claude Code, one trial per task, with only the
[language reference](../runs/quod1/work/rotate__quod__default__0/QUOD.md) (the language part of
the 0.1 scope, without its example) and the task's specification.

| Task | Time | Turns | Contract style | Hidden tests |
|---|---|---|---|---|
| binary_search | 26 s | 6 | properties, `loose` found by the agent | 510/510 |
| merge_intervals | 18 min | 26 | model (recursive insertion) | 508/508 |
| rle_encode | 25 s | 4 | model (recursive encoding) | 506/506 |
| bounded_queue | 23 s | 4 | model (the queue, step by step) | 505/505 |
| max_subarray | 48 s | 7 | properties | 506/506 |
| rotate | 17 s | 4 | restated (the ensures is the body) | 508/508 |

All six verify and pass the hidden tests (about 1.70 USD in all). No weak contract got through:
the completeness check rejects them. But the shortest determined contract is
`result == <the body>`, or `result == f(...)` for a recursive `f` that computes the same thing:
four of six contracts say how to compute the result, not what it is. Hence the
[contract style](../../spec/quodlang.md#contract-style) that `quod check` now reports, with a
warning for a restated body.

A smaller model, Haiku, one trial per task, twice: [quod2-haiku](../runs/quod2-haiku) with the
compiler of the time, then [quod3-haiku](../runs/quod3-haiku) after the external review (lemmas,
counterexamples by execution, contract notes) and a longer language reference.

| Task | quod2-haiku | quod3-haiku |
|---|---|---|
| binary_search | verified, completeness not decided | verified, determined, 71 s |
| merge_intervals | verified, not decided | verified, not decided, 28 min |
| rle_encode | verified **without any ensures** (time limit hit) | verified, not decided |
| bounded_queue | rejected | verified, determined, 84 s |
| max_subarray | rejected | verified, not decided, 46 s |
| rotate | verified, by a model | verified, determined, by properties |

quod2-haiku found the holes in the completeness check (a `loose` that accepts everything, no
ensures at all), now warnings. In quod3-haiku all six verify and pass the hidden tests, three with
a determined contract, for 0.59 USD instead of 2.83; the agent wrote `lemma` unprompted in four
tasks. One trial each, and two things changed at once (the compiler and the reference): a
direction, not a measure.

Then the same model through the MCP server: [quod4-haiku-mcp](../runs/quod4-haiku-mcp) (the
`quod-mcp` arm: no shell and no QUOD.md, only the files and the four tools of `quod mcp`), with the
same compiler as quod3-haiku.

| | quod3-haiku (shell) | quod4-haiku-mcp (MCP) |
|---|---|---|
| Verified and pass the hidden tests | 6/6 | 6/6 |
| Contract determined | 3/6 | 6/6 (merge_intervals and rle_encode by a model) |
| Turns per task | 7 to 42 | 4 to 16 |
| Time, cost | 47 min, 0.59 USD | 7 min, 0.08 USD |

The agent no longer gropes with a shell, paths and temporary files: it calls `quod_check` and
reads a structured answer. One trial per task again: a direction, not a measure. **This run is not comparable as
it stands:** the reference served through MCP then contained a whole binary_search, and the three trials below do
not confirm the gain. See the corrections at the end of the next section.

### Three trials, Dafny, and another vendor

[t6-haiku](../runs/t6-haiku): Haiku, three trials of the six tasks in each of three arms, with
the 0.1.3 compiler. The Dafny arm is the one of Phase 0 (shell, `dafny verify`); its contracts
were then given to [dafny-complete](../dafny-complete/)
([results](../runs/t6-haiku/dafny-complete.jsonl)).

The arms do not measure the same thing. In the two Quod arms the completeness check is part of
`quod check`: the agent reads its diagnostics while it writes, and a contract it refutes
(underspecified) is rejected; a completeness it cannot decide is only a warning. In the Dafny arm
the agent writes without that check, and completeness is measured afterwards. The gap between
the arms is the effect of checking completeness while writing, which is what Quod is about, not a
measure of what the two languages can express. A Dafny arm with dafny-complete in the loop would
be the comparison of the languages; it was not run.

| | quod (shell) | quod-mcp | dafny |
|---|---|---|---|
| Accepted by the verifier | 18/18 | 16/18 | 18/18 |
| Pass all the hidden tests | 18/18 | 17/18 | 18/18 |
| Contract determined | 17/18 | 12/18 | 9/18, or 12/18 with the freedom the task allows |
| Contract style | 10 properties, 8 model | 12 properties, 6 model | — |
| Time, cost (18 runs) | 54 min, 0.54 USD | 71 min, 1.15 USD | 17 min, 0.24 USD |
| Cost per solution accepted and determined | 0.03 USD | 0.10 USD | 0.02 USD (on 12) |

The second Dafny figure counts as determined the three binary_search contracts that
dafny-complete finds underspecified: they accept any index of a duplicate, which the task allows,
and Dafny has no `loose` to declare it. In Quod the same freedom, declared by `loose`, counts as
determined.

Contract determined, by task (three trials each):

| Task | quod (shell) | quod-mcp | dafny |
|---|---|---|---|
| binary_search | 3 | 3 | 0 (3 with the allowed freedom) |
| merge_intervals | 3 | 2 (1 rejected) | 0 (3 not decided) |
| rle_encode | 2 (1 not decided) | 1 (2 not decided) | 0 (3 not decided) |
| bounded_queue | 3 | 3 | 3 |
| max_subarray | 3 | 1 (2 not decided) | 3 |
| rotate | 3 | 2 (1 rejected) | 3 |

- **No escaped bug in any arm of this run**: every accepted solution passes the hidden tests. (A
  later run of another model has one, below.)
- **Through MCP the agent does worse than through the shell on every line**: accepted, determined,
  time and cost. The advantage seen in quod4-haiku-mcp, one trial per task, does not hold. Why is
  not measured. The MCP arm writes a few more contracts by properties (12 against 10), which are
  harder to determine; it also has no shell and no QUOD.md, and reads the reference through a
  tool. Each of these is a hypothesis.
- **Dafny is three times faster and half as expensive.** At equal criteria the gap in contracts
  (17 against 12) comes from two tasks, merge_intervals and rle_encode, whose Dafny contracts
  dafny-complete cannot decide; on the four others the arms are level. Quod's contracts are more
  often *decided*, which does not make them better: see below.
- Three trials of six tasks are 18 runs, but the trials of one task are not independent: these
  are directions on six tasks, not rates.

[t6-qwen14b](../runs/t6-qwen14b): another vendor, Qwen 2.5 Coder 14B run locally through Ollama,
in the `quod-mcp` arm (the agent is [ollama_agent.py](../verifbench/ollama_agent.py), an MCP
client with the same tools), three trials of the six tasks. **0/18**: every run stops at 40
turns, 13 of the 18 final files on a syntax error. Most of these are Dafny habits: contract
clauses in the body, `;` after a clause, `for`, `let result`, `return` in an ensures. The parser
now names each of them and says what to write instead.

[t6-qwen14b-hints](../runs/t6-qwen14b-hints), the same run with those messages: **0/18 again**.
The habits that the messages name almost vanish from the final files (5 clauses in the body
become 0, 3 `let result` become 0), but others take their place (an expression in the middle of a
block, `:` for `in`, `|s|` for `len(s)`), and 3 files still put `;` after a clause. The model fixes
the error it is shown and makes another; 15 of the 18 final files end on a syntax error. A
language that no model has seen needs, for now, a model that can follow a reference it reads for
the first time.

[t6-qwen14b-hints2](../runs/t6-qwen14b-hints2), with the 0.1.4 parser, which reports every habit
of a file at once: **1/18, and that one is wrong.** 13 final files still end on a syntax error, 2
on a type error. The accepted one is merge_intervals with `ensures len(result) == 0` and
`return [];`: the contract is proved and determines the result, and passes 51 of 508 hidden tests.
It is the first escaped bug of these runs, and it shows the limit of the completeness check: it
checks that a contract fixes the result, not that it says what the task asks. The journal of the
last 7 runs ([ollama_agent.py](../verifbench/ollama_agent.py) now keeps one) shows why the messages
do not help this model: it writes its tool calls as JSON in its text, reads the reference once, and
then rewrites the same file (2 distinct writes of 39 on max_subarray, 3 of 39 on binary_search).

[t6-qwen3-30b](../runs/t6-qwen3-30b): a larger model, Qwen3-Coder 30B, same protocol. It calls the
tools natively, rarely repeats a file, and only 2 final files end on a syntax error; 8 of the 10
rejected end on proofs or completeness, the actual work. 8 files verified and pass all the hidden
tests, but **6 of them have no `ensures` at all** (bounded_queue and max_subarray, every trial),
though the task asks for one: nothing was proved, and the code was simply right. Only rotate #1 and
binary_search #2 state a contract. Hence `--require-contracts`, which makes a missing contract an
error, and which the bench now turns on: a file without a contract no longer counts as accepted, so
this run counts **2/18** (rescored from its recorded evaluations; the agent never saw that error).
With the option, the 16 solutions Haiku had accepted through MCP still verify.

[t6-qwen3-30b-strict](../runs/t6-qwen3-30b-strict): the same model with `--require-contracts` in the
loop. **5/18, 4 passing all the hidden tests.** The error does not produce the contracts it asks for: of the 7
runs that received it, 4 still ended without a contract, 1 on a type error, 1 on a refuted proof, and 1 on
`ensures result == iv` over `return iv;` (125 of 508 hidden tests), with the model's own comment "this is
not correct". bounded_queue and max_subarray, right without a contract in the previous run, are no
longer accepted at all. A sixth, rle_encode, passed under `loose (r1, r2) => true`, then only a warning: the option now refuses it,
and it counts as rejected here. One run
ended on a generation that never stopped, for lack of a limit on the tokens of an answer.

**A correction to the figures above.** The reference that `quod_reference` serves ended with a complete
solution of binary_search, unlike the QUOD.md of the shell arm. All three Haiku solutions through MCP copy
its `loose` clause and its comment, and two of Qwen3's in the last run reuse the contract. Without that task,
contracts determined are 14 of 15 through the shell, 9 of 15 through MCP and 9 of 15 for Dafny: **through MCP
the agent is level with Dafny, not ahead of it**.

**A second correction: undecided is not undetermined.** The tables count a contract the tool cannot decide as not
determined, for Dafny as for Quod. [Reading each of them](../runs/t6-haiku/undecided-review.md) gives, without
binary_search, 15 of 15 through the shell, 13 of 15 through MCP and 14 of 15 for Dafny: **no gain measured in how
often a contract determines the result.** These tasks may leave little room, the model already writing such
contracts by itself. What the check changes is that the verdict is known, while the agent writes: 14 of 15 are decided
by `quod check` through the shell, 9 of 15 by dafny-complete afterwards. The one contract found wrong is a Dafny one that
no tool flagged: a cover over the integers, which accepts `[(1,4)]` for `[(1,2),(3,4)]`. The contracts that the tools decided were not read in this
way, and the two escaped bugs above were of that kind.

**By execution.** [adequacy.py](../verifbench/adequacy.py) runs each accepted contract on small inputs, without the code: a *sound* contract accepts every valid input and rejects every wrong
result; an *exact* one also accepts every result the task allows ([results](../runs/t6-haiku/adequacy.jsonl)). A finite test finds wrong contracts, it does not exclude them.

| Accepted contracts of Haiku | quod (shell) | quod-mcp | dafny |
|---|---|---|---|
| Sound | 18/18 | 16/16 | 15/18, and 3 undecided |
| Exact | 15/18 | 16/16 | 15/18 |

It finds both escaped bugs. The three undecided are merge_intervals, whose unbounded quantifier cannot run, among them the one wrong contract found above: this measure did not catch it. The three sound but not
exact are the shell's binary_search: they fix one index, where the task allows any. **The completeness check may push an agent to over-specify rather than to declare a freedom**, which the Dafny arm, with no such check, does not.

### The held-out tasks

On six tasks that did not shape the compiler, with [a protocol fixed before the runs](../heldout.md), [72 runs](../runs/t7-heldout/report.md) found no unsound accepted contract in any arm. With a base rate of zero, **the measure could not separate the arms**, which says nothing either way on the check:

| Haiku, 18 runs per arm | quod | quod-mcp | dafny | dafny-loop |
|---|---|---|---|---|
| Accepted | 17 | 16 | 18 | 18 |
| Sound by execution | 17 | 16 | 12 | 13 |
| Undecided, all judged adequate | 0 | 0 | 6 | 5 |
| Unsound | 0 | 0 | 0 | 0 |
| Determined by the tool | 15 | 11 | 4 | 8 |

Giving Dafny the check during writing changes what the tool determines (8 against 4), and the sound count stays under the threshold (13 against 12; [recomputed](../runs/t7-heldout/report.md), 14 against 12). The check did refuse one really unsound contract, in `quod-mcp`, which does not appear among the accepted ones. The runs also found a bug of 0.1.6: `quod` hangs at random on the same file, which cost the Quod arms two acceptances, and they showed that both escaped bugs recorded were false.

## What writing them changed in the verifier

- **Sequences are axiomatized** (as Dafny does), instead of using Z3's sequence theory, which
  did not carry quantified facts over `r[..n] + [x]` and made proofs unstable.
- **Loop bodies are checked without the facts about the variables' values before the loop**,
  which misled Z3 (a timeout became a 0.1 s proof).
- **An obligation that fails in Z3's incremental mode is tried again on a fresh solver**; the two
  modes succeed on different queries.
- Tuple and sequence literals take `nat` parts: `(x, c + 1)` where `(int, nat)` is expected.

And in the way Quod is written: [hints and lemmas](../../spec/quodlang.md#hints-and-lemmas).

## Small bugs: a mutant bench

[mutants.py](../verifbench/mutants.py) changes one operator or constant in the code of a verified
program (never in its contracts), and records how `quod check` rejects it: with a counterexample,
without one, or not at all (an equivalent mutant, or a bug the contract does not see). A seeded
sample of 10 mutants per program, over the six solutions above and the two programs of an external
review ([isqrt](../review/isqrt.quod), [prefix_sums](../review/prefix_sums.quod)); 64 valid mutants.

| Compiler | Refuted, with a counterexample | Rejected, no counterexample | Hung | Survived | Median time to reject |
|---|---|---|---|---|---|
| before ([log](../runs/mutants-before.log)) | 7 | 48 | 2 | 7 | 27 s |
| with counterexamples by execution ([log](../runs/mutants-after.log)) | 57 | 0 | 0 | 7 | 1.3 s |

Before asking Z3, the compiler now runs each function on small inputs that satisfy its `requires`,
checking every obligation on the way: a broken one is a certain counterexample, found in
milliseconds where Z3 often timed out. The two hung checks were Z3 not keeping its own time limit
(over 15 minutes); a watchdog now replaces the process. The 7 survivors are all equivalent
mutants (`>=` for `>` where both branches agree, a model function's value on an empty input, a
lemma stopping one step later...).

**Inputs from the solver.** An external counter-review found the family these runs miss: bugs
whose input must satisfy a quantified `requires`, which random inputs almost never do and the
solver does not find either. [quantified.quod](../mutants/quantified.quod) has three such
functions (at least four strictly increasing values, from 10 up); 30 mutants:

| Compiler | Refuted, with a counterexample | Rejected, no counterexample | Survived | Median time to reject |
|---|---|---|---|---|
| random inputs only ([log](../runs/mutants-quantified-before.log)) | 0 | 29 | 1 | 10.7 s |
| and inputs from the solver ([log](../runs/mutants-quantified-after.log)) | 28 | 1 | 1 | 0.2 s |

When few random inputs satisfy the `requires`, the solver finds some, at a fixed length where
the quantifiers unfold. On the eight programs above ([log](../runs/mutants-solver-inputs.log)),
nothing changes: same verdicts, same time.

**Measured and not adopted: bounded unfolding (fuel).** Dafny unfolds a recursive function a
bounded number of times. Tried with 2 levels ([patch](../runs/fuel-experiment.patch),
[log](../runs/mutants-fuel2.log)), on the same mutants: as many refuted (51 of the 55 still in the
sample), 13% less time in all, and the gain was the completeness check giving up sooner on
rle_encode, with the same verdict. But a correct proof failed: the invariant
`forall i in 0..k: sum(xs, i, k) <= here` of max_subarray, even with 3 levels, because the
unfolded `sum` is a term of a lower level that the quantified invariant does not match. That
also rejected an equivalent mutant. Unbounded unfolding stays.
