# Related work: checking the strength of (LLM-written) specifications

*Written 2026-10-21 after publishing dafny-complete, Quod's completeness check applied to Dafny (now only [an instrument of the benchmark](../bench/dafny-complete/)); MutDafny added 2026-10-22. Lahiri 2024 was read in its arXiv HTML
version; the other entries are summarized from their abstracts and from search results and should
be read in full before being cited in detail.*

## Closest prior work

**Lahiri, "Evaluating LLM-driven User-Intent Formalization for Verification-Aware Languages",
FMCAD 2024** ([arXiv 2406.09757](https://arxiv.org/abs/2406.09757)).
Symbolically tests Dafny specifications against input/output test cases:

- *correctness (soundness)*: `{true} x := i; y := o {φ(x, y)}` holds for every test `(i, o)`;
- *completeness*: the fraction of **mutated outputs** `o'` for which that Hoare triple does not
  verify (a kill rate, inspired by mutation testing);
- implemented as a ~400-line Python script generating Dafny programs; evaluated against human
  `strong_spec` / `weak_spec` labels on MBPP-based Dafny specifications (mostly GPT-4 generated): of
  153 problems with specifications, the paper had applied the metric to 64. Its example of a weak spec (`count` only constrained to be non-negative) is exactly
  the kind of contract we found.
- Appendix B discusses a per-test uniqueness check, `{x == i ∧ φ} skip {y == o}`, and sets it aside
  because it only gives a Boolean verdict and only rewards specifications that constrain the output
  to a unique value.

**This is the same core idea as dafny-complete's witness step** (mutate an output on a concrete
input, ask Dafny), published two years earlier. We should have cited it from the start.

**Amaral, Mendes, Campos, "MutDafny: A Mutation-Based Approach to Assess Dafny Specifications"**,
ICSE 2026 ([arXiv 2511.15403](https://arxiv.org/abs/2511.15403); abstract and first sections read).
Mutation testing applied to Dafny *specifications*: the tool injects faults into the **code** (40
mutation operators, some synthesized from bug-fix commits in public Dafny projects) and checks
whether the mutant still verifies; a surviving mutant may reveal a weak specification. Evaluated on
794 real-world Dafny programs; a manual analysis of a subset of the surviving mutants identified
five weak specifications (about one every 241 lines of code).

Same goal as dafny-complete, from the other end. The differences, as far as the abstract goes:

- MutDafny mutates the implementation; dafny-complete leaves the code alone and questions the
  contract directly (can two different results satisfy it?).
- A surviving mutant is a *possible* weakness, to be confirmed by hand (it may be an equivalent
  mutant); a dafny-complete witness is two distinct results that Dafny accepts.
- For a mutant to survive, its proof (loop invariants, lemmas) must still go through, which a code
  change can break for reasons unrelated to the contract; dafny-complete never re-proves the body.
- MutDafny's operators can reach properties the contract states about intermediate behaviour;
  dafny-complete only looks at the input/output relation of each method.

The two are complementary, and MutDafny's corpus of real-world programs would be a good shared
benchmark.

## Other related work

- **Goldweber, Yu, Vakil Ghahani, Kapritsos, IronSpec** (OSDI 2024; its section on sanity checks read): mutation testing of
  specifications, hand-written spec-testing proofs, and an Automatic Sanity Checker that flags from the AST, without a verifier,
  postconditions that depend on no input and outputs that no postcondition constrains. It asks nothing about uniqueness, and it is
  cheap and complementary: its first flag would catch `ensures len(result) == 0`, which Quod's completeness check accepts.
- **Agarwal et al., Verus-SpecGym** ([arXiv 2605.26457](https://arxiv.org/abs/2605.26457); read in part): evaluates specifications by
  executing them on tests of valid and invalid inputs and of correct and incorrect outputs, and reports that an LLM judge misses
  26% of the failures this evaluator catches.
- **Languages for agents** ([agentlanguages.dev](https://agentlanguages.dev/), read 2026-11-04): among those tagged for verification,
  Thermite's tool probes for vacuous conditions and surviving mutations, Prove generates wrong mutations of a body for its author to answer, and Vera
  does not count a proof with an unsatisfiable precondition. None of the pages states a check that a contract determines a unique result.
- **[Semaprax](https://github.com/wavect/semaprax)** (its documents read 2026-12-30), a systems language for coding agents, has since added such a check, in an
  optional review script: does a contract leave two results open for the same input? It came from
  [a discussion in Vera](https://github.com/aallan/vera/issues/2062), itself inspired by [Rattle](https://github.com/anthropics/rattle), and was
  [extended to simple arithmetic](https://github.com/wavect/semaprax/issues/3139) after reading Quod's README. Its scope is deliberately small: comparisons of integers and
  Booleans, and bounds such as `result == x + 1` over at most 4,096 inputs; the rest is reported as unknown.
- **Endres et al., nl2postcond** (FSE 2024, [arXiv 2310.01831](https://arxiv.org/abs/2310.01831)):
  LLM-generated postconditions for mainstream languages; completeness measured by how many *code
  mutants* of a reference implementation a postcondition rejects. Needs reference code and tests.
  Follow-ups: [Beyond Postconditions](https://arxiv.org/abs/2510.12702) (LLMs biased towards
  simple, incomplete postconditions), [PostCondBench](https://arxiv.org/abs/2605.03356).
- **Sun et al., Clover** (Dafny workshop @ POPL 2024, [arXiv 2310.17807](https://arxiv.org/abs/2310.17807)):
  checks *consistency* between code, docstring and Dafny annotations; the verifier check is exact,
  the docstring/annotation checks rely on an LLM.
- **Lahiri, "Intent Formalization: A Grand Challenge for Reliable Coding in the Age of AI Agents"**
  (2026, [arXiv 2603.17150](https://arxiv.org/abs/2603.17150)): names *validating specifications*
  as the central bottleneck and calls for semi-automated metrics of specification quality, with or
  without code.
- **Vacuous / weakened specifications** are a documented failure mode: the
  [vericoding benchmark](https://arxiv.org/abs/2509.22908) reports models giving trivial solutions
  to weak specs; [SWE-Proof](https://arxiv.org/abs/2609.21190) audits passes for spec integrity
  because weakening the spec until the proof goes through is an obvious temptation for an agent;
  [Verus-SpecGym](https://arxiv.org/abs/2605.26457) finds that an LLM judge misses many incorrect
  specifications that a failing test exposes; [SpecRL](https://arxiv.org/abs/2604.05820) uses
  test-based completeness as a training reward.

## What dafny-complete adds (modestly)

| | Lahiri 2024 | nl2postcond | MutDafny 2025 | dafny-complete |
|---|---|---|---|---|
| Needs tests (input/output pairs) | yes | yes | no | **no**: runs the method itself |
| Mutates | expected outputs | reference code | the implementation | nothing (proves uniqueness, then probes outputs) |
| Universal check over all inputs | no (per test) | no | yes (the mutant must verify) | **yes**: a uniqueness lemma, proved symbolically |
| Meaning of a weakness verdict | verification *failed* ⇒ counted as killed (an unknown is read as a kill) | test-based | a mutant verifies ⇒ possible weakness, confirmed by hand | witness only when Dafny reports no error on both results |
| Output | a score per specification | a score | surviving mutants | per-method verdict with a concrete witness, CLI + JSON for agents |

The empirical part (agent-written contracts in a Python-vs-Dafny benchmark, with hidden tests) is
small but, as far as this review goes, a fresh data point: most of a smaller model's contracts
were near-empty, mostly on correct code.

For Quod, the design consequence stands and goes beyond a metric: completeness becomes a **compile
rule** with a declared escape hatch (`loose`), instead of a score computed after the fact.
