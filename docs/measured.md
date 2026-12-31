# What we measured

*The idea, the measurements and what is missing: [A compiler that refuses a contract that says too little](https://dev.to/malek_aitouaret_f026758c/a-compiler-that-refuses-a-contract-that-says-too-little-5521) (dev.to). Phase 0 in full: [Green proofs, empty promises: when AI agents write their own specifications](https://dev.to/malek_aitouaret_f026758c/green-proofs-empty-promises-when-ai-agents-write-their-own-specifications-59lf) (dev.to).*

- **Phase 0, Dafny.** Asked to write *verified* Dafny, a smaller model produced contracts that
  verify but barely say anything: 5 of 8 only constrained a length, a format or a shape. One of
  those methods was wrong, and the proof did not notice. Hence Quod's
  [pillar 5](../spec/kernel.md#5-complete-specifications): every contract must determine its result.
- **Quod 0.1, by an agent.** Given only the [language reference](../spec/quodlang.md#the-language),
  an agent wrote the six VerifBench tasks without strings; all six verify and pass the hidden
  tests ([run quod1](../bench/quod/README.md#an-agent-writes-them)). No weak contract got through.
- **A complete contract can still say how rather than what.** In that run, four of the six
  defined the result by a second implementation, or restated the body. `quod check` now reports
  the [style of every contract](../spec/quodlang.md#contract-style) (properties, model, restated,
  missing), with a warning for the last two.
- **A smaller agent finds the holes.** A Haiku run found three ways around the completeness
  check (a contract no solver model could refute, a `loose` that accepts everything, no ensures
  at all), each now caught.
- **Larger programs.** Two models wrote billing engines of about 300 lines over three modules:
  24 of 24 verified and pass an oracle ([report](../bench/runs/t9-billing/report.md)). Rules and
  oracle have the same author as the compiler, so a test written by someone else is the next step.
- **Held-out tasks: asked for, or enforced.** In 72 runs on six new tasks
  ([report](../bench/runs/t7-heldout/report.md)), every prompt, in Dafny as in Quod, told the agent to
  write contracts that fully capture the result, and on those tasks it did: no accepted contract
  was unsound, in any arm. What separated the arms is what could be checked: all 33 accepted Quod
  contracts could be tested against wrong results, against 25 of 36 in Dafny, and the tool
  itself established that 26 of 33 determine their result (or declare their freedom), against 12
  of 36 for Dafny's. Dafny has no such check: those 12 were found by applying Quod's own to the Dafny
  contracts ([instrument](../bench/dafny-complete/)), which one of the two Dafny arms had to use while writing
  (4 of 18 without it, 8 of 18 with it). Phase 0 shows what happens when the prompt does not ask: 5 of 8 contracts
  said almost nothing, and they verified. Quod does not depend on the prompt: a contract that says
  too little does not compile. Whether the contract says what was wanted is the person's part,
  and that is what the seal is for: a person checks the intent
  once, the prover holds the code to it.
- **The verifier is attacked in the open.** Adversarial reviews (by a language model, with
  replayable programs) look for false proofs. The first four, up to 0.4.0, found among others a length
  axiom that was too strong and a z3 that answered `unsat` after an interrupted check. The latest, of 1.12.0
  in December 2026, found fifteen false programs that were accepted: 1.13.0 refuses them all, and they are now
  [tests](../tests/attacks/unsound). As for any verifier, more reviews are welcome.
