# dafny-complete: a measuring instrument of this benchmark

Quod's check that a contract determines its result, applied to the Dafny contracts of the
benchmark, so that both languages are measured in the same way. It is kept here so that the
published figures can be reproduced. It is not a product: it is neither packaged nor maintained.

**Known limit.** This version (0.4.0) reads "no error reported" as "proved", although Dafny can end
a proof attempt without a verdict. The verdicts behind the main figures were therefore computed
again on 23 December 2026, counting only the proofs that Dafny reports as passed: the 24 of Phase 0
and the 36 of the held-out tasks ("12 of 36"). None changed.

`python bench/dafny-complete/tests/bench_regression.py` replays the 24 verdicts of Phase 0.
