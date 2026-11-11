# The kernel

The kernel is the oracle: it is shown a finished definition and answers
whether it stands. It only verifies. It searches nothing, chooses nothing,
solves no unknown and fills no hole, and it makes no list that it then
checks: what a check needs beyond the terms (a certificate, a fact about
levels) is written by whoever proposes the definition, and the kernel
checks it. Evaluating a term to compare it is part of checking.

It depends on `luminus_terms` and `luminus_structures`. Its instance of the
rules has no unknown, by type. `extern` is the only trust boundary.
