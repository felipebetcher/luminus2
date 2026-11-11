# The kernel

The kernel is the oracle: it is shown a finished definition and answers
whether it stands. It only verifies. It searches nothing, chooses nothing,
solves no unknown and fills no hole, and it makes no list that it then
checks: what a check needs beyond the terms (a certificate, a fact about
levels) is written by whoever proposes the definition, and the kernel
checks it. Evaluating a term to compare it is part of checking.

It depends on `luminus_terms` and `luminus_structures`. Its instance of the
rules has no unknown, by type. `extern` is the only trust boundary.

## How it is laid out

- The rules are the methods of `Check<R>`, where `R: Run` is who runs
  them: evaluation (`evaluate.rs`), conversion (`convert.rs`), typing and
  the telescope (`typing.rs`), and the rules of a declaration (`admit.rs`).
  Each is written once. `Run` gives the terms of the block in work, the
  solution and the type of an unknown, and what to do where a comparison
  meets an unsolved one. What a later rule needs of whoever runs it, as a
  fact about levels, is a method of `Run`.
- `Kernel::admit` runs them over a frozen block with `Admission`, whose
  unknown is `Never`. It is the only maker of an `Admitted`.
- A check owns a `Region` (`value.rs`): the values, the pairs found equal
  and the types found. It is cleared between checks and no value outlives
  its check. `checkpoint` and `rollback` are for a run that tries a
  comparison and gives it up.
- A rule refuses with a `Wrong`, and never panics on a term: a term that
  cannot be typed is `Malformed`, and the bounds of a check give `Bound`.

## What the rules cover

Sorts, function types, functions, calls, definitions and their unfolding,
types with parameters and their constructors, and `match`. A sort is
compared by its class alone. Not there yet: classes and the count of uses,
levels, indices, positivity, termination, eta, propositions, tokens,
arithmetic, the rules of computation.
