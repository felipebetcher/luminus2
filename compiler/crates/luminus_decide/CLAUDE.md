# The decisions

The search that decides a hole. It takes a problem and gives a
certificate that refutes it, or a counterexample. It reads no term and
is trusted for nothing: the kernel reads the goal and its hypotheses
into the problem and checks the certificate (`luminus_terms`,
`arithmetic.rs`; `luminus_kernel`, `reading.rs` and `certificate.rs`).

- `simplex`: the general simplex of Dutertre and de Moura over the
  rationals. Its bounds are asserted and taken back, and its tableau is
  kept across branches. A conflict row is the Farkas sum.
- `search`: the branches above it, a loop over a stack. It does branch
  and bound on an unknown whose value is not whole, and splits lazily on
  a difference or a guard that the values break. It writes the
  certificate in preorder as it goes.

A budget of pivots only refuses: `Answer::Stopped` is no answer of
the problem.

It depends on `luminus_terms` and `luminus_structures`, and its tests
on `luminus_kernel` for the check of what it gives.
