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
  and bound on an unknown whose value is not whole, after the equations
  in hand are reduced to see whether they have a whole solution at all
  (`lattice`). It splits lazily on a difference or a guard that the
  values break, and writes the certificate in preorder as it goes. Then
  `cut` drops the steps no end reads.

A budget of pivots only refuses: `Answer::Stopped` is no answer of
the problem. The search is not complete: an unbounded problem with no
whole point that the equations do not show may reach the budget. The
complete step, the omega test's elimination of an equation, brings a
new unknown, and the certificate has no step for that.

It depends on `luminus_terms` and `luminus_structures`, and its tests
on `luminus_kernel` for the check of what it gives.
