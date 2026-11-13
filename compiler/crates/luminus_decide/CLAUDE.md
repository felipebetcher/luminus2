# The decisions

The search that decides a hole. It takes a problem and gives a
certificate that refutes it, or a counterexample. It reads no term and
is trusted for nothing: the kernel reads the goal and its hypotheses
into the problem and checks the certificate (`luminus_terms`,
`arithmetic.rs`; `luminus_kernel`, `reading.rs` and `certificate.rs`).

- `simplex`: the general simplex of Dutertre and de Moura over the
  rationals. Its bounds are asserted and taken back, and its tableau is
  kept across branches. A conflict row is the Farkas sum.
- `search`: the branches above it, a loop over a stack. It splits
  lazily on a difference or a guard that the values break, and writes
  the certificate in preorder as it goes. Then `cut` drops the steps no
  end reads.
- `products`: where the values found give a product another value than
  that of its factors, the facts of products, each a product of two facts
  read off the problem, are derived at the root as `Multiply` steps and
  the problem is searched once more. A product of facts is never cut,
  since the new unknowns it brings are numbered in the order met.
- `bounded`: where values are not whole, the split that makes branch
  and bound end, on a direction the facts bound (Bromberger's reduction
  to the bounded directions of the recession cone), or a whole point of
  the facts where every bounded direction is whole. A split is a
  `Split` on a whole form, so the certificate gains no step.

A budget of pivots only refuses: `Answer::Stopped` is no answer of
the problem. The search is complete: every problem with no whole point
is refuted, bounded or not, and every other has its point found.

It depends on `luminus_terms` and `luminus_structures`, and its tests
on `luminus_kernel` for the check of what it gives.
