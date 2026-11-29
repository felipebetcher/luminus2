# The decisions

The search that decides a hole. It takes a problem and gives a
certificate that refutes it, or a counterexample. It reads no term and
is trusted for nothing: the rules read the goal and its hypotheses
into the problem and checks the certificate (`luminus_terms`,
`arithmetic.rs`; `luminus_rules`, `reading.rs` and `certificate.rs`).

- `simplex`: the general simplex of Dutertre and de Moura over the
  rationals with an infinitesimal, so a strict bound is a bound. Its
  bounds are asserted and taken back, and its tableau is kept across
  branches. A conflict row is the Farkas sum. A bound read off a fact
  of the integer sort is rounded, one of the rational sort is exact, and
  an unknown of the rational sort has no bound of its own. It is the
  engine in place of the omega test because its tableau is shared:
  a split costs a few pivots where an elimination is done again for
  each branch, a fact of products adds a row where Fourier–Motzkin
  multiplies pairs, and the rational sort is the same simplex with no
  rounding.
- `search`: the branches above it, a loop over a stack. It splits
  lazily on a difference or a guard that the values break, and writes
  the certificate in preorder as it goes. Each fact derived keeps the
  splits it rests on, and a branch that ends at a conflict reading no
  fact of the innermost split takes the search back past it, its other
  branch never taken (conflict-directed backjumping). Then `unsplit`
  makes each such split its one branch, and `cut` drops the steps the
  rules do not read (`luminus_rules`, `reach`), which it would refuse,
  and numbers again the facts and the products kept.
- `products`: where the values found give a product another value than
  that of its factors, the facts of products, read off the problem, are
  derived at the root as `Multiply` steps after `Product` steps that name
  every product they bring, and the problem is searched once more; a
  product of two strict facts is strict. A
  guard times a divisor is a guarded fact of the problem searched, which
  the search uses by multiplying the fact in hand for the guard. Every
  product is numbered by a `Product` step, and those no step read
  names are cut with the facts no step read reads.
- `bounded`: where values are not whole, first what the equalities in
  force give, read as a lattice: a split on a whole form they fix at a
  value that is not whole, where they have no whole solution, or on a
  bound made whole on their whole points, divided by the gcd of what is
  left of it once they are solved, where that cuts the values found (the
  omega test's exact steps, before any split on an unknown, whose range
  may be 2^64 wide); else the split that makes branch and bound end, on
  a direction the facts bound (Bromberger's reduction to the bounded
  directions of the recession cone), or a whole point of the facts where
  every bounded direction is whole. A split is a `Split` on a whole
  form, so the certificate gains no step.
- `closure`: the congruence closure of decided equality, over nodes the
  checker interns, a leaf or a head applied to nodes, each head saying
  what congruence does at each argument and whether it is a constructor.
  Union-find by moving the smaller class, a table of signatures, a proof
  forest; constructors taken apart and disjoint, a difference met and a
  cycle under constructors are its contradictions. Its explanation is a
  flat array of steps, each pair proved once, walked as a loop over a
  stack; it is no certificate, but what the checker writes a term
  from, which the rules type. It names the pairs of numbers that would
  make two calls one, which the checker asks the arithmetic of and
  gives back as equations, and the pairs of calls that are one but at a
  position whose argument's type reads another, whose argument the
  checker casts and gives back as a node. A call congruent to a
  head at nodes is found in its table of signatures without making a
  node (`congruent_call`). A budget of merges only refuses.

The two sorts share no unknown, so one tableau holds both: branch and
bound and the reduction read the integer sort alone, and a difference of
rationals splits strictly. A budget of operations only refuses, each
term a pivot touches costing the words of its numbers and the terms of
its row (`simplex.rs`, `Tableau::operations`):
`Answer::Stopped` is no answer of the problem. The search is complete: every problem with no whole point
is refuted, bounded or not, and every other has its point found.

It depends on `luminus_terms`, `luminus_structures` and
`luminus_rules`, whose check of a certificate says which steps it
reads, so a certificate is cut by the one rule that checks it. The closure's
tests replay each step of an explanation against its nodes.
