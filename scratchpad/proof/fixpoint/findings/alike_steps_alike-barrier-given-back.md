# `alike_steps_alike`: the barrier's step on TB1

**Statement.** `alike_steps_alike` (`EngineStatements.v`), its case of
the barrier's step, `alike_steps_alike_barrier_step`
(`necessary/AlikeAssembly.v`).

**Counterexample.** `PAIRS=1 sh search/holes.sh TB1`: the tally
`alike_steps_alike (pairs of states reached) the barrier's step` breaks
4 of 54 pairs with this pass's engine, and 2 of 8 at
`origin/explore/engine-model` `18de36ff`. `SHOW=1` prints the two states
and the decision's end that the other state runs to nothing alike to.
Cause 28 (a copy set aside compared in its lists' order) was meant to
close it, and the break is still there after that fix.

**Cause.** New, not yet found: something the barrier's decision reads
on a trial given back that `alike` does not compare, or compares
otherwise.

**Fix proposed.** None yet. Whoever takes it reads the pair `SHOW=1`
prints first.
