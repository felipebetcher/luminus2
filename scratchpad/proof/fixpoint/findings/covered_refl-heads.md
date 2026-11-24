# `covered_refl` asks a state that keeps no conflict

**Statement.** `covered_refl` (fixpoint/Information.v).

**Counterexample.** `covered_refl_fails` (fixpoint/lemmas/CoveringCounterexamples.v):
for every language that keeps its laws, a well-formed state with no
clash whose Root layer holds two decisions of one hole, each by its rule,
with the conflict they met kept on the hole's class, covers neither.
`decision_of` reads no decision where a layer's decisions disagree, and
`decisions_agree` (Engine.v) lets them disagree where the hole's class is
marked. An explaining run keeps such a conflict in a block's own work,
and a decision told after it is kept beside it (`decided_in`).

**Cause.** 5, a premise missing; it comes from 17: a class that met a
conflict takes in what is told of it (`kept_too`), and `covered` reads
it as any other class. Only an explaining run keeps a conflict
(`met_conflict`), and the search checks the layer-1 statements on running
states alone. `one_head_parts_one-classes.md` is the same cause.

**The premise.** No group keeps a conflict (`keeps_no_conflict`,
Covering.v). The search checks it on every state it reaches
(`keeps_no_conflict_check`): it holds on 62,711 checks. With it,
`covered_refl_given_holds` (Covering.v) proves the statement; it does not
read `clash_free`.

**Fix proposed.** No step changes. `covered_refl` takes
`mode_of s = Running`, as `local` and `grows` do, and `well_formed` gains
the part that a running state keeps no conflict in any group.
