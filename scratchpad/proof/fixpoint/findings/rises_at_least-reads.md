# The reads' `rises` ask that nothing on the less's chain has failed in the more

**Statement.** `rises_at_least` (fixpoint/AtLeast.v); by the same pair,
`rises_final_value` (FinalValue.v), `rises_bound` (Bound.v),
`rises_head_of` (HeadOf.v) and `rises_tell_fact` (TellFact.v): each reads
its group's view through the layers of the chain.

**Counterexample.** `rises_at_least_fails`
(fixpoint/lemmas/ReadsCounterexamples.v): for every language that keeps
its laws. The less holds the task's group `[2]` under `[1]`, and a value
of the fact in `[1]`. The more has failed `[1]` and holds `[2]` under
another group `[3]`, whose view holds no value. `rises` asks the more to
cover only what lies inside no group the more has failed, read along the
less's chain: neither `IGroup [2] [1]` nor the value in `[1]` is asked.
Every premise holds, the less's read answers and the more's waits.

**Cause.** 8, through 14: `rises` takes both states well formed so that
every group on the chain of the task's group is in both under the same
parent; once it asks cover only outside the groups the more has failed,
a parent the more has failed is not asked for, nor what it holds. No run
reaches such a pair: a group's parent never moves in propagation.

**The premise.** Nothing on the less's chain of the task's group has
failed in the more (`chain_unfailed`, Reads.v). The search checks it on
the pairs `rises` runs on (`chain_unfailed_checks`, search/Checks.v): it
holds on all 122,671 where `rises`'s premises hold. With it,
`rises_at_least_given_holds`, `rises_final_value_given_holds`,
`rises_bound_given_holds`, `rises_head_of_given_holds` and
`rises_tell_fact_given_holds` prove the five (`rises_given`, Reads.v):
the less's chain of the task's group is the more's, each group on it of
the same kind (`chains_same`, `kinds_same`).

**Fix proposed.** No step changes. `rises` takes `chain_unfailed` in place
of `failed_at (state_of J) (group_of t) = false`, which it implies.
`Decide` reads its group's view too and can meet the same pair.
