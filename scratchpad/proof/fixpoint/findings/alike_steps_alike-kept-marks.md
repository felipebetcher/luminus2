# `alike_steps_alike`: keeping a group reads its layer's own marks, which `alike` reads by the view

**Statement.** `alike_steps_alike` (`EngineStatements.v`).

**Counterexample.** `PAIRS=1 sh search/holes.sh E2.` prints a pair of
reached states that `alike_b` takes as one and that step apart. In both,
the attempt `[8;0;1]` has answered and its frame `[1]` holds the
equation of `thr(?x,Nat)` and `thr(Nat,?x)`, with the hole `?900` its
run made. In the first, the attempt ran that equation too, before its
frame did, so its layer holds the equations and its marks
(`kept_makers`) name `?900`; in the second its own tell found the view
holding it already and added nothing. Keeping the attempt marks `?900`
in `[1]` in the first state only (`kept_marks`), and the marks are what
`two_makers` reads, so the two kept states are not alike.

**Cause.** New, of the kind of cause 21: a step reads a layer's own
share where `alike` reads the view. `kept_marks` reads `made_of g` and
`kept_makers_of g`; `views_alike` compares `made_around`, and
`group_alike` compares `kept_makers` per layer.

**Fix proposed.** One of: `kept_marks` reads what the view of the group
kept holds and the view around does not, or `alike` compares a layer's
own `made` and marks. The second keeps steps as they are and makes
`alike` finer; the first changes when two makers side by side are met,
which `OneHoleTwoUnknowns` reads, and needs the M6 programs again.
The search misses it without `PAIRS=1`: its `alike_steps_alike` check
compares a state only with its own lists reversed.
