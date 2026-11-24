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

**What the pairs left show.** Of the 3,576 pairs of E2 that break, the
first printed has no marks in it. The attempt has answered and holds
nothing in one state. In the other it holds its own run of the equation,
partway: it told the equation before its frame did, so its layer posted
`Equated` and runs it (`posted_here`). Where the frame told it first, the
attempt's tell found its view holding the equation and posted nothing.
The first state keeps the attempt; the second must run the attempt's
equation to its end first, and that run's holes made, written into the
attempt and kept into `[1]`, are what the first state's `[1]` lacks. The
marks above come from the same run. So the cause is one: whether a group
holds its own run of an equation follows the order, as A7 was for
actions, because a tell its view already holds posts nothing.

Filtering the marks by what the view around holds made, so that a hole
`[u]` made already is no kept group's, was tried: it removes 120 of the
3,576 pairs and breaks M6, M6b and M6c, which mark a hole the frame made
too (M6c: "whenever the frame made it"). The marks are right; the run
that writes them is the cause.

**Fix proposed.** For the run: either a group runs an equation its own
tell names even where its view holds it already, as it runs every action
its own layer posts; or a run whose two values are one in the view around
its group ends without writing, before any other step of it, since the
view around runs it. For the marks alone, one of: `kept_marks` reads what the view of the group
kept holds and the view around does not, or `alike` compares a layer's
own `made` and marks. The second keeps steps as they are and makes
`alike` finer; the first changes when two makers side by side are met,
which `OneHoleTwoUnknowns` reads, and needs the M6 programs again.
The search misses it without `PAIRS=1`: its `alike_steps_alike` check
compares a state only with its own lists reversed.
