# `alike_steps_alike`: whether a group runs its own equation follows the order

**Statement.** `alike_steps_alike` (`EngineStatements.v`), its case of a
group's own step.

**Counterexample.** `PAIRS=1 sh search/holes.sh E2.`: the tally
`alike_steps_alike (pairs of states reached) a group's own step` breaks
48 of 486 pairs. In both states the attempt `[8;0;1]` has answered and
nothing runs in it; its frame `[1]` runs the equation of
`thr(3,?01)` and `thr(?01,3)`. In the first, the attempt told its two
sides before the frame did, met the two classes in its own view and ran
the equation itself, which made the hole `?900` in its layer; in the
second, the frame told first, so the attempt's tell found the two
classes one and ran nothing. The views are the same, so `alike` takes
the two as one. Keeping the attempt marks `?900` in the frame in the
first state only (`kept_marks` reads `made_of g`), and the marks are what
`two_makers` reads.

**Cause.** Cause 25 again, for equations: a group runs an equation where
a tell meets two classes not one in its view (`equate`, `posted_here`),
so whether an attempt runs one its frame runs too follows which of the
two told first. An equation's run reads its view, so the attempt's own
run can get further than the frame's (a value whose head waits on a
hole only the attempt holds); its results land in its layer, and its
holes in its `made`, which `kept_marks` and `script_of` read.

**What does not fix it.** Reading the marks through the view (a mark of
a hole made around the group is no mark): keeping a group makes its
holes in the group around, so every mark would read as none, and M6c
faults where the frame made the hole too. Leaving an equation's holes
out of `made`: `script_of` then counts what the equation told of them
as pending.

**Fix proposed.** Decide once where an equation's run lives, together
with the waits track's change to what an equation's run keeps in its
frame (`kept_write`): which groups run an equation must follow what each
view holds, not which tell came first.
