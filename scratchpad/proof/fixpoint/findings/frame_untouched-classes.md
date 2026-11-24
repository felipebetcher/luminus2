# `frame_untouched` is false: a trial's read makes a part in its frame

**Statement.** `frame_untouched` (`necessary/Trials.v`).

**Counterexample.** The search's C1L (`search/holes.ml`), run with
`./holes.sh C1L`: the block makes `?a` in its group `[1]` and reads its
head, and a default of a later stage tells `?a = List(Nat)` in an
attempt. At the barrier the trial `[5;1]` opens in `[1]` and takes in
the reader (`rehomed`). The attempt `[2;5;1]` is kept into the trial,
and the reader, now in the trial, reads `?a`'s head. `HeadOf` makes the
parts of the imitation (`make_parts`) in its own group and in every
group that made `?a`, and `[1]` made it, so `[1]` goes from one hole
made to two while the trial is open. The search printed:

    BROKEN frame_untouched, in C1L. ...
      trial [5;1], in:
        group [1] up [] block main - binds  made 1
      then:
        group [1] up [] block main - binds  made 2

It breaks 2 of 2,707 checks; the program ends as expected, `List`, in
every order. Where the default is given up, the frame keeps the part
made: `ended` gives back what is inside `[1]`, not `[1]` itself.

**Cause.** New: a step inside a trial writes outside it. `make_parts`
reads every group of the state for the makers of the hole, and a trial
holds none of them that are outside it.

**The fix it proposes.** It changes the engine. `make_parts` makes the
parts in the group of the read and in each group that made the hole, but
never outside the innermost trial around the read: a maker outside it is
replaced by the trial. A trial kept carries what it made to its frame
(`keep`, `made_in` of the group around), so the parts reach the frame
exactly when the trial is kept.
