# `barrier_stays`, track barrier

**The statement.** `barrier_stays` (`necessary/Barrier.v`).

**The counterexample.** A run, explaining: the program X11 of
`search/holes.ml` (`sh search/holes.sh X11`). Block 0's try tells its
fact 5 = 1 and then 2, which clash. Block 1's try reads ?y settled,
which nothing tells, so its barrier answers "not proved"; then it tells
its fact 15 = 1 and then 2, which clash. Run explaining, the search
prints:

    BROKEN barrier_stays and own steps, explaining: the same decision, in X11.
      decided there:
        the task at [4;2;0;2] rests on 0 sources
      decided after:
        the task at [4;2;0;2] rests on 1 sources
    BROKEN roots_order_free, in X11.
      roots: clash 15 at -; clash 5 at -
      roots: clash 5 at -

Block 1's barrier decides the same before and after block 0's clash,
but where block 0's clash comes first, the decision's continuation rests
on that clash (`AfterConflict`), and so does block 1's own clash after
it, which is then no root. The error the program reports depends on the
order of two blocks that share nothing. Running, the decision keeps no
sources and both statements hold.

**Its cause.** New: a decision rests on every conflict met so far,
another block's too. `after_conflicts` reads `met_so_far`, which is every
group's `met_here` and the whole of `conflicts`. The barrier's decisions
(`answered` for a freeze, the "not proved" of `barrier_step`,
`open_trial`) and a stuck refusal (`refuse_stuck`) all take it. It is
not cause 17: there a read of one class answers or waits depending on
the order, inside one block's work; here nothing block 1 reads moves.

**The fix it proposes.** A decision rests on the conflicts its own
block's work met, never another block's: `after_conflicts` takes the
group that decides and reads the `met_here` of the groups of
`block_around` that group, and of `conflicts` those that block kept,
which then keeps the block it was met in. A block that reads another's
fact already rests on what that fact was told from, through `ReadOf`.
`barrier_stays` with the fix: X11's two orders keep alike sources, and
`roots_order_free` holds there.
