# `equation_law`: the search's language reads a hole as itself

**Statement.** `equation_law` (`Engine.v`), its first clause: the language's
equation of two values ends the same for any members of their two
classes. `laws` assumes it of every language, and the search runs a
language that breaks it.

**Counterexample.** `PAIRS=1 sh search/holes.sh WT3.`: the tally
`alike_steps_alike (pairs of states reached) Ret` breaks 324 of 18,213
pairs. Two reached states hold, in the block's group, an equation task
of one class: `sel(?y) = ?a` in the first, `sel(?y) = 4` in the second,
`?a` and `4` one in both views. The first accepts: the search's
`equation` meets a hole on one side and tells it the other side's value,
`?a = Nat`, which then meets `Bool`. The second refuses: `Nat` and `Bool`
are two numbers. One equation of two classes accepts and the other
refuses.

**Cause.** New: the search's `equation` (`search/holes.ml`) reads a hole
by itself, not by its class, so its end depends on which member a
meeting handed it. Both programs end alike in every order: the tell
the accepted equation makes meets the same conflict.

**Fix proposed.** The search's `equation` reads a hole through its class
(a hole whose class holds a value is that value), so it keeps the law it
is assumed to keep. No engine change: the law is the language's.
