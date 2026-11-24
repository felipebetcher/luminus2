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

**The language cannot keep the law as worded.** A lawful equation of a
hole and a value compares the value with the hole's class where the
class holds one, and tells the hole the value where it holds none:
telling the two apart reads an absence, which no rule may. Reading the
hole's head first and waiting where it has none is monotone, but then
the engine's rule for a class left with a value that waits and no head
(`meet`: the language's equation meets its least hole and tells it the
value's head) waits for ever: run so, WT1 and WT2 are refused where they
answer `Nat` and `Bool`.

**Fix proposed.** The law's first clause speaks of members that are values.
A hole is a member only where the engine hands it one: the class's least
hole, where the class held no value (`meet`), and that equation is the
hole told the value's head. So `equation_law` compares the ends of two
equations whose members are values of the two classes, and
`holds_task_here` holds an equation task with a hole member only by a
task of its group with the same hole member. That changes the contract
(`Engine.v`, `EngineStatements.v`) and no step; it waits for a
decision.
