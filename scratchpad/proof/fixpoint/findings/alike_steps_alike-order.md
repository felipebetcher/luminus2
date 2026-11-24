# `alike_steps_alike` is false: `alike` holds a run by what it is for, and a group's step reads it as a task

**Statement.** `alike_steps_alike` (`EngineStatements.v`).

**Counterexample.** The search's check reverses every list of a state,
and drops equation tasks before it compares (`without_equations`). Run
on pairs of states that one program reaches and `alike_b` takes as
alike (`PAIRS=1 ./holes.sh A5`, `PAIRS=1 ./holes.sh E2`), it breaks:

    alike_steps_alike (pairs of states reached)  A5:  8096 pairs,  2900 broken
                                                 E2: 32712 pairs, 12060 broken

- A5. The first state: the attempt `[12;0;1]` has answered and holds
  nothing. The second: the same, with a run of the action `60` in the
  attempt at its first step. `alike` holds that run because `60` is
  posted in `[1]` too (`holds_task`, `posted_above`). Both are reached:
  in the first the attempt posted `60` after `[1]` did, so its `Post`
  went on with no run; in the second it posted first. The first keeps
  the attempt; the second cannot, since a task is still inside it
  (`own_step`, `busy`).
- E2. An equation task partway, alike to the same task further on:
  `holds_task` reads an equation task by the two classes it joins. A
  `Tell` of the equation's run is kept in its frame, so its step leaves
  a state alike to the one before. The other state has no step that
  changes nothing.

The first case changes a verdict. A7 (`./holes.sh A7`) ends two ways:

    FAIL A7. an action posted in an attempt, then in its frame, reads a hole only the attempt has told: ...
      458 states, 417 branching, 57 reach two ends
      refused
      answer 1

The attempt makes `?z`, tells `?z = Nat` and posts `60`. The check
`24` posts `60` in `[1]` once `?b` has a head. The run of `60` reads the
head of `?z` and tells `?a = List(Nat)`.
- The attempt posts first. Its run reads `?z`, which the attempt holds,
  and tells `?a` in the attempt. `?a` was made outside it and `[1]`
  holds no value for it, so the attempt waits (`script_of`). The run in
  `[1]` waits for ever on `?z`, which `[1]` holds no value for. The
  barrier refuses the attempt as stuck, and then the block.
- `[1]` posts first. The attempt's post goes on with no run. The
  attempt has nothing to wait on and is kept. `?z = Nat` reaches `[1]`,
  `[1]`'s run reads it and tells `?a`: the block answers 1.

**Cause.** New: a task held by what it is for. `holds_task` holds an
action's run where the action is posted around its group, and an
equation task by the two classes it joins, or by none where the two
are one, as `covered` does. Every step that reads tasks one by one sees
what `alike` does not: a group's own step (`busy`), stability
(`stable_in`), the stuck refusal (`waited`) and `TwoHeads`
(`settling`).

For actions the difference follows the order. A post in a group around
stops a later post inside from running (`Post` reads `posted_around`),
but a post inside never stops one around. So whether an attempt holds
its own run follows which post came first. That run reads the
attempt's view, which holds more than the view around.

**The fix it proposes.** It changes the engine.
- A post runs the action in its own group unless that group's own
  layer has posted it already (`posted_of`, not `posted_around`). Then
  which runs exist follows the posts and not their order. A7 refuses in
  every order. `holds_task` then holds an action's run only as a task
  alike, and `posted_above` goes. The cost is a second run where an
  attempt posts what its frame posted. That run reads the attempt's
  view, which the frame's run cannot read.
- `equation_task` reads `posted_around` for `Equated` in the same way.
  The same change applies there.
- Equation tasks stay read by their classes. The fixed point needs this
  (causes 3 and 7). So a step of an equation run that no read sees needs
  the other state to stay where it is. The statement then reads
  `alike s1' s2 \/ exists s2', step s2 s2' /\ alike s1' s2'`. An
  equation run keeps its tells until it accepts. Its holes made
  (`made_in`) and heads read (`heads_read`, `make_parts`) are written at
  once, and a read sees them. Two alike states whose equation tasks
  hold other members, or where one holds a task the other does not,
  can then step apart. The search shows only the first part, the step
  that no read sees (E2). The fix proposed: the run keeps what it makes
  and what it reads by head in its frame until it accepts, as it keeps
  its tells. This is not checked.
