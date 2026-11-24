# `alike_steps_alike`, the case of `Ret`: an equation held by its classes alone accepts where the other state has no task

- Statement: `alike_steps_alike` (EngineStatements.v), its case of a
  step of `Ret` (`alike_steps_alike_ret`, necessary/AlikeSteps.v).
- Counterexample: `PAIRS=1 sh search/holes.sh E2`, the tally
  `alike_steps_alike (pairs of states reached) Ret`: 864 of 65,971 pairs
  break. The first printed: two reached states, alike. In the first, the
  attempt `[8;0;1]` runs its own equation of `thr(3,?01)` and
  `thr(?01,3)`, at `ret 0`, having kept the hole `?900` and the tells
  `?01 = ?900` and `?900 = 3`. In the second, the attempt's layer holds
  only one of the two equalities, and it posted no equation: the two
  classes are one in its view, so `holds_task` holds the first state's
  equation task by its classes alone. The frame `[1]` runs the same
  equation in both. The first state's step accepts and writes `?01 = 3`
  and the hole `?900` into the attempt's layer. The second state's only
  equation writes them into the frame's layer, so no state it runs to has
  the attempt's view without the frame's.
- Cause: new. `alike` holds an equation task by the two classes it
  joins, so a state with the task is alike one without it; the task's
  acceptance writes what its run derived (`kept_write`) into its own
  group, where the other state derives it only in a group around. Both
  orders end alike (every named program ends alike in every order); one
  step is not matched by one run.
- Fix proposed. Either the statement: a step of one state and a run of
  the other meet again, each by a run (`exists s1'' s2'', runs s1' s1''
  /\ runs s2 s2'' /\ alike s1'' s2''`), which is what the induction over
  barriers needs; or `alike`: an equation task is held only by a task of
  its group joining the same two classes, not by the classes being one,
  and the reversed-lists check keeps the run partway alike one not begun
  only where both hold the task. The engine's steps need not change.
- The same cause breaks TH1 and WT3 (`PAIRS=1 sh search/holes.sh TH`,
  `... WT`), at a step of `Ret` in each, where the equation task's two
  values are one class already, so `holds_task` holds it by nothing in
  the other state.
  - WT3: the task `sel(?y) = ?a` at `ret 0` accepts, and writes what its
    run read by head (`?a = 3`, the imitation at the head of its class).
    The other state has no such task and never writes it.
  - TH1: the task `20 = 21` at `ret 0` still runs in one state and has
    ended in the other. `fault_now` holds `TwoHeads` back while an
    equation of the class runs (`settling`), so the state without the
    task can only fault, where the other takes the block's step. AS5,
    TH1 beside another equation, breaks so at steps of `Ask`, `Tell`
    and `MakeHole` too: any step the first state takes while the
    equation runs.
  Both fixes proposed above meet TH1: run on, the first state faults
  too.
