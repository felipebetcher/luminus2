# Findings

A track that finds a statement of the contract false, or a statement it
needs missing, adds one entry below, under "Open". The contract changes
only in a revision that takes these entries grouped by cause; until then
a track proves against the tagged statements and goes on with the rest.

An entry gives:
- the statement, and its file;
- the counterexample: the file of `fixpoint/lemmas/` and the name of the
  theorem that proves it false, or, for a run, the program of
  `search/holes.sh` and its two ends;
- its cause: the number of one below, or "new" with a sentence that names it;
- the fix it proposes.

## Causes, and what the contract does about each

1. **A state the engine never reaches.** Two groups of one name, a group
   its own parent, a group with no parent, a task in no group, two tasks
   of one name, a group with no main that keeps ends. `well_formed`
   (Engine.v) rules each out by a part of its own; `wf` (Information.v) is
   a premise of `local` and `grows`, of the information `rises`,
   `closed` and `by_step` step on, and of the start of every run
   statement. `closed`, `completeness`, `rest_is_frontier` and
   `fixed_point_alike` take the start reached.
2. **The order is not reflexive.** A state does not cover a fact it
   holds where `held` leaves out the layer that holds it; a read of it
   from inside the group then waits for ever. `held` reads every layer
   of the view, and `covered_refl` states the order reflexive.
3. **An equation task partway.** Where its run tells as it goes, a task
   partway has told what one not begun has not. Its tells wait in its
   frame until it accepts (`equation_task`, Engine.v), and a task whose
   two classes are one is held (`holds_task`).
4. **The fixed point holds items no run holds.** A step on information
   that leaves out that a group failed opens groups inside it that a run
   which fails it first never opens. A run that rests covers an item
   inside a group it failed, by the groups derivable (`covered_by_run`,
   `inside_derivably`).
5. **A law or a premise too strong, or missing.** `equation_law`'s last
   clause holds where no class holds two heads; `rises` takes the more
   information quiet, a clash being an upper bound missing
   (`clash_free`); an equality its rule decided is covered by the same
   decision.
6. **Sources follow the order.** A tell that does not raise a value keeps
   the first teller's sources, so two orders end apart where sources are
   kept. A run that is not explaining keeps none (`kept_sources`,
   Engine.v).
7. **Lists compared as multisets.** A multiset needs its items unique to
   be read as a set, and an equation task read by the members it holds
   follows the order. `alike` reads tasks by `holds_task`, as `covered`
   does, and waiters and choices as sets, `well_formed` holding no two
   waiters of one group and no choice twice.
8. **A chain known in part.** Information that names a group's parent
   and not the parent read a shorter chain than more information did.
   `rises` takes both the less and the more well formed, so every group
   on the chain is in both under the same parent. A group's name is not
   its chain: a trial takes in what is inside its group, and `keep` moves
   a kept group's contents to the group around, so a chain moves at a
   barrier, though never in propagation.

## Open

### `every_order_ends_alike` (EngineStatements.v): a decision in an attempt beside one in its frame

- Counterexample: the program below, added to `search/holes.ml`, ends
  `answer 99` in one order and `fault Twice` in another.
  ```
  "D9. a decided hole made in the frame, decided Bool in an attempt and Nat beside it",
  [ (10, fixed (giving 1 [ 20 ] (fun hs -> made_decided [ List.hd hs ] (fun d ->
       attempt (decide d bool (retn 0)) (fun _ -> head (dv d) ret) (fun _ -> retn 99)))));
    (20, on (fun a _ _ -> made_decided [ a ] (fun d -> decide d nat (retn 0))))], Answers 3;
  ```
  Where the frame decides first, the attempt's decision sees it and the
  run faults `Twice`. Where the attempt decides first, the frame's
  decision reads only the frame's view, where the attempt's is not, so
  it is told; the attempt's view then holds Bool and Nat in one class
  and the attempt fails.
- Cause: new. `decide` looks for a decision of the hole in the deciding
  group's view, not in the views of the groups inside it.
- Fix proposed: one of two, a choice of the design. Either `Twice` is
  read in every view a decision reaches, so the frame's decision faults
  where a group inside holds another; or two decisions in two views are
  a conflict of the inner one, so the attempt's decision, which sees the
  frame's, fails the attempt rather than fault.

### `completeness_from_closed` (fixpoint/Assembly.v): a task's point, by name

- Counterexample: none. The proof takes as a premise that whether a task
  is in a list can be decided; a task holds a function, so no equality
  decides it.
- Cause: new. A point a run passed is read by a task's equality.
- Fix proposed: read "a point the run passed" by the task's name, which
  is decidable and unique (`tasks_apart`). It needs every step of a task
  to advance its name, where `stays` and `reading` keep it, and a lemma
  that two derivable tasks of one name are one task. The second is the
  substance: a step's continuation depends only on reads by threshold.

### `holds_task` (EngineStatements.v): an equation task whose classes are one

- Counterexample: none found. A task still running whose two classes some
  other tell made one counts as held by a state where it has ended. If it
  would refuse, the refusal is a conflict that only the state where it
  runs reaches.
- Cause: new, close to 3. `equation_law` says no equation of two members
  of one class refuses.
- Fix proposed: a clause of `equation_law`: an equation of two values of
  one class does not refuse.

### Layer 4: sources in the explanation

- Counterexample: none yet; the explanation is not stated.
- Cause: 6, in the explaining run. There a tell that does not raise a
  value still keeps the first teller's sources, and a read records the
  sources of what it saw, which follow the order.
- Fix proposed: in the explaining run, a tell adds its sources to a
  fact's as a set, and a read records what it asked (its threshold), the
  same in every order.
