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
   two classes are one is held (`holds_task`): `equation_law` says an
   equation of two values of one class does not refuse.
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

9. **Two decisions seen in one order and not another.** A decision
   that reads only its own group's view misses one a group inside has
   made, so a run faults in one order and fails an attempt in another.
   A decision reaches its group's view and every view inside it, and two
   decisions are a conflict of the innermost group whose view holds both
   (`decided_in`, Engine.v), which goes where every conflict goes
   (`met_conflict`): the attempt around it fails; at Root, which no
   attempt is around, it is the fault `Twice`. A kept layer's decision
   is told into the group around by the same rule (`kept_equation`),
   whichever side of its equality the hole is on (`decided_side`). This
   rule, of the ones that end alike, accepts the most: a frame's
   decision that rules out an attempt's guess fails the attempt, not the
   program. The search's D9 to D9d end alike in every order, D9d
   with the attempt kept before the frame decides or not.

## Open

### `completeness_from_closed` (fixpoint/Assembly.v): a task's point, by name

- Counterexample: none. The proof takes as a premise that whether a task
  is in a list can be decided; a task holds a function, so no equality
  decides it.
- Cause: new. A point a run passed is read by a task's equality.
- Fix proposed: read "a point the run passed" by the task's name, which
  is decidable and unique (`tasks_apart`). It needs two things, which the
  search measured with a check, now gone, that across all the states of a
  program one name and group hold one task:
  - every step of a task advances its name. `stays`, `reading` and an
    equation's kept tell keep it, so one name holds a task before and
    after such a step: on contract-4, 311 of the 313 programs hold some
    name for two tasks. With those three advancing it, 51 do, and every
    program still ends as before.
  - a lemma that a derivable task is fixed by its name, stated where it
    holds. The 51 that remain are of two kinds, and neither is one the
    fixed point reads: a read answered two ways in a region that fails or
    faults later (`ret 3 | ret 4` in M6, D2, D3, TH1), which `covered_by_run`
    covers by the failure and the statements exclude by `fault_free`; and
    a name used again after a barrier, by a round started again or a
    second candidate (9h, 9f, K1, H1b), where the fixed point runs from a
    start to the next barrier alone. So the lemma is: from one start, in
    one propagation, two derivable tasks of one name and group, outside a
    group failed at rest, are one task.

### `wf_steps` (fixpoint/Information.v): a step from a state no run reaches

- Counterexample: `wf_steps_fails`, fixpoint/lemmas/WellFormedCounterexamples.v.
  Two tasks of one group at the points [2;1] and [4;1] of one line: the
  state is well formed, and the first, making a hole, goes on to [4;1].
- Cause: new. `well_formed` is not kept by a step from every state it
  holds of; a run never puts two tasks on one line, one ahead, but
  nothing in `well_formed` says so.
- Fix proposed: an invariant a step keeps, and `well_formed` read from
  it. Each holder of a name, a task or a waiter, owns its point, the
  later points of its line, and every name under them; no two own a name
  in common, and no group is named in what a task owns. `wf_steps` then
  becomes "the invariant is kept", with `wf_reached` from it; the search
  checks the invariant on every state first.

### `wf_steps`, `wf_reached` (fixpoint/Information.v): an explaining run

- Counterexample: program 4 of `search/holes.sh` (a cycle, refused) run from
  a start in `Explaining` mode (the start `check` builds, with `Running`
  replaced): 71 of its 111 states are not well formed.
- Cause: new. In an explaining run a conflict outside a trial is listed
  and its group goes on (`met_conflict`), so a refuted group need not
  have failed, and `refuted_failed` does not hold. The same run reaches
  two ends from 28 of its states.
- Fix proposed: `wf_steps` and `wf_reached` of a run from a start in
  `Running` mode, which is all the fixed point reads; `wf_reached` with
  `laws L`, which `wf_steps` takes. The explaining run is layer 4's.

### Layer 4: sources in the explanation

- Counterexample: none yet; the explanation is not stated.
- Cause: 6, in the explaining run. There a tell that does not raise a
  value still keeps the first teller's sources, and a read records the
  sources of what it saw, which follow the order.
- Fix proposed: in the explaining run, a tell adds its sources to a
  fact's as a set, and a read records what it asked (its threshold), the
  same in every order.

### `covered_refl`, `covered_transitive` (fixpoint/Information.v): two decisions of one hole

- Counterexample: `covered_refl_fails` and `covered_transitive_fails`
  (fixpoint/lemmas/AssemblyCounterexamples.v). Root holds `x = y2` then
  `x = y1`, both decided by rule: its item `x = y1` is not covered. And a
  state that adds `x = y2` in an inner group's own layer covers every
  item of one that holds `x = y1` at Root, but the inner view now reads
  `x = y2`.
- Cause: 5. A decided equality is covered by the decision its view reads
  (`decision_of`, the first in the store). `wf` and `clash_free` allow two
  decisions of one hole in a view that has not failed: `clash_free`
  bounds a fact's values, not a hole's decisions. A run that is not
  explaining never holds such a view (`decided_in` fails the attempt
  around it), so the premise is missing, not the order wrong.
- Fix proposed: `clash_free` also says that outside a failed group a
  view's decisions of a hole agree: every by-rule equality of the store
  that names the hole names the same value.

### `covered_transitive` (fixpoint/Information.v): a decision that names no hole

- Counterexample: `covered_transitive_fails_where_a_decision_names_no_hole`
  (fixpoint/lemmas/AssemblyCounterexamples.v). Root holds an equality
  decided by rule between two values of different heads. `covered` reads
  it as covered by anything, so a state that holds nothing covers it, but
  it joins its two sides in the closure, so it covers their equality.
- Cause: 5. `covered` reads a decided equality by `decided_side` only, and
  where it names no hole reads `True`, though the equality is in the
  closure all the same.
- Fix proposed: where `decided_side` names no hole, `covered` reads the
  equality by the closure, as one not decided; or `wf` says every
  equality decided by rule names a hole (`decided_in` and `kept_equation`
  write only such).

### `covered_transitive` (fixpoint/Information.v): Root, and the tasks of a step

- Counterexample: none; the proof needs them.
  `covered_transitive_given` (fixpoint/lemmas/Transitive.v) proves the
  statement with the premises the two entries above propose, and with
  both states `rooted`: Root is a group and its own parent.
- Cause: 1 and new. `wf` lets Root be missing or have a parent, and then
  a chain need not end where it stops, so the chain of a group on it is
  not in it. And `below s1 s2` asks every task of `s1` covered, which a
  run's step does not give: the task that stepped is gone, so
  `run_covers` and `start_kept_from_grows` cannot use the statement.
- Fix proposed: `well_formed` says Root is a group and its own parent
  (the start holds it so, and no step moves Root). `covered_transitive`
  asks every item of `s1` but its tasks covered, and concludes for every
  item but a task, as `covered_moves` (fixpoint/lemmas/Transitive.v)
  does; a task is carried by `holds_task` where the tasks are covered
  too (`task_moves`).

### `run_covers` (Information.v), `start_kept_from_grows` (Assembly.v): what a run keeps

- Counterexample: none; the proof needs them. `run_covers_given` and
  `start_kept_from_grows_given` (fixpoint/lemmas/Runs.v) prove both from
  `grows`, `wf_steps`, and `steady_runs`: every state a run reaches from
  the start is rooted, has no clash, and its decisions agree and name a
  hole, and its layers' older entries are below the first.
- Cause: new. Covering is carried step by step (`covered_moves`), which
  needs these of every state of the run, and no statement gives them;
  `start_kept_from_grows` does not take `wf_steps`.
- Fix proposed: the parts that are invariants of a run go into
  `well_formed` (Root, a hole's decisions in a view outside a failed
  group, a decision naming a hole, older entries below the first), so
  `wf_steps` keeps them; "no clash outside a failed group" is a
  statement of its own over runs that are not explaining, beside
  `wf_steps`. `start_kept_from_grows` takes `wf_steps`.

### `propagation_ends_alike` (EngineStatements.v), `fixed_point_alike`: inside a failed group

- Counterexample: argued, from two computed runs; the proof does not
  build yet. The block's try posts two actions of stage 0: one tells a
  fact `1` then `2` (a clash, which fails the try), the other tries an
  attempt. If the attempt steps first, its frame is a group inside the
  try when the try fails; if the tells step first, the attempt never
  steps. Both runs rest, fault free, with no head, and one holds four
  groups and the other three, so they are not alike.
- Cause: 4. `covered_by_run` lets a resting run cover what lies inside a
  group it failed, but `alike` reads groups, tasks and waiters as they
  are, inside a failed group too.
- Fix proposed: `alike` reads a failed group as the top: what is inside
  a group failed in both (its groups, tasks, waiters and choices) is not
  compared, as `covered` already reads it.

### `frontier_from_rises` (Assembly.v): what completeness places by the run

- Counterexample: none; the proof route is blocked.
- Cause: 4, and new. `rises` asks every item of the information covered
  by the more, but `completeness` gives a resting state only
  `covered_by_run`: a task the run passed, or an item of a group inside
  one failed at rest, is not covered by it. Passed tasks can be dropped
  (a step reads none but its own), but items inside a failed group
  cannot without knowing the step does not read them.
- Fix proposed: `rises` asks covering of the items the step reads, its
  group's chain and what is not inside a failed group; or a lemma that
  a step's enabledness reads only its chain and the verdicts, which
  `takes_tell`'s scan of every group inside the frame now breaks.

### `covered_refl` (fixpoint/Information.v): an older entry of a fact

- Counterexample: `covered_refl_fails_where_a_layer_keeps_an_older_value`
  (fixpoint/lemmas/AssemblyCounterexamples.v). Root keeps two entries of
  one fact, the first not above the second: the second is an item, and
  `held` reads the first alone.
- Cause: 1. `told_in` puts the join in front, so a run keeps every older
  entry below the first, but `wf` does not say so; of two values of a
  lawful join, one is not below the other.
- Fix proposed: a layer keeps one entry per fact (`fact_tell_in` replaces
  it), and `wf` says so; or `wf` says every entry is below the first.

### `decision_of` (Engine.v): a decision whose value is a decided hole

- Counterexample: none proved; argued. A rule decides `y := x`, `x` a
  decided hole not yet decided. `decision_of` reads an equality by
  `is_side`, either side, so `x`'s view now reads `y` as `x`'s decision:
  `Bound x` answers `y`, which no rule of `x` told, and a later
  `Decide x := v`, `v` not `y`, meets "two decisions" and fails the
  attempt, or faults `Twice` at Root.
- Cause: new. `decision_of` names the hole of a decision by either side;
  `decided_side` names it by the side its hole is on.
- Fix proposed: `decision_of` reads a by-rule equality as a decision of
  the hole `decided_side` gives, and of no other.

### `rises_tell` (fixpoint/Tell.v): the tell's walk is cut by the store's length

- Counterexample: fixpoint/lemmas/TellAndRetCounterexamples.v,
  `rises_tell_fails`.
- Cause: new. A limit reads the information: a tell walks its value for
  the holes it names (`holes_in`) to a depth of
  `S (length (store_at s g)) * 64`, and waits where the walk is cut
  short. More information may hold the same classes by fewer equations
  (an equality is covered by the closure), so it cuts short a value the
  less information walks whole.
- The same cause, argued, not proved (each needs a reached run, so a
  concrete language):
  - `closed_tell` and `rest_is_frontier`. A block tells `x = y`,
    `y = z`, `x = z`, and `w` a value of depth 200. Every run stores two
    of the three equalities (the third finds its sides one), so the
    tell of `w` walks to 192 and waits at rest. The third is derivable
    from information without the first two, so the information holds
    three, walks to 256, and steps the tell: it is not at the frontier,
    and its next point is covered by no run.
  - `propagation_ends_alike`. How many equalities a view stores follows
    the order across groups: an inner group that tells `x = y` before
    its group around does keeps the equality in both layers, and one
    that tells it after finds it one and adds nothing. A tell in the
    inner group of a value of depth between the two limits then steps
    in one order and waits for ever in the other.
- Fix proposed: a limit of the value alone, the same in every state:
  `holes_in tell_fuel v` in `step_task` and `waits_on`. A value deeper
  than the limit then waits in every state alike.

### `sound_ret`, `grows_ret` (fixpoint/Ret.v): a block's frame over another frame

- Counterexample: fixpoint/lemmas/TellAndRetCounterexamples.v,
  `sound_ret_fails`, `grows_ret_fails`.
- Cause: 1. A block's frame is the bottom of its task's stack, and no
  frame is pushed below one, but `well_formed` does not say so.
  `step_task` waits on a return only where a block's frame stands alone,
  so a block's frame above another frame is a task's step that keeps the
  block's group (`keep`). Keeping moves every other task of the group to
  the group around: the items' state has no such task, and nothing covers
  the task moved by the task it was.
- Fix proposed: a return whose top frame is a block's waits, whatever is
  below it (`BlockOf _ :: _ => None` in `step_task`): a block answers only
  by its group's own step. It needs no part of `well_formed`.

### `ends_grow` (fixpoint/Ends.v): an older entry of a fact

- Counterexample: `ends_grow_fails_on_a_falling_layer`
  (fixpoint/lemmas/FoundationsCounterexamples.v), for every language
  that keeps its laws: the layer of the entry above ("`covered_refl`: an
  older entry of a fact"), whose groups have distinct names and which
  `step_ends` leaves as it is.
- Cause: 1, as that entry.
- Fix proposed: that entry's fix, and `ends_grow` stated over what is
  covered, which is proved:
  `ends_keep_covered : names_apart s -> covered L s j -> covered L (step_ends L s) j`
  (fixpoint/lemmas/Foundations.v). A user of `ends_grow` goes from an
  item of a state to its cover by `covered_refl`, so reflexivity is
  stated once.

### `ends_covered` (fixpoint/Information.v): a round failed, the attempt around it not

- Counterexample: `ends_covered_fails` (fixpoint/lemmas/FoundationsCounterexamples.v),
  for every language that keeps its laws, through
  `ends_covered_fails_where_a_round_failed`. The state at rest: Root, an
  attempt in it, a round in the attempt whose layer holds `x = h(x)`; the
  round has failed, the attempt has not. It is well formed, at rest and
  free of faults. The information: the same groups, the round not failed.
  The state covers every item of it (the round's by its failure), and
  `step_ends` refutes the round's cycle and fails the attempt around it
  (`met_conflict`), which the state at rest does not hold failed.
- Cause: 1. `met_conflict` fails the attempt around a group, never a
  round, so a run never holds a failed round inside an attempt that has
  not failed; `well_formed` does not say so.
- Fix proposed: a part of `well_formed`: no round has failed.
- Two more gaps in the same statement, argued, not proved:
  - The information is any state, explaining too; there `step_ends` adds
    a conflict, which no running state at rest holds. Fix: the premise
    `mode_of r = Running` (the operator's information runs, `state_of`).
  - Cause new: `cycle_in` finds the first side of the store whose search
    finds a cycle, and answers none where that side's class holds no
    hole. A search cut short counts as a cycle, so a value deeper than
    `tell_fuel` levels, told equal to another value with no hole, hides a
    cycle the same view holds: told after `x = h(y)` and before `y = x`,
    the view never fails; told after both, it fails. So a cover that holds
    such a value can miss a cycle the information has, and whether a
    group fails follows the order of the tells. Fix: `cycle_in` takes the
    first cyclic side whose class holds a hole, and a search cut short in
    a class with no hole refuses as well (a limit only refuses).

### `closed_<verb>` (each verb's file): a task the run passed, by its step

- Counterexample: none; a statement `closed` needs is missing.
- Cause: new. `closed` takes a task of the information that a run held
  and its end does not (`covered_by_run`, a point passed). The step of
  that task on the information adds a task and items, which the end must
  cover. They are what the task's own step added in the run, but only
  where the task left the run by its own step. `run_covers` covers the
  items a run's states held, not how a task left.
- Fix proposed: a statement beside `run_covers`, say `left_by_its_step`:
  a task a state of a run holds and its end does not stepped at some
  state of the run, outside a group failed at the end. It holds where a
  propagation step takes a task away only by stepping it: `keep` moves a
  group's tasks only where a block's frame stands over another frame,
  which no run reaches (the entry of `sound_ret` above), and a fault ends
  the run. With it, the verbs whose step reads nothing of the state
  (`MakeHole`, `MakeDecided`, `Require`) are closed from `run_covers`
  and `ends_covered`; the reads also need the read on the information to
  answer as it did in the run, which `rises` gives.

### `grows_tell` (fixpoint/Tell.v): an older entry of a fact

- Counterexample: `grows_tell_fails`
  (fixpoint/lemmas/TellAndRetCounterexamples.v): the falling layer of
  "`ends_grow`: an older entry of a fact", with a tell of an equation's
  run, which changes no group. Every verb's `grows` fails the same way.
- Cause: 1, as that entry.
- Fix proposed: that entry's.

### `grows_attempt`, `grows_tell_fact` (Attempt.v, TellFact.v): an older entry of a fact

- Counterexample: `grows_attempt_fails` and `grows_tell_fact_fails`
  (fixpoint/lemmas/HeadsCounterexamples.v), for every language that keeps
  its laws: the falling Root of `ends_grow_fails_on_a_falling_layer`, with
  an attempt in it, or a tell by the fact's own block of the value Root
  holds first. Neither step fails a group or touches the layer, and the
  older entry is covered neither before nor after. `grows_decide` and
  `grows_head_of` fail the same way, argued: a decision and a read by head
  change no fact.
- Cause: 1, as "`ends_grow`: an older entry of a fact".
- Fix proposed: that entry's.
