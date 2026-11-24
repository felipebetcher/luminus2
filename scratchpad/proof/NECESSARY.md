# What is proved before the Rust

**Total: 29 statements, after a revision 6 of the engine that takes five
findings of the search. About 24 track-rounds: one round for the
revision, then 4 rounds of 6 tracks. That is 5 rounds, about 3½ hours.**
The Rust starts when the 29 are proved and the search passes.

| Layer | Statements | Track-rounds | Engine changes found here, to take first |
|---|---|---|---|
| 1, propagation | 20 | 9 | none |
| 2, the barrier | 5 (2 new) | 10 | E1 (needs your decision), E2 |
| 3, trials | 1 (new) | 1½ | none |
| 4, the explanation | 3 (new) | 4 | E3, E4, E5 |

## The rule

A statement is in the set only if its failing could still change the
engine: its parts, its steps, its rules, or what it keeps. A statement
whose failing could only change wording or premises is proved after the
Rust, or never.

`fixpoint/FINDINGS.md` and the history of `Engine.v` show which kinds of
statement found which kind of defect:

| Kind of statement | Engine changes it found | Wording only |
|---|---|---|
| one step, against a change of its input: `rises_*`, `sound_*`, `grows_*`, `covered_refl` | the tell's limit read from the store (`rises_tell`); a round that could not read its own tells, one entry per fact, a decision by its side (`covered_refl`); a block's frame over another (`sound_ret`) | a falling layer, from a state no run reaches |
| the search's check of every order, once it had the program or the invariant | two decisions of one hole (D9); groups named alike (`well_formed` on every state); sources in a run that never reads them | |
| assembly: `completeness`, `frontier`, `covered_transitive`, `run_covers`, `start_kept`, `left_by_its_step`, `ends_covered`, `wf_steps` | none | every finding |

So the set is the one-step statements of each layer. Statements over
whole runs are left to the search, and the assembly to after the Rust.
This round followed that rule and wrote one-step checks for layers 2
to 4. The search broke five of them in minutes, and each failure is an
engine change (below).

## Revision 6: what the search found this round

Each was found by a check added this round (`search/holes.ml`, "the
statements of ../necessary/"). The tally of each statement is at the end
of `sh search/holes.sh`.

- **E1. A barrier froze a class that another block then joined (layer
  2).** X1 ends three ways: answer 4, answer `next(3)`, and the fault
  `FedBack`. Block 0 reads the head of `?y = next(3)`. `stable_in` takes
  `?y` as unwritten because block 0 made it, and freezes it. Block 1
  tells `?x = next(3)` and `?x = 4` and leaves, and its keep into Root
  joins `?y`'s class through `next(3)`, a value that holds no hole.
  `barrier_stays` fails here. Its other 8 checks pass, but every one of
  them has a single block: a barrier meets another step only across
  blocks. **This needs your decision**:
  - (a) *recommended*: a block's view does not read what another block
    kept into Root. Blocks then share facts only, read after their owner
    has left (`seen`, `gone`). Each block's store is its own, and
    stability stays a per-block question.
  - (b) A freeze of a class that holds a value with no hole waits until
    every block that could keep into Root has left. This serializes
    freezes across blocks.
  - (c) Stop counting "made inside home" as unwritten, so a class read
    whole waits for every block. This is (b), applied more widely.
- **E2. A conflict or fault names what met in the order it was told
  (layers 2 and 4).** `TwoHeads` names the class's first two heads in
  store order (TH1, found by reversing every list). `Cycle` names the
  first cyclic side of the store (4, 4b). `Unequal` names its pair in
  the order told (D2, D5). Fix: name each by the order by structure, as
  `oriented` does, or read it as a set.
- **E3. Explaining, a cycle meets a conflict again at every step (layer
  4).** `refuted` skips only a failed group, and the explanation marks a
  group instead of failing it. So the same `Cycle` is listed once per
  step, and the count follows the order: 8 programs reach two ends.
  Fix: `refutation` skips a group whose view already marks the cycle's
  hole conflicting.
- **E4. The explanation reports conflicts the run gave up on (layer 4).**
  Explaining, a conflict inside an attempt is listed and the attempt goes
  on, so it becomes a root. `explains_only_refusals` fails 13 times (A3,
  6b, 6h, 6j, A4, C3b, C6, D9, D9b), and in a definition that fails for
  another reason, the least root can be such a conflict. Fix: explaining,
  an attempt fails as it does running, as a trial already does. Its
  conflict is kept and marked taken back, so `is_root` leaves it out.
- **E5. A meeting keeps the sources of the tell that came second (layer
  4).** This is cause 6 of FINDINGS.md, now shown on runs:
  `sources_commute` fails in A3, A5, S5, 7, E2, WT3 and more. The
  equation task a meeting posts carries the second teller's sources, and
  the conflict it may meet inherits them. Fix: a meeting carries the
  sources of both sides, as a set. A tell that does not raise a value
  adds its sources to the fact's.

## Layer 1, propagation: 20 statements, 9 track-rounds

**The set.** These are the one-step statements still unproved, counting
those revision 5 removed to re-prove:
- `sound_tell`, `sound_ret`: what a step reads is the state's items. A
  failure is a step that reads something outside the information (a
  size, an order), which changes the step.
- `grows_ask`, `grows_make_hole`, `grows_make_decided`, `grows_post`,
  `grows_tell`, `grows_tell_fact`, `grows_ret`, `grows_head_of`,
  `grows_decide`, `meeting_grows`, `meeting_joins`. A step of
  propagation only adds. A failure is a propagation step that takes
  something away, which must then become a decision.
- `rises_at_least`, `rises_final_value`, `rises_bound`, `rises_tell`,
  `rises_tell_fact`, `rises_head_of`. A step enabled on less
  information is enabled on more. This is the kind of statement that
  found the limit. `takes_tell`'s scan of the groups inside a frame is
  still unproved here.
- `covered_refl`. Every item a state holds is visible to the reads, so
  what is kept is what is read. It found three read defects.

**What the search covers.** The branch `search-checks` checks every
layer-1 statement on every state as a boolean. Every list reversed now
passes on every state but TH1's fault (E2).

**What it cannot.** Values deeper than its programs, which is where the
limit was. Facts: its language never tells, reads or freezes a fact, so
`TellFact`, `AtLeast`, `FinalValue` and `WholeValue` run only in proofs.
Two blocks: X1 is the only such program.

**Left out.** `closed_*`, `completeness_from_closed`,
`frontier_from_rises`, `start_kept_from_grows`,
`alike_from_the_fixed_point`, `propagation_ends_alike`,
`covered_transitive`, `run_covers`, `left_by_its_step`,
`names_are_points`, `ends_covered`, `wf_steps` and `wf_reached`. Each
assembles the set above with run bookkeeping, and every finding of this
kind so far changed premises only. `well_formed` is checked on every
state the search reaches, which is where its engine findings came from.

**Estimate.** Easy ones go two to a track-round: the four `grows` of
verbs that read nothing, and the three `rises_*_from_chains`. The tell,
`Ret`, the meeting and `covered_refl` take about two track-rounds each.

## Layer 2, the barrier: 5 statements, 10 track-rounds

**The set:**
- `barrier_stays` (`necessary/Barrier.v`, new). A barrier's decision
  reads an absence, so no step beside it may undo it. It is false today
  (E1). Its failure changes `stable_in`, the rule for when an absence may
  be read.
- `waits_on_is_enough` (`necessary/Barrier.v`, new). A task that cannot
  step stays so until a target it waits on changes. This is the Rust's
  index of readers. The model tries every task at every step, so no
  other proof relies on it. A failure changes what the index keeps.
  It passes 18,575 checks.
- `alike_steps_alike` (EngineStatements.v). No step reads a list's order.
  The search merges states by `alike`, so its evidence rests on this
  statement too. A failure changes a step, as TH1 did.
- `one_head_parts_one`, `reads_see_the_closure` (EngineStatements.v).
  The store as a union-find with one canonical member per class: the
  Rust keeps nothing else. A failure changes what the meeting takes apart
  or what the store keeps.

**What the search covers.** Every list reversed, on every state. Waits
and own steps, often: 18,575 and 1,992 checks.

**What it cannot.** Barrier decisions beside another step: 9 checks, all
from X1, because one block has none. Equal closures held by different
equations, which reversing does not reach.

**Left out.**
- `decision_waits_for_no_one`, `steps_diamond`, `every_order_ends_alike`.
  These assemble the set. The search checks 42,827 pairs of steps to meet
  again.
- A group's own step: it can come undone beside another step (11, M6, M6b,
  M6c: 18 of 1,992), and every such program still ends alike. The run
  meets again later, which is the diamond's work, not a one-step rule.
- `decision_reads_the_stable_state`, which follows from
  `alike_steps_alike`.
- `two_heads_end_alike`; the TH programs end alike.
- `head_is_the_imitation` and `settled_through_the_imitation`, which
  follow from the definition of `read` and from `reads_see_the_closure`.
- `every_order_ends`, an assumption.

**Estimate.** `alike_steps_alike` takes 3 track-rounds, porting
`rules/Respect.v`. `one_head_parts_one`, `waits_on_is_enough` and
`barrier_stays` (after E1) take 2 each. `reads_see_the_closure` takes 1.

## Layer 3, trials: 1 statement, 1½ track-rounds

**The set.** `frame_untouched` (`necessary/Trials.v`, new). Nothing of a
trial's frame outside it moves while it is open. A failure changes the
engine: the frame would have to be stopped or copied otherwise. It
passes 2,681 checks.

**Left out.**
- `trial_given_back_or_kept`: given `frame_untouched`, it is the restore
  `ended` does by construction from the copy `opened_trial` set aside.
- `trial_ends_alike`: a whole run; the search checks every order.
- `holds_to_end_kept_last`: it holds by the definition of `own_step`.

## Layer 4, the explanation: 3 statements, 4 track-rounds

**The set** (`necessary/Explanation.v`, new):
- `explains_every_refusal`: a refused run explains with a root. It
  passes 43 checks.
- `explains_only_refusals`: a run that answers explains with no root. It
  is false today (E4). A failure changes `met_conflict`'s rule while
  explaining.
- `sources_commute`: two steps in either order keep alike sources. It is
  false today (E5). A failure changes what each binding keeps, which is
  the data layout of every binding in the Rust.

**What the search covers.** Every named program, run explaining, on
every end and every pair of steps.

**What it cannot.** The drawn programs, explaining. Facts, as in layer
1. More than two blocks.

**Left out.**
- `roots_order_free` and `error_order_free`. They are over whole runs and
  fail today only through E2, E3 and E5. After the fix they are the
  search's to check, and a proof of them needs layer 1's fixed point
  restated for an explaining run, which is work for after the Rust.
- `explanation_is_the_run`, which is false as worded (W2) and holds by
  construction once sources are left out.

**Estimate.** 1 track-round for each direction of
`explanation_finds_the_conflict`, and 2 for `sources_commute`.

## Proposals for the files this session does not own

`Engine.v` (revision 6):
- E1 to E5, above.
- `group_decision s g`, the decision `decision_steps` takes for one
  group. `barrier_decision` in `necessary/Barrier.v` repeats that choice
  until `Engine.v` has it.

`EngineStatements.v`, wording only:
- W1. `alike` compares what a trial set aside (`aside`) as it stands, so
  two alike states that keep their lists in another order are not alike.
  Read a set-aside copy's lists as multisets, as the state's own.
- W2. `explanation_is_the_run` is false as worded: explaining keeps
  sources and running keeps none. Compare the two with sources left out.
- W3. `decision_waits_for_no_one`: a group's own step can come undone and
  meet the other order only later (11, M6). Close the diamond with
  `runs`, not one step each, or restrict it to a barrier's decision,
  which `barrier_stays` states.
- W4. Replace `explanation_finds_the_conflict` with its two directions,
  `necessary/Explanation.v`.
- W5. Explaining, `holds_task` reads an equation task by its two classes
  alone, so `alike` misses the sources it carries (E5). Read them as a
  set in an explaining state.

## What the set could still change in the engine

After revision 6: stability across blocks (`barrier_stays`, depending on
the option chosen for E1), the index of readers (`waits_on_is_enough`),
what the union-find keeps (`one_head_parts_one`), and what a binding
keeps for the explanation (`sources_commute`). Everything left out can
change only statements, with two exceptions the search cannot see: facts
(its language has none) and more than two blocks. A program of each kind
added to the search costs less than a proof and should come first.
