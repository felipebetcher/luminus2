# What is proved before the Rust

The Rust starts when every statement below is proved on
`explore/engine-model` and the search passes. They are the statements
still open at the tag `engine-model-contract-6`: who proves which is in
`TRACKS.md`.

| Layer | Open |
|---|---|
| 1, propagation | 37 |
| 2, the barrier | 5 |
| 3, trials | 1 |
| 4, the explanation | 2 |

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
| the search's check of every order, once it had the program or the invariant | two decisions of one hole; groups named alike (`well_formed` on every state); a block's store read by another (X1, X4); a fault named by what came first (TH1); a copy of sources taken where a thing is read (P2) | |
| assembly: `completeness`, `frontier`, `covered_transitive`, `run_covers`, `start_kept`, `left_by_its_step`, `ends_covered`, `wf_steps` | none | every finding |

So the set is the one-step statements of each layer. Statements over
whole runs are left to the search, and the assembly to after the Rust.

## Layer 1, propagation

**The set.** Every one-step statement of `fixpoint/` and `EngineLayer1.v`
with no proof at the tag:
- reads: `sound_ask`, `grows_ask`, `sound_make_hole`, `grows_make_hole`,
  `sound_make_decided`, `grows_make_decided`, `sound_post`, `grows_post`,
  `sound_require`, `sound_at_least`, `rises_at_least`,
  `sound_final_value`, `rises_final_value`, `sound_bound`,
  `rises_bound`, and `ends_read_groups` (`fixpoint/Ends.v`), which the
  `sound_*` of every verb rest on;
- tell: `sound_tell`, `grows_tell`, `rises_tell`, `sound_ret`,
  `grows_ret`, `meeting_grows`, `meeting_joins`,
  `meeting_reads_groups`;
- heads: `sound_head_of`, `grows_head_of`, `rises_head_of`,
  `sound_decide`, `grows_decide`, `rises_decide`, `sound_tell_fact`,
  `grows_tell_fact`, `rises_tell_fact`, `sound_attempt`,
  `grows_attempt`, `covered_refl`;
- barrier: `frozen_stays` (`EngineLayer1.v`).

The lemmas the `sound_*` proofs stood on, which revision 6 broke, are in
the README ("What revision 6 left to re-prove").

What each guards:
- `sound_*`: what a step reads is the state's items. A failure is a step
  that reads something outside the information (a size, an order), which
  changes the step.
- `grows_*`, `meeting_grows`, `meeting_joins`: a step of propagation only
  adds. A failure is a propagation step that takes something away, which
  must then become a decision.
- `rises_*`: a step enabled on less information
  is enabled on more. This is the kind of statement that found the limit.
- `covered_refl`: every item a state holds is visible to the reads, so
  what is kept is what is read. It found three read defects.
- `frozen_stays`: a freeze its group no longer reads is a fault the state
  holds, so no step goes on past a frozen value moved.

**What the search covers.** `search/Checks.v` checks every layer-1
statement on every state, step and run the search reaches, as a boolean
of its premises and conclusion. With the fact programs (F, X, P) it runs
`TellFact`, `AtLeast`, `FinalValue` and `WholeValue` too. Each holds on
everything it runs on.

**What it cannot.** Values deeper than its programs, which is where the
limit was. More than three blocks.

**Left out.** `closed_*`, `completeness_from_closed`,
`frontier_from_rises`, `start_kept_from_grows`,
`alike_from_the_fixed_point`, `propagation_ends_alike`,
`covered_transitive`, `run_covers`, `left_by_its_step`,
`names_are_points`, `ends_covered`, `wf_steps` and `wf_reached`. Each
assembles the set above with run bookkeeping, and every finding of this
kind so far changed premises only. `well_formed` is checked on every
state the search reaches, which is where its engine findings came from.

## Layer 2, the barrier

**The set:**
- `barrier_stays` (`necessary/Barrier.v`). A barrier's decision reads an
  absence, so no step beside it may undo it. Its failure changes
  `stable_in`, the rule for when an absence may be read. It is proved
  (`barrier_stays_given`, `necessary/BarrierStays.v`) from two lemmas
  over what the decision reads (`reads_kept`), which rest on the search:
  - `beside_keeps_reads`: a step beside a ready barrier keeps what its
    decision reads. It holds on 584 checks, every step beside a barrier's
    decision whose state has no fault and holds the barrier unfailed,
    running and explaining.
  - `decision_reads_kept`: a ready barrier on a state that keeps what its
    decision read decides alike inside it. It holds on 17,058 checks:
    each barrier's decision against every state its program reaches,
    running and explaining, that keeps what it read. Whether a task can
    step reads its view alone (`step_reads_its_view`,
    `necessary/DecisionReads.v`) is the part of it every verb meets.
  - Their proofs would need three invariants of the states a run
    reaches, which `well_formed` does not hold: no task runs in Root, no
    group of another block lies inside a group's frame, and a block that
    has left holds no group. Each holds on 30,284 states, running and
    explaining.

  The programs that reach these: X1, X6, X10 and X12, a barrier deciding
  while another block tells and leaves; B1, three blocks each with a
  barrier; B2, a barrier beside a read of another block's fact that
  waits until that block leaves; B3, a trial open in a block's frame
  while another block's barrier decides; B4, a cycle refused at another
  block's step's end; B5, a read of another block's fact that met a
  conflict. `barrier_stays` itself holds on 515 checks still ready and
  3,862 deciding alike running, 69 and 202 explaining (the second with
  a group's own steps). Each of the new checks fails when broken on
  purpose (`BREAK`, `search/README.md`).
- `waits_on_is_enough` (`necessary/Barrier.v`). A task that cannot step
  stays so until a target it waits on changes. This is the Rust's index
  of readers. The model tries every task at every step, so no other
  proof relies on it. A failure changes what the index keeps. It holds
  on 19,212 checks.
- `alike_steps_alike` (EngineStatements.v). No step reads a list's order.
  The search merges states by `alike`, so its evidence rests on this
  statement too. A failure changes a step, as TH1 did. It holds on
  23,420 checks, every list reversed.
- `one_head_parts_one`, `reads_see_the_closure` (EngineStatements.v).
  The store as a union-find with one canonical member per class: the
  Rust keeps nothing else. A failure changes what the meeting takes apart
  or what the store keeps.

**What it cannot.** Equal closures held by different equations, which
reversing does not reach.

**Left out.**
- `decision_waits_for_no_one`, `steps_diamond`, `every_order_ends_alike`.
  These assemble the set. The search checks 44,190 pairs of steps to meet
  again.
- A group's own step: it can come undone beside another step (11, M6,
  M6b, M6c: 18 of 2,206), and every such program still ends alike. The
  run meets again later, which is the diamond's work, not a one-step
  rule.
- `decision_reads_the_stable_state`, which follows from
  `alike_steps_alike`.
- `two_heads_end_alike`; the TH programs end alike.
- `head_is_the_imitation` and `settled_through_the_imitation`, which
  follow from the definition of `read` and from `reads_see_the_closure`.
- `every_order_ends`, an assumption.

## Layer 3, trials

**The set.** `frame_untouched` (`necessary/Trials.v`). Nothing of a
trial's frame outside it moves while it is open. A failure changes the
engine: the frame would have to be stopped or copied otherwise. It holds
on 2,688 checks.

**Left out.**
- `trial_given_back_or_kept`: given `frame_untouched`, it is the restore
  `ended` does by construction from the copy `opened_trial` set aside.
- `trial_ends_alike`: a whole run; the search checks every order.
- `holds_to_end_kept_last`: it holds by the definition of `own_step`.

## Layer 4, the explanation

**The set** (`necessary/Explanation.v`):
- `explains_every_refusal`: a run the engine refuses (`TakenBack`)
  explains with a root. A block that answers the engine's refusal meets
  `GivenUp`, so a refused run meets a conflict. The explanation takes
  one order, and a conflict rests only on those met before it, read from
  what it carried when met, so its first conflict is a root.
- `explains_only_refusals`: a run that answers explains with no root,
  where each block that opens its try answers what the try comes to
  (`blocks_give_their_try`): a block that catches its try's refusal
  answers in the run while the explanation keeps the try's conflict. A
  failure changes which conflicts the explanation keeps (`explained`).
  It holds on 107 checks.
**What the search covers.** Every named program, run explaining, on its
one end; P2 to P6 and EX1 tell and read from places of their own.

**What it cannot.** The drawn programs, explaining. More than three
blocks.

**Left out.**
- `roots_order_free` and `error_order_free`: the explanation takes one
  order (`explaining_step`), so a program has one explaining run.
- `sources_commute`: two steps of tasks in either order keep alike
  sources. An explaining state steps to one state at most
  (`explaining_steps_one`, `necessary/ExplainingSteps.v`), so at most one
  of the two orders is on the run, no copy of sources can follow the
  order, and its failing changes no step. The search still
  checks it on every pair of task steps, explaining.
- `explanation_is_the_run`, worded up to the sources the explanation
  keeps beside the run.

## What the set could still change in the engine

Stability (`barrier_stays`), the index of readers (`waits_on_is_enough`),
what the union-find keeps (`one_head_parts_one`), and which conflicts the
explanation keeps (`explains_*`). Everything left out can
change only statements, but for what the search cannot reach: values
deeper than its programs, and more than three blocks.
