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
  `stable_in`, the rule for when an absence may be read. It holds on 77
  checks, running and explaining, X1, X6, X10 and X12 among them: a
  barrier decides while another block tells and leaves. It is proved
  (`barrier_stays_given`, `necessary/BarrierStays.v`) from two lemmas
  over what the decision reads (`reads_kept`), both open:
  `beside_keeps_reads`, that a step beside a ready barrier keeps it, a
  property of the states a run reaches, which holds on the same 77
  checks; and `decision_reads_kept`, that a barrier on a state that
  keeps it decides alike, the decision's locality.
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

## What the set rests on

Every premise a proof of the set takes that is not proved, read from the
proofs' types and their `_given` statements; `Print Assumptions` finds
each proof closed under the global context. A premise is of one of three
kinds:
- **reached**: a fact of every state or step a run reaches. Its proof
  needs an induction over runs, so it rests on the search;
- **contract**: the contract should take it, as a part of `well_formed`
  or a premise of a statement, because without it the statement is false
  (the finding is named);
- **lemma**: a fact of one state or one step, provable without a run,
  and left open.

The counts are the search's checks where the premise is tested, on one
run of `search/holes.sh`.

| Premise | Taken by | Kind | The search's check |
|---|---|---|---|
| `ends_grow` (`fixpoint/Ends.v`) | every `grows_*` proved: `Ask`, `MakeHole`, `MakeDecided`, `Post`, `Tell`, `Ret` (`grows_ret_given`), `HeadOf`, `Decide`, `TellFact`, `Attempt` | lemma | `ends_grow`, 143,500 |
| `covered_refl` (`fixpoint/Information.v`) | the same `grows_*` | contract: false as stated (`covered_refl-heads.md`); proved as `covered_refl_given` (`fixpoint/lemmas/Covering.v`), whose premise is the next row | `covered_refl`, 65,340 |
| `keeps_no_conflict` (`fixpoint/lemmas/Covering.v`): no group keeps a conflict | `covered_refl_given` | contract: `covered_refl` takes `mode_of s = Running`, and `well_formed` that a running state keeps no conflict | `keeps_no_conflict`, 65,340 |
| `wf_clash_free` (`fixpoint/Information.v`) | the same `grows_*` | lemma | `wf_clash_free`, 65,340 |
| `body_unanswered` (`fixpoint/Ret.v`): a group a task returns to has no outcome yet, or has failed | `grows_ret_given` | contract: a part of `well_formed` (`grows_ret-tell.md`) | `body_unanswered`, 9,244 |
| `chain_unfailed` (`fixpoint/lemmas/Reads.v`): nothing on the less's chain of the task's group has failed in the more | `rises_given` of `AtLeast`, `FinalValue`, `Bound`, `Tell`, `HeadOf`, `Decide`, `TellFact` | contract: `rises` takes it in place of `failed_at (state_of J) (group_of t) = false` (`rises_at_least-reads.md`) | `chain_unfailed`, 127,990 |
| `mode_of s1 = mode_of s2` | `meeting_reads_groups_given` (`fixpoint/Meeting.v`) | contract: a premise of `meeting_reads_groups` (`meeting_reads_groups-tell.md`) | none needed: it is no fact of a state, and its one use, `meeting_alike` through `same_but_tasks`, proves it |
| `beside_keeps_reads` (`necessary/BarrierStays.v`) | `barrier_stays_given` | reached | `beside_keeps_reads`, 77 |
| `decision_reads_kept` (`necessary/BarrierStays.v`) | `barrier_stays_given` | lemma: the locality of a barrier's decision (`necessary/DecisionReads.v` proves what it rests on) | its conclusion on every step beside a barrier's decision, where `beside_keeps_reads` gives its premise: `barrier_stays: still ready`, 50, and `barrier_stays and own steps: the same decision`, 2,426; explaining 27 and 155 |
| `reached_structured` (`necessary/TakesTell.v`): no two groups share a name, every parent is a group, every chain ends at Root, Root is a group and its own parent, every task is in a group | `takes_tell_stays_holds`, so `waits_on_is_enough_holds` | reached | `reached_structured`, 26,046 |
| `kinds_stay` (`necessary/TakesTell.v`): a step keeps, of every group it keeps, whether it is seen through and whose try it is | `takes_tell_stays_holds`, so `waits_on_is_enough_holds` | reached | `kinds_stay`, 174,981 |

The statements of the set with no proof yet are not in the table:
`alike_steps_alike`, which is false and being fixed in the engine
(`fixing-held-by-what-it-is-for.md`); `one_head_parts_one`, stated with
its premises as `one_head_parts_one_given` (`necessary/Classes.v`);
`frame_untouched`; `explains_every_refusal` and `explains_only_refusals`.

## What the set could still change in the engine

Stability (`barrier_stays`), the index of readers (`waits_on_is_enough`),
what the union-find keeps (`one_head_parts_one`), and which conflicts the
explanation keeps (`explains_*`). Everything left out can
change only statements, but for what the search cannot reach: values
deeper than its programs, and more than three blocks.
