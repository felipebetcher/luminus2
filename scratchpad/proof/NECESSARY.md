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

## The set and its checks

This table is the set: one row a statement, with its track and the
checks of the search (`search/holes.sh`) that test it on what the search
reaches, or `none:` and why it has none. A whole run of the search fails
where a check this table names does not exist or met its premises
nowhere: a statement goes to a track only once the search has failed to
break it, and a document cannot say that for a machine.

| Statement | Track | Checked by |
|---|---|---|
| `sound_ask` | reads | `local Ask` |
| `grows_ask` | reads | `grows Ask` |
| `sound_make_hole` | reads | `local MakeHole` |
| `grows_make_hole` | reads | `grows MakeHole` |
| `sound_make_decided` | reads | `local MakeDecided` |
| `grows_make_decided` | reads | `grows MakeDecided` |
| `sound_post` | reads | `local Post` |
| `grows_post` | reads | `grows Post` |
| `sound_require` | reads | `local Require` |
| `sound_at_least` | reads | `local AtLeast` |
| `rises_at_least` | reads | `rises AtLeast` |
| `sound_final_value` | reads | `local FinalValue` |
| `rises_final_value` | reads | `rises FinalValue` |
| `sound_bound` | reads | `local Bound` |
| `rises_bound` | reads | `rises Bound` |
| `ends_read_groups` | reads | `ends_read_groups` |
| `sound_tell` | tell | `local Tell` |
| `grows_tell` | tell | `grows Tell` |
| `rises_tell` | tell | `rises Tell` |
| `sound_ret` | tell | `local Ret` |
| `grows_ret` | tell | `grows Ret` |
| `meeting_grows` | tell | `meeting_grows` |
| `meeting_joins` | tell | `meeting_joins` |
| `meeting_reads_groups` | tell | `meeting_reads_groups` |
| `sound_head_of` | heads | `local HeadOf` |
| `grows_head_of` | heads | `grows HeadOf` |
| `rises_head_of` | heads | `rises HeadOf` |
| `sound_decide` | heads | `local Decide` |
| `grows_decide` | heads | `grows Decide` |
| `rises_decide` | heads | `rises Decide` |
| `sound_tell_fact` | heads | `local TellFact` |
| `grows_tell_fact` | heads | `grows TellFact` |
| `rises_tell_fact` | heads | `rises TellFact` |
| `sound_attempt` | heads | `local Attempt` |
| `grows_attempt` | heads | `grows Attempt` |
| `covered_refl` | heads | `covered_refl` |
| `frozen_stays` | barrier | `frozen_stays` |
| `barrier_stays` | barrier | `barrier_stays: still ready`, `barrier_stays and own steps: the same decision`, `beside_keeps_reads`, `block_still_beside_barrier` |
| `waits_on_is_enough` | waits | `waits_on_is_enough` |
| `reads_see_the_closure` | waits | `reads_see_the_closure (every list reversed)` |
| `alike_steps_alike` | order | `alike_steps_alike (every list reversed)` |
| `one_head_parts_one` | classes | `one_head_parts_one` |
| `frame_untouched` | classes | `frame_untouched` |
| `explains_every_refusal` | explanation | `explains_every_refusal` |
| `explains_only_refusals` | explanation | `explains_only_refusals` |

## What the set rests on

Every premise a proof of a statement of the table above takes that is
not proved, read from the proofs' types and their `_given` statements; `Print Assumptions` finds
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
run of `search/holes.sh`; those of `alike_steps_alike`'s cases on one run
of every named program with `PAIRS=1`, each a pair of reached states and
a step of the first.

| Premise | Taken by | Kind | The search's check |
|---|---|---|---|
| `mode_of s = Running` | `covered_running` (`fixpoint/lemmas/KeepsNone.v`), the form `covered_refl` is proved in, over `covered_refl_given` (`fixpoint/lemmas/Covering.v`) | contract: a premise of `covered_refl`, false without it (`covered_refl-heads.md`) | `covered_refl`, 65,135, on running states |
| `body_unanswered` (`fixpoint/Ret.v`): a group a task returns to has no outcome yet, or has failed | `grows_ret_given`, the form `grows_ret` is proved in | contract: a part of `well_formed` (`grows_ret-tell.md`) | `body_unanswered`, 9,169 |
| `chain_unfailed` (`fixpoint/lemmas/Reads.v`): nothing on the less's chain of the task's group has failed in the more | `rises_given` of `AtLeast`, `FinalValue`, `Bound`, `Tell`, `HeadOf`, `Decide`, `TellFact` | contract: `rises` takes it in place of `failed_at (state_of J) (group_of t) = false` (`rises_at_least-reads.md`) | `chain_unfailed`, 127,459 |
| `mode_of s1 = mode_of s2` | `meeting_reads_groups_given` (`fixpoint/Meeting.v`) | contract: a premise of `meeting_reads_groups` (`meeting_reads_groups-tell.md`) | none needed: it is no fact of a state, and its one use, `meeting_alike` through `same_but_tasks`, proves it |
| `beside_keeps_reads` (`necessary/BarrierStays.v`) | `barrier_stays_given` | reached; proved (`beside_keeps_reads_given`) from `block_still_beside_barrier`, checked on 523 barrier decisions, and `another_block_keeps_reads` | `beside_keeps_reads`, 686: every step beside a barrier's decision whose state has no fault and holds the barrier unfailed, running and explaining |
| `decision_reads_kept` (`necessary/BarrierStays.v`) | `barrier_stays_given` | lemma: the locality of a barrier's decision (`necessary/DecisionReads.v` proves what every verb meets of it); its proof would rest on three facts of reached states, each checked on 30,851 states, running and explaining: `no task in Root`, `no other block's group inside a frame`, `a block that has left holds no group` | `decision_reads_kept`, 17,934: each barrier's decision against every state its program reaches, running and explaining, that keeps what it read |
| `reached_structured` (`necessary/TakesTell.v`): no two groups share a name, every parent is a group, every chain ends at Root, Root is a group and its own parent, every task is in a group | `takes_tell_stays_holds`, so `waits_on_is_enough_holds` | reached | `reached_structured`, 25,841 |
| `kinds_stay` (`necessary/TakesTell.v`): a step keeps, of every group it keeps, whether it is seen through and whose try it is | `takes_tell_stays_holds`, so `waits_on_is_enough_holds` | reached | `kinds_stay`, 173,552 |
| `explaining_keeps_a_root` (`necessary/Explanation.v`): an explaining run keeps a conflict that rests on no other, or keeps none and no block is refused `TakenBack` | `explains_every_refusal_given` | reached: of the explaining run alone (Layer 4, below) | `explaining_keeps_a_root`, 3,034 |
| `quiet_explanation_is_the_run` (`necessary/Explanation.v`): an explaining end that kept no conflict has the verdicts of every running end | `explains_every_refusal_given` | reached: it rests on `every_order_ends_alike` and `explanation_is_the_run` | `quiet_explanation_is_the_run`, 116 |
| `reached_met` (`necessary/Classes.v`): every view of every state a run reaches is met, its values of one head having their parts in one class, where the view has not failed and the class met no conflict and holds one head over one number of parts; and every pair a meeting posted has its parts in one class | `one_head_parts_one_given_holds` | reached: its case for the tell is proved (`equated_meets`); that every other step keeps it rests on the search | `reached_met`, 117,520: every state, running and explaining, equation tasks running or not |
| `a_conflict_explained_is_a_refusal` (`necessary/Explanation.v`): where an explaining end kept a conflict, every running end refuses a block `TakenBack` | `explains_only_refusals_given` | reached: the same | `a_conflict_explained_is_a_refusal`, 29 |
| `alike_steps_alike_by_given is_ret` (`necessary/AlikeAssembly.v`): a step of `Ret` of one of two alike reached states is matched by a run of the other | `alike_steps_alike_from_cases`, so `alike_steps_alike_given` | lemma; false on WT3, where the search's language breaks `equation_law` (`equation_law-search.md`) | `alike_steps_alike (pairs of states reached) Ret`, 190,867, 324 broken (WT3) |
| the same, of `Tell` | the same | lemma | `... Tell`, 101,958 |
| the same, of `MakeHole` | the same | lemma | `... MakeHole`, 20,080 |
| the same, of `HeadOf` | the same | lemma | `... HeadOf`, 9,509 |
| the same, of `Ask` | the same | proved of a task in no equation's run (`alike_steps_alike_ask_given_holds`, `necessary/AlikeTaskSteps.v`) but where its question assumes something of itself and opens a round (`alike_steps_alike_round`), a lemma: it needs `alike_after` for a group opened fresh, and the round's kind holds its start task's `depends`, which `alike` reads as a set; false of a state no run reaches (`alike_steps_alike_ask-waits.md`) | `... Ask`, 5,890 |
| the same, of `Post` | the same | lemma | `... Post`, 2,616 |
| the same, of `TellFact` | the same | lemma | `... TellFact`, 1,722 |
| the same, of `Require` | the same | lemma | `... Require`, 1,602 |
| the same, of `MakeDecided` | the same | lemma | `... MakeDecided`, 1,440 |
| the same, of `AtLeast` | the same | proved of a task in no equation's run (`alike_steps_alike_read`, `necessary/AlikeTaskSteps.v`); in an equation's run, a lemma | `... AtLeast`, 1,350 |
| the same, of `Attempt` | the same | proved (`alike_steps_alike_attempt_assembled`, `necessary/AlikeHeadSteps.v`) from `wf_reached`, `alike_faults_alike` and `running_sources_none` | `... Attempt`, 448 |
| `wf_reached` (`fixpoint/Information.v`): every running reached state is well formed | `alike_steps_alike_attempt_assembled`, and the `wf` of both states that `alike_steps_alike_by_given` of AlikeSteps.v takes | reached | `wf_reached`, 78,355 |
| `running_sources_none` (`necessary/AlikeHeadSteps.v`): a running reached state's tasks keep no sources | `alike_steps_alike_attempt_assembled` | reached | `running_sources_none`, 39,048 |
| the same, of `Decide` | the same | lemma | `... Decide`, 360 |
| the same, of `Bound` | the same | proved of a task in no equation's run (`alike_steps_alike_read`, `necessary/AlikeTaskSteps.v`); in an equation's run, a lemma | `... Bound`, 270 |
| the same, of `FinalValue` | the same | proved of a task in no equation's run (`alike_steps_alike_read`, `necessary/AlikeTaskSteps.v`); in an equation's run, a lemma | `... FinalValue`, 270 |
| `alike_steps_alike_own_step` (`necessary/AlikeAssembly.v`): a group's own step | the same | lemma; false on E2: an attempt keeps in one state and must first run an equation of its own in the other (`alike_steps_alike-kept-marks.md`) | `... a group's own step`, 946,126, 48 broken (E2) |
| `alike_steps_alike_barrier_step` (`necessary/AlikeAssembly.v`): a state alike to one whose barrier decides runs to a state alike to the decision's end | `alike_steps_alike_from_cases` | lemma, of the size of the old machine's diamond proofs: `alike` through every branch of `barrier_step` and through the end of the step, after the equation tasks the other state has still to run | `alike_steps_alike (every list reversed) the barrier's step`, 549; with `PAIRS=1`, `alike_steps_alike (pairs of states reached) the barrier's step`, 106; both break 4 on TB1, a copy a trial set aside compared in order (`alike_steps_alike-aside-classes.md`) |
| `alike_faults_alike` (`necessary/AlikeAssembly.v`): two alike reached states hold the same fault, or none | `alike_steps_alike_fault_holds`, the fault's case of `alike_steps_alike_from_cases`; `fault_free_alike`, the `fault_free s2` the tell track's cases take | lemma: `fault_now` reads what `alike` does not compare, the freezes of a failed group, an equation's run partway at a `HeadOf`, and a settled value at a fuel of every layer's equations (`necessary/AlikeAssembly.v`) | `alike states fault alike (pairs of states reached)`, 1,073,342; the fault's case, `... the fault`, 10,962 |
| `frame_untouched` (`necessary/Trials.v`), a statement of the set with no proof: a trial's own step moves nothing of its frame outside it | itself | reached: its proof needs a run invariant (an open trial's frame directly holds nothing but the trial) and a footprint lemma for every step, at the scale of the diamond | `frame_untouched`, 3,358 |

A statement with no proof yet adds the premises of its proof when it
lands: `alike_steps_alike`; `one_head_parts_one`, stated with its
premises as `one_head_parts_one_given` (`necessary/Classes.v`);
`frame_untouched`; `explains_every_refusal` and `explains_only_refusals`.

## Layer 1, propagation

**The set.** Every one-step statement of `fixpoint/` and `EngineLayer1.v`
with no proof at the tag `engine-model-contract-6`: the rows of the
tracks reads, tell and heads, and `frozen_stays`, below ("The set and
its checks").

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
  over what the decision reads (`reads_kept`), `beside_keeps_reads` and
  `decision_reads_kept`, which rest on the search ("What the set rests
  on", above). `beside_keeps_reads` is proved (`beside_keeps_reads_given`)
  from two lemmas, both open: `block_still_beside_barrier`, that nothing
  of the barrier's block steps beside it, and `another_block_keeps_reads`,
  that a step of another block keeps what the decision reads.
  `barrier_stays` holds itself on 603 checks still ready and 4,146
  deciding alike, running, and 83 and 253 explaining (the second
  with a group's own steps). The programs that reach a barrier beside
  other blocks' work: X1, X6, X10, X12 and BS1 to BS3, a barrier deciding
  while another block tells and leaves; B1, three blocks each with a
  barrier; B2, a barrier beside a read of another block's fact that waits
  until that block leaves; B3, a trial open in a block's frame while
  another block's barrier decides; B4, a cycle refused at another block's
  step's end; B5, a read of another block's fact that met a conflict.
  Each check of `decision_reads_kept` and of the three facts under it
  fails when broken on purpose (`BREAK`, `search/README.md`).
- `waits_on_is_enough` (`necessary/Barrier.v`). A task that cannot step
  stays so until a target it waits on changes. This is the Rust's index
  of readers. The model tries every task at every step, so no other
  proof relies on it. A failure changes what the index keeps. It holds
  on 19,212 checks.
- `alike_steps_alike` (EngineStatements.v). What `alike` takes as one,
  every step treats as one: a step of one state is matched by a run of
  the other, running. The search merges states by `alike`, so its
  evidence rests on this statement too. A failure changes a step, as TH1
  and A7 did. Every list reversed, it holds on every state; on pairs of
  reached states (`PAIRS=1`) it holds on A5, A7 and TH1, and on E2 at
  every kind of step but a group's own
  (`fixpoint/findings/alike_steps_alike-kept-marks.md`); on WT3 a step of
  `Ret` breaks it, where the search's language breaks `equation_law`
  (`fixpoint/findings/equation_law-search.md`). It is proved from its cases, of two
  states each reached (`alike_steps_alike_from_cases`,
  `necessary/AlikeAssembly.v`): a step of a task by its verb, a group's
  own step, the barrier's step and the fault.
- `one_head_parts_one`, `reads_see_the_closure` (EngineStatements.v).
  The store as a union-find with one canonical member per class: the
  Rust keeps nothing else. A failure changes what the meeting takes apart
  or what the store keeps. `one_head_parts_one` takes three premises
  (`one_head_parts_one_given`, `necessary/Classes.v`: the view has not
  failed, the class met no conflict, its values with a head have one head
  over one number of parts). It is proved from `reached_met`, open: every
  view of every state a run reaches is met, its values of one head having
  their parts in one class, and so is every pair a meeting posted. It
  holds on 117,520 checks, every state of the search, equation tasks
  running or not. Its case for the tell, `equated_meets`, is proved: the
  meeting keeps every view met, and `meeting_depth` lets every meeting it
  leads to run. What is left is that every other step keeps it.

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
trial's frame outside it moves by the trial's own steps while it is
open (`trials_step`). A failure changes the engine: the frame would have
to be stopped or copied otherwise. What is told around the frame reaches
it as it reaches any group (FU2), and a barrier further out may open a
trial around the whole frame (FU1); neither is the trial's step. Its
proof needs a run invariant (while a trial is open its frame directly
holds nothing but the trial) and a footprint lemma for every step, so it
rests on the search (the table of what the set rests on, above).

**Left out.**
- `trial_given_back_or_kept`: given `frame_untouched`, it is the restore
  `ended` does by construction from the copy `opened_trial` set aside,
  the frame keeping what was told around it while the trial was open.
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

Both are proved (`explains_every_refusal_given`,
`explains_only_refusals_given`, `necessary/Explanation.v`) from three
premises over whole runs, in the table of what the set rests on, above.

`explaining_keeps_a_root` is of the explaining run alone, and that run
takes one step at a time (`explaining_steps_one`). Its proof is an
induction over that run, and each step must keep two things:
- every conflict kept, carried by `cleared`, `keep`, `ended` and
  `leave` to the group around or to `conflicts`. `kept` reads a group by
  `find_group`, and the group around must exist, so this needs on every
  explaining state what `reached_structured` says, itself a premise
  resting on the search;
- that no source names a conflict (`AfterConflict`) before one is kept,
  through every task, waiter, layer and saved frame. That is a
  case of every step function, `equate`'s mutual fixpoint among them.

What is proved there is that a conflict kept that rests on no other is a
root (`roots_of_rooted`).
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
