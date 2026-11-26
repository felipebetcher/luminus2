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
| the search's check of every order, once it had the program or the invariant | two decisions of one hole; groups named alike (`well_formed` on every state); a block's store read by another (`blocks/head_not_taken_apart_beside_block`, `blocks/action_runs_in_each_block`); a copy of sources taken where a thing is read (`sources/fact_from_two_places`) | |
| assembly: `completeness`, `frontier`, `covered_transitive`, `run_covers`, `start_kept`, `left_by_its_step`, `ends_covered`, `wf_steps` | none | every finding |
| what an end answers, of a step or a run's end: `refusal_reaches_its_work`, `refused_exactly_where_its_work_refused`, `root_holds_values_alone`, `root_moves_only_by_an_answer`, `roots_stand_in_its_work` | an action's refusal dropped; a block refused gave Root its facts; a block's error stood at another block's places (`fixpoint/FINDINGS.md`, causes 38 and 39) | |

So the set is the one-step statements of each layer, and the statements
of what an end answers (layer 5, below), which every statement of the
other layers takes for granted: that all orders end alike says nothing of
whether the end is the right one. Statements over whole runs are left to
the search, and the assembly to after the Rust.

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
| `closed_at_barrier` | reads | `closed AtBarrier` |
| `rises_at_barrier` | reads | `rises AtBarrier` |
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
| `refusal_reaches_its_work` | answers | `refusal_reaches_its_work` |
| `refused_exactly_where_its_work_refused` | answers | `refused_exactly_where_its_work_refused` |
| `answers_its_run` | answers | `answers_its_run` |
| `root_holds_values_alone` | answers | `root_holds_values_alone` |
| `root_moves_only_by_an_answer` | answers | `root_moves_only_by_an_answer` |
| `stuck_wakes_never` | answers | `stuck_wakes_never` |
| `undecided_only_on_each_other` | answers | `undecided_only_on_each_other` |
| `roots_stand_in_its_work` | answers | `roots_stand_in_its_work` |

## What the set rests on

Every statement of the table above is proved by its own name
(`<statement>_holds`) but `frame_untouched` and the statements of layer
5 other than `refusal_reaches_its_work`, which rest on the search
below. The premises those proofs take that are not proved are read from
the proofs' types; `Print Assumptions` finds each proof closed under the
global context. A premise is of one of two kinds:
- **reached**: a fact of every state or step a run reaches. Its proof
  needs an induction over runs, so it rests on the search;
- **lemma**: a fact of one state or one step, provable without a run,
  and left open.

The counts are the search's checks where the premise is tested, on one
run of `search/holes.sh`; those of `alike_steps_alike`'s cases on one run
of every named program with `PAIRS=1`, each a pair of reached states and
a step of the first.

| Premise | Taken by | Kind | The search's check |
|---|---|---|---|
| `beside_keeps_reads` (`necessary/BarrierStays.v`) | `barrier_stays_holds` | reached; proved (`beside_keeps_reads_given`) from `block_still_beside_barrier`, checked on 523 barrier decisions, and `another_block_keeps_reads` | `beside_keeps_reads`, 686: every step beside a barrier's decision whose state has no fault and holds the barrier unfailed, running and explaining |
| `decision_reads_kept` (`necessary/BarrierStays.v`) | `barrier_stays_holds` | lemma: the locality of a barrier's decision (`necessary/DecisionReads.v` proves what every verb meets of it); its proof would rest on three facts of reached states, each checked on 30,851 states, running and explaining: `no task in Root`, `no other block's group inside a frame`, `a block that has left holds no group` | `decision_reads_kept`, 17,934: each barrier's decision against every state its program reaches, running and explaining, that keeps what it read |
| `reached_structured` (`necessary/TakesTell.v`): no two groups share a name, every parent is a group, every chain ends at Root, Root is a group and its own parent, every task is in a group | `takes_tell_stays_holds`, so `waits_on_is_enough_holds` | reached | `reached_structured`, 46,919 |
| `kinds_stay` (`necessary/TakesTell.v`): a step keeps, of every group it keeps, whether it is seen through and whose try it is | `takes_tell_stays_holds`, so `waits_on_is_enough_holds` | reached | `kinds_stay`, 349,341 |
| `explaining_keeps_a_root` (`necessary/Explanation.v`): of each block, an explaining run keeps a conflict that rests on no other and the block is not answered, or keeps none and the block is not refused `TakenBack` | `explains_every_refusal_holds`, `explains_only_refusals_holds` | reached: of the explaining run alone (Layer 4, below) | `explaining_keeps_a_root`, 4,333 |
| `refused_where_the_run_is` (`necessary/Explanation.v`): a block every running end refuses `TakenBack`, the explanation refuses | `explains_every_refusal_holds` | reached: it rests on `every_order_ends_alike` and `explanation_is_the_run` | `refused_where_the_run_is`, 217 |
| `reached_met` (`necessary/Classes.v`): every view of every state a run reaches is met, its values of one head having their parts in one class, where the view has not failed and the class met no conflict and holds one head over one number of parts; and every pair a meeting posted has its parts in one class | `one_head_parts_one_holds` | reached: its case for the tell is proved (`equated_meets`); that every other step keeps it rests on the search | `reached_met`, 131,561: every state, running and explaining, equation tasks running or not |
| `answers_where_the_run_does` (`necessary/Explanation.v`): a block a running end answers, the explanation answers | `explains_only_refusals_holds` | reached: the same | `answers_where_the_run_does`, 189 |
| `alike_steps_alike_by_given is_ret` (`necessary/AlikeAssembly.v`): a step of `Ret` of one of two alike reached states is matched by a run of the other | `alike_steps_alike_holds` | lemma | `alike_steps_alike (pairs of states reached) Ret`, 110,864 |
| the same, of `Tell` | the same | lemma | `... Tell`, 50,526 |
| the same, of `MakeHole` | the same | lemma | `... MakeHole`, 10,574 |
| the same, of `HeadOf` | the same | lemma | `... HeadOf`, 5,895 |
| the same, of `Ask` | the same | proved of a task in no equation's run (`alike_steps_alike_ask_given_holds`, `necessary/AlikeTaskSteps.v`) but where its question assumes something of itself and opens a round (`alike_steps_alike_round`), a lemma: it needs `alike_after` for a group opened fresh, and the round's kind holds its start task's `depends`, which `alike` reads as a set; false of a state no run reaches (`alike_steps_alike_ask-waits.md`) | `... Ask`, 8,287 |
| the same, of `Post` | the same | lemma | `... Post`, 380 |
| the same, of `TellFact` | the same | lemma | `... TellFact`, 1,764 |
| the same, of `Require` | the same | lemma | `... Require`, 1,602 |
| the same, of `MakeDecided` | the same | lemma | `... MakeDecided`, 1,440 |
| the same, of `AtLeast` | the same | proved of a task in no equation's run (`alike_steps_alike_read`, `necessary/AlikeTaskSteps.v`); in an equation's run, a lemma | `... AtLeast`, 1,350 |
| the same, of `Attempt` | the same | proved (`alike_steps_alike_attempt_assembled`, `necessary/AlikeHeadSteps.v`) from `wf_reached`, `alike_faults_alike` and `running_sources_none` | `... Attempt`, 384 |
| `wf_reached` (`fixpoint/Information.v`): every running reached state is well formed | `alike_steps_alike_attempt_assembled`, and the `wf` of both states that `alike_steps_alike_by_given` of AlikeSteps.v takes | reached | `wf_reached`, 86,272 |
| `running_sources_none` (`necessary/AlikeHeadSteps.v`): a running reached state's tasks keep no sources | `alike_steps_alike_attempt_assembled` | reached | `running_sources_none`, 46,919 |
| the same, of `Decide` | the same | lemma | `... Decide`, 360 |
| the same, of `Bound` | the same | proved of a task in no equation's run (`alike_steps_alike_read`, `necessary/AlikeTaskSteps.v`); in an equation's run, a lemma | `... Bound`, 270 |
| the same, of `FinalValue` | the same | proved of a task in no equation's run (`alike_steps_alike_read`, `necessary/AlikeTaskSteps.v`); in an equation's run, a lemma | `... FinalValue`, 270 |
| `alike_steps_alike_by_given is_at_barrier` (`necessary/AlikeAssembly.v`): a read of a freeze (`SettledValue`, `WholeValue`) | `alike_steps_alike_holds` | lemma: the read reads the freeze of its chain (`frozen_read`), which `alike` compares group by group | `alike_steps_alike (pairs of states reached) AtBarrier`, with `PAIRS=1`; on every state, `alike_steps_alike (every list reversed)` |
| `alike_steps_alike_own_step` (`necessary/AlikeAssembly.v`): a group's own step | the same | lemma | `... a group's own step`, 952,508 |
| `alike_steps_alike_barrier_step` (`necessary/AlikeAssembly.v`): a state alike to one whose barrier decides runs to a state alike to the decision's end | `alike_steps_alike_holds` | lemma, of the size of the old machine's diamond proofs: `alike` through every branch of `barrier_step` and through the end of the step, after the equation tasks the other state has still to run | `alike_steps_alike (every list reversed) the barrier's step`, 551; with `PAIRS=1`, `alike_steps_alike (pairs of states reached) the barrier's step` holds on every pair of the programs with trials (those of `trials/` and `choices/`), 8 of them on `trials/trial_given_back_after_action` |
| `alike_faults_alike` (`necessary/AlikeAssembly.v`): two alike reached states hold the same fault, or none | `alike_steps_alike_fault_holds`, the fault's case of `alike_steps_alike_holds`; `fault_free_alike`, the `fault_free s2` the tell track's cases take | lemma: `fault_now` reads what `alike` does not compare, the freezes of a failed group, an equation's run partway at a `HeadOf`, and a settled value at a fuel of every layer's equations (`necessary/AlikeAssembly.v`) | `alike states fault alike (pairs of states reached)`, 1,011,078; the fault's case, `... the fault`, 7,722 |
| `frame_untouched` (`necessary/Trials.v`), a statement of the set with no proof: a trial's own step moves nothing of its frame outside it | itself | reached: its proof needs a run invariant (an open trial's frame directly holds nothing but the trial) and a footprint lemma for every step, at the scale of the diamond | `frame_untouched`, 3,358 |

| `refused_exactly_where_its_work_refused` (`necessary/Answers.v`), a statement of the set with no proof: a block that ends, running or explaining, is refused exactly where its own work returned a refusal or met a conflict on the explaining run | itself | reached: of whole runs, the explaining run's steps against every end | `refused_exactly_where_its_work_refused`, 824: each block of each named program that gives its try, against each end |
| `answers_its_run` (`necessary/Answers.v`), the same: a block that answers answers its question's answer, read through its store, and names no hole | itself | reached: a step of every step function that writes a verdict | `answers_its_run`, 789: each step that gives a block an answer, running and explaining |
| `root_holds_values_alone` (`necessary/Answers.v`), the same: Root's layer holds facts alone, each with no source | itself | reached: kept by every step | `root_holds_values_alone`, 51,161: every state, running and explaining |
| `root_moves_only_by_an_answer` (`necessary/Answers.v`), the same: Root's facts move only in a step that gives a block an answer | itself | reached: a step of every step function | `root_moves_only_by_an_answer`, 168: each step that moves Root's facts |
| `stuck_wakes_never` (`necessary/Answers.v`), the same: no step beside a barrier's refusal of stuck groups lets a task inside them step | itself | reached: it follows from `barrier_stays` where that is proved of every step beside | `stuck_wakes_never`, 27: each step beside a refusal of stuck groups |
| `undecided_only_on_each_other` (`necessary/Answers.v`), the same: at an end, a block with no verdict waits, every task of it, on facts of blocks with no verdict | itself | reached: of the ends | `undecided_only_on_each_other`, 4: each block undecided at an end, running and explaining (`blocks/each_reads_other_fact`) |
| `roots_stand_in_its_work` (`necessary/Answers.v`), the same: each root of a block's explanation stands at places of its own runs | itself | reached: of the explaining run | `roots_stand_in_its_work`, 62: each root of each named program |

`frame_untouched` adds the premises of its proof when it lands. The
counts of layer 5 are of one run of `search/holes.sh` over the named
programs; the drawn programs run none of its checks.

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
  holds, so no step goes on past a frozen value moved; but a value that
  met a conflict, explaining, which a read waits on for ever.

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
  (`barrier_stays_holds`, `necessary/BarrierStays.v`) from two lemmas
  over what the decision reads (`reads_kept`), `beside_keeps_reads` and
  `decision_reads_kept`, which rest on the search ("What the set rests
  on", above). `beside_keeps_reads` is proved (`beside_keeps_reads_given`)
  from two lemmas, both open: `block_still_beside_barrier`, that nothing
  of the barrier's block steps beside it, and `another_block_keeps_reads`,
  that a step of another block keeps what the decision reads.
  `barrier_stays` holds itself on 603 checks still ready and 4,146
  deciding alike, running, and 83 and 253 explaining (the second
  with a group's own steps). The programs that reach a barrier beside
  other blocks' work: `blocks/head_not_taken_apart_beside_block`,
  `blocks/head_not_taken_apart_in_try`, `blocks/one_description_in_two_blocks`,
  `blocks/not_proved_beside_leaving_block`,
  `barriers/stuck_check_beside_trial_in_try`,
  `barriers/stuck_check_beside_trial_in_block` and
  `barriers/trial_inside_trial_stuck`, a barrier deciding while another
  block tells and leaves; and the other programs of `barriers/`: three
  blocks each with a barrier (`barriers/three_blocks_read_settled`), a
  barrier beside a read of
  another block's fact that waits until that block leaves
  (`barriers/settled_read_beside_other_block_fact`), a trial open in a
  block's frame while another block's barrier decides
  (`barriers/default_trial_beside_other_block`), a cycle refused at
  another block's step's end
  (`barriers/settled_read_beside_other_block_cycle`), a read of another
  block's fact that met a conflict
  (`barriers/settled_read_beside_refused_block`).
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
  evidence rests on this statement too. A failure changes a step, as
  `actions/frame_run_reads_hole_only_attempt_told` did. Every list reversed, it holds on every state; on pairs of
  reached states (`PAIRS=1`) it holds on every named program it was run
  on, the trials' among them. It takes both states reached, and is proved from its cases
  (`alike_steps_alike_holds`,
  `necessary/AlikeAssembly.v`): a step of a task by its verb, a group's
  own step, the barrier's step and the fault.
- `one_head_parts_one`, `reads_see_the_closure` (EngineStatements.v).
  The store as a union-find with one canonical member per class: the
  Rust keeps nothing else. A failure changes what the meeting takes apart
  or what the store keeps. `one_head_parts_one` takes three premises
  (the view has not failed, the class met no conflict, its values with a
  head have one head over one number of parts). It is proved from `reached_met`, open: every
  view of every state a run reaches is met, its values of one head having
  their parts in one class, and so is every pair a meeting posted. It
  holds on 131,561 checks, every state of the search, equation tasks
  running or not. Its case for the tell is proved (`equated_meets`): the
  meeting keeps every view met, and `meeting_depth` lets every meeting it
  leads to run. That every other step keeps it is left.

**What it cannot.** Equal closures held by different equations, which
reversing does not reach.

**Left out.**
- `decision_waits_for_no_one`, `steps_diamond`, `every_order_ends_alike`.
  These assemble the set. The search checks 44,190 pairs of steps to meet
  again.
- A group's own step: it can come undone beside another step
  (`makers/two_attempts_make_hole_two_values`,
  `makers/two_attempts_make_hole_two_lists`,
  `makers/two_attempts_and_frame_make_hole`,
  `trials/class_named_twice_in_frame`: 16 of 3,482), and every such
  program still ends alike. The
  run meets again later, which is the diamond's work, not a one-step
  rule.
- `decision_reads_the_stable_state`, which follows from
  `alike_steps_alike`.
- `rests_with_one_head`: a run of propagation at rest holds no class of
  two heads outside a failed group.
- `head_is_the_imitation` and `settled_through_the_imitation`, which
  follow from the definition of `read` and from `reads_see_the_closure`.
- `every_order_ends`, an assumption.

## Layer 3, trials

**The set.** `frame_untouched` (`necessary/Trials.v`). Nothing of a
trial's frame outside it moves by the trial's own steps while it is
open (`trials_step`). A failure changes the engine: the frame would have
to be stopped or copied otherwise. What is told around the frame reaches
it as it reaches any group (`trials/frozen_fact_wakes_outer_frame`), and
a barrier further out may open a trial around the whole frame
(`trials/choice_opened_around_frame`); neither is the trial's step. Its
proof needs a run invariant (while a trial is open its frame directly
holds nothing but the trial) and a footprint lemma for every step, so it
rests on the search (the table of what the set rests on, above).

**Left out.**
- `trial_given_back_or_kept`: given `frame_untouched`, it is the restore
  `ended` does by construction from the copy `opened_trial` set aside,
  the frame keeping what was told around it while the trial was open.
- `trial_ends_alike`: a whole run; the search checks every order.
- `holds_to_end_kept_last`: it holds by the definition of `own_step`.
- `trial_kept_after_its_reads`: it holds by the definition of `own_step`,
  which keeps a trial only where `reads_first` is false; the search
  checks it (`trial_kept_after_its_reads`).
- `reads_of_a_value_first`: it holds by the definition of `barrier_step`,
  which answers every read of a class that holds a value before it
  takes a choice; the search checks it (`reads_of_a_value_first`).
- `frames_cut_in_order`: it holds by the definition of `barrier_step`,
  which cuts a frame only after every read of a value and only where its
  action is the least of the choices, the choices' runs ready to write
  and the frames; the search checks it (`frames_cut_in_order`). That only
  a barrier answers a frame "not known" holds by construction: `cut` is
  called by `barrier_step` alone, and a task's step returns to a frame
  only with its body's answer (`back_to`).
- `held_trial_leaves_no_cause`: it holds by the definition of
  `opened_trial`, whose trial names its cause's hole by `cause_hole`, and
  no step writes `for_hole` after; the search checks it
  (`held_trial_leaves_no_cause`).

## Layer 4, the explanation

**The set** (`necessary/Explanation.v`):
- `explains_every_refusal`: each block the engine refuses (`TakenBack`)
  explains with a root of its own (`explanation_of`). A block that answers
  the engine's refusal meets `GivenUp`, and a group that kept a conflict
  ends refused as running fails it, so a block refused running is refused
  explaining. The explanation takes one order, and a conflict rests only
  on those met before it, read from what it carried when met, so a
  block's first conflict is a root.
- `explains_only_refusals`: a block that answers explains with no root,
  where each block that opens its try answers what the try comes to
  (`blocks_give_their_try`). A failure changes which conflicts the
  explanation keeps (`explained`).

Both are proved (`explains_every_refusal_holds`,
`explains_only_refusals_holds`, `necessary/Explanation.v`) from three
premises over whole runs, in the table of what the set rests on, above.

`explaining_keeps_a_root` is of the explaining run alone, and that run
takes one step at a time (`explaining_steps_one`). Its proof is an
induction over that run, and each step must keep two things:
- every conflict kept, carried by `cleared`, `keep`, `ended` and
  `leave` to the group around or to `conflicts`. `kept_of` reads a group by
  `find_group`, and the group around must exist, so this needs on every
  explaining state what `reached_structured` says, itself a premise
  resting on the search;
- that no source names a conflict (`AfterConflict`) before one is kept,
  through every task, waiter, layer and saved frame. That is a
  case of every step function, `equate`'s mutual fixpoint among them.

What is proved there is that a conflict kept that rests on no other is a
root (`roots_of_rooted`).
**What the search covers.** Every named program, run explaining, on its
one end; the programs of `sources/` and
`explanation/two_reads_each_meet_other` tell and read from places of
their own.

**What it cannot.** The drawn programs, explaining. More than three
blocks.

**Left out.**
- `roots_order_free` and `error_order_free`: the explanation takes one
  order (`explaining_step`), so a program has one explaining run.
- `conflicts_placed`: a stuck group and a choice with no answer carry
  the place of what met them, by the definitions of `refuse_stuck` and
  `own_step`; the search checks it on every explaining end
  (`conflicts_placed`). A stuck read of a hole a choice's trial was given
  up for rests on that trial's cause (`trials_given_up`,
  `causes_of`); the `ROOT` marks of `trials/` check it, program by
  program.
- `sources_commute`: two steps of tasks in either order keep alike
  sources. An explaining state steps to one state at most
  (`explaining_steps_one`, `necessary/ExplainingSteps.v`), so at most one
  of the two orders is on the run, no copy of sources can follow the
  order, and its failing changes no step. The search still
  checks it on every pair of task steps, explaining.
- `explanation_is_the_run`, worded up to the sources the explanation
  keeps beside the run.

## Layer 5, what a run answers

**The set** (`necessary/Answers.v`). The statements of the other layers
say that every order ends alike; these say what the end is, from what a
run means (`../kernel-on-machine/engine.md`, sections 7, 9 and 10):
- `refusal_reaches_its_work`: a refusal returned to an action's run, a
  required answer's check or an equation's run fails the attempt, or,
  explaining, is kept there, or the run faults. Proved
  (`refusal_reaches_its_work_holds`), closed under the global context,
  from one premise: the attempt the task is in is a group, which
  `well_formed` holds of every reached state.
- `refused_exactly_where_its_work_refused`: a block that ends, in any
  end, is refused exactly where its own work, outside every attempt,
  returned a refusal (an action's, a required answer's, an equation's,
  its question's) or met a conflict, on the explaining run. It takes
  `blocks_give_their_try`.
- `answers_its_run`: a block that answers answers what its question's
  run returned, read through its store, and names no hole.
- `root_holds_values_alone` and `root_moves_only_by_an_answer`: what Root
  holds when a block leaves. Root holds facts alone, each a value with no
  source, and they move only where a block answers: a block refused
  gives nothing.
- `stuck_wakes_never`: what a stuck group is. No step beside the barrier's
  refusal lets a task inside it step.
- `undecided_only_on_each_other`: at an end, a block with no verdict
  waits, every task of it, on facts of blocks with no verdict either.
- `roots_stand_in_its_work`: each root of a block's explanation stands at
  places of the block's own runs, so its error is placed in its own
  members.

Each but the first rests on the search, which checks it on every step
or every end it reaches (`search/checks_answers.ml`), with its count in
"What the set rests on", above. On the engine before causes 38 and 39
(`fixpoint/FINDINGS.md`), five failed, each where its defect was and on
nothing else: `refusal_reaches_its_work` and
`refused_exactly_where_its_work_refused` on
`actions/refuses_after_block_answers`, `root_holds_values_alone` and
`root_moves_only_by_an_answer` on `blocks/refused_by_rule_gives_no_fact`,
`roots_stand_in_its_work` on `explanation/root_rests_on_other_block_fact`.
`answers_its_run`, `stuck_wakes_never` and `undecided_only_on_each_other`
held on everything.

**What it cannot.** The drawn programs, which run none of its checks.
More than three blocks.

## What the set could still change in the engine

Stability (`barrier_stays`), the index of readers (`waits_on_is_enough`),
what the union-find keeps (`one_head_parts_one`), and which conflicts the
explanation keeps (`explains_*`). Everything left out can
change only statements, but for what the search cannot reach: values
deeper than its programs, and more than three blocks.
