# The least engine that meets the criteria

The engine is one model, `Engine.v`. Its `steps : state -> list state`
gives every state the engine may step to; "s steps to s'" is
`In s' (steps s)`. The theorems are stated over it, the search runs it
by extraction, and the Rust follows it. Its design is
`../kernel-on-machine/engine.md`, and the plan of the Rust
`../kernel-on-machine/RUST.md`.

- `Engine.v`: the model. The rule's verbs (`prog`), what a language
  gives (`language`) and promises (`laws`), the state, and `steps`.
- `EngineStatements.v`: what the model must be proved to do, by layer,
  each a `Definition … : Prop`. None is proved and none is admitted;
  each becomes `Theorem name : name.` once it is.
- `Necessity.v`: what breaks where a part is taken out, over small
  models of their own, stated the same way.
- The small models that stand as they are: `Monotone.v`, `Wakes.v`,
  `Joins.v`, `Waiting.v`, `Laws.v`, `Declares.v`, `Parts.v`,
  `Records.v`, `Cutoff.v`, `Persist.v`, `Lower.v`, `DCost.v`,
  `Canonical.v`, and `terms/`, `disk/`.
- `Design.v`, `Machine.v` and every file over them go once `Engine.v`
  proves what they did ("The files that go", below).

All with Rocq 9.2 in the opam switch `luminus-model` and its standard
library. The three new files build in under a second together; the model
extracts to OCaml as it stands.

## The engine in three sentences

- Propagation needs no order: a rule only tells, and reads only by a
  threshold that stays true as the store grows, or waits in place.
- A decision reads an absence, and is taken only at a barrier, one at a
  time: the least of a choice (stage, place, then the order by
  structure), which opens its trial, and a frame, which is answered "not
  known" at the stage it names; else what is read whole is frozen; else
  the stuck groups at the least place are refused, at once.
- A failed definition runs again in an explanation, which keeps each
  conflict on the class or fact it met, and each tell's place and the
  names of what its run read; read through the store at its end, the
  error is a root at the least place.

## The engine in numbers

| What | Count |
|---|---|
| verbs (`prog`) | 17 with `Ret`: tell 3 (`Tell`, `TellFact`, `Decide`); read by threshold 4 (`AtLeast`, `FinalValue`, `HeadOf`, `Bound`) and `Ask`; `Require`, `Post`, `Attempt`, `MakeHole`, `MakeDecided`; at a barrier 2 (`SettledValue`, `WholeValue`); a body until a stage (`KnownBy`) |
| what a language gives (`language`) | 18: `shape_of`, `rebuild`, `of_hole`; each fact's `join`, `is_final`, `whole`, `owner`; each question's `rule`, `answer_join`, `assumption`, and `block_question`; each action's `perform`, `stage`, `place_of_action`, `holds_to_end`; `equation`; the orders by structure `value_before`, `action_before` |
| shapes of a value | 4: a hole, a head over parts, `Other`, `Waits` |
| kinds of hole | 2: a hole a maker describes (open or decided, by type), a part of an imitation |
| kinds of group | 6: Root, a block's work, its try, an attempt, a choice's trial, a round |
| parts of the state | 9: tasks, groups, attempts waiting, choices not taken, what trials set aside, verdicts, conflicts (the explanation's, read through the store they were kept in), a fault, the mode |
| faults of the rules | 3: `FedBack`, `OneHoleTwoUnknowns`, `Unmeasured`; of several, the least by structure is named |

## Each part, and how far it is forced

The criteria are the root's (`../../README.md`, `../../CLAUDE.md`) and
four the redesign is held to:
- **determinism by the interface**: the same verdict and the same
  frozen terms in every order, because a rule can write nothing else,
  not by convention;
- **a simple interface** for whoever writes a language;
- **runtime performance first**;
- **one model**: what is proved is what runs.

The status says how far a part is forced:
- **over every design**: every system that meets the criterion has it;
- **relative**: forced relative to the grain of an operation and the
  capabilities rules are written against ("How far least holds");
- **cost only**: written from the rest, kept because it costs less;
- **not forced**: no criterion needs it.

A part is minimal where taking it out breaks a criterion: the theorem
column names what breaks, and the statement it rests on. A name in
`EngineStatements.v` or `Necessity.v` is stated, not proved; "argued"
means no statement yet. Theorems marked "abstract" are over a small
model of their own; they state what any system must do, so they hold of
the engine too.

| Part | Criterion | Status | What breaks without it (file) | Cost (file) |
|---|---|---|---|---|
| the verbs serve every behaviour of a rule | every case can be written | relative | `every_behaviour_is_a_program` (DHeadline), `needed_look`, `needed_tell` (DNeeded): to restate over `steps` | |
| a read answers or waits in place; none sees an absence outside a barrier | determinism by the interface | over every design (abstract) | `seeing_absence_breaks_it`, `now_breaks_it` (Monotone); over the engine `reads_are_thresholds`, `barrier_reads_wait_for_a_barrier` | |
| `AtLeast` beside `FinalValue` | a fact that improves is read before it is final | relative | `at_least_is_needed`, `only_final_gives_values` (DExact): to restate | |
| `HeadOf` answers the hole's own imitation at its class's head | determinism by the interface | over every design (abstract): a read of a value told first follows the order | `told_first_follows_the_order` (Necessity); over the engine `head_is_the_imitation` | one lookup of the class's root and the imitation, which `HeadOf` makes once per hole and head |
| a layer's equations as a set; a read reads the closure alone; a tell that joins two classes meets their canonical members | determinism by the interface; runtime performance | over every design: a store that keeps the value told first is a lead (`told_first_follows_the_order`, Necessity), and the search found 39 programs in which two orders end in two such stores and five in which they end apart; relative for the meeting through one member | `reads_see_the_closure`, `one_head_parts_one` (EngineStatements); `through_the_imitation_closes_like_pairs` (Necessity) | `one_equation_per_value_is_least` (Necessity): one meeting per merge, where every pair takes n(n-1)/2; the Rust keeps a union-find with one canonical member per class, O(1) per merge (Engine.v, "the holes") |
| a hole named by its block and its description; a part by (hole, head, index) | the same names in every order; makers meet at one hole | over every design for the first; cost only for the description against naming by run | `identity_is_what_made_it` (conduct); the description: 1,861 solutions to 387 (`design.md`, entry 5) | |
| a decided hole is a type (`decided`), decided only by `Decide`, read only by `Bound`; two decisions are a conflict | determinism by the interface | relative | `Bound` reads the decision, which only its rule tells, so it reads the same in every order however its class grows; a tell into the class is an equation as any, and one that disagrees is a conflict, the same in every order. A decision reaches its group's view and every view inside it, and two decisions meet in the innermost group whose view holds both, as any conflict: an attempt there fails. No decision is taken at Root, which runs no task. The search's D1 to D9d | |
| four shapes; only `HeadOver` is taken apart | every case can be written: conversion with computation stays the language's | relative | argued (`../kernel-on-machine/engine.md` §2): taking apart a call stuck on a variable chooses an equality no conversion chose; a value that waits, read as it stands, follows the order | 1.8% of the reads by head wait for a barrier, where a wider `Other` makes it 9% |
| a hole two makers side by side each made and told meets a conflict: `OneHoleTwoUnknowns` ends the run | determinism by the interface | over every design (abstract) | without it, which maker's group fails follows the order (the search's `makers/two_attempts_make_hole_two_values`): `told_first_follows_the_order` (Necessity) | a binding records the group it was kept from (`kept_from_maker`) |
| one head to a class: the tell meets two heads as unequal | determinism by the interface | over every design (abstract) | `told_first_follows_the_order` (Necessity): with two heads, which one a read sees follows the order; the language's law that two heads are never one (`value_laws`) makes the meeting the equation's own end, taken at once | the language's `shape` gives each value its canonical form under its type's kind |
| a fact's lattice: a join in no order | the order of telling changes nothing | over every design (abstract) | `order_free_iff`, `told_twice_iff` (Joins) | |
| a fact read whole, frozen at a barrier; `FedBack` | a set many rules add to is read once complete | relative | `frozen_stays` (EngineStatements); `freeze_before_a_choice_moves_it` (Necessity) | |
| an order only among choices: stage, place, then structure | determinism by the interface | over every design (abstract) | `ties_need_an_order`, `least_is_order_free`, `creation_follows_the_schedule` (Necessity) | about one node walked per tie (`../kernel-on-machine/engine.md` §4) |
| one decision per barrier | every program the theory allows; determinism | over every design (abstract) | `two_at_once_conflict` (Necessity): two defaults of one hole taken at once refuse a program every order of one at a time answers | one barrier per choice and per freeze |
| the barrier's order: freeze of a value, then choice or frame by stage, then freeze of a fact read whole, then stuck | determinism | relative | `freeze_before_a_choice_moves_it` (Necessity); `frames_cut_in_order` (EngineStatements, checked by the search) | |
| the stuck groups at the least place refused at once | determinism | not forced against one at a time in a total order of groups; kept because it needs no such order | argued | |
| a choice's trial, opened by the engine, holding its frame | a language that searches can back out; the frame's work is not done twice | relative | `trial_holds_its_frame`, `trial_given_back_or_kept`, `trial_ends_alike` (EngineStatements); `undo_restores` (DCore) | `restoring_writes_every_change` (Lower) |
| an attempt in a choice's run is a trial of its own, opened once its group is settled (`open_candidate`) | every program: a hypothesis whose candidate fails a later choice tries the next | relative | the search's `trials/hypotheses_to_the_end` and `trials/hypotheses_to_the_end_choice_told`: without it a choice's candidates are attempts kept at once, and p never takes h2 | |
| a choice's run that answers `Refused` fails the attempt around it; one that conflicts is given up | a default that does not fit is given up; a hypothesis that finds nothing refuses its frame | relative | the search's `choices/default_with_no_attempt_given_up` and `trials/hypotheses_kept_first` | |
| a trial held to the end of its frame (`holds_to_end`) | every program: a candidate whose later choice fails gives way to the next | relative | `holds_to_end_is_needed` (Necessity); `holds_to_end_kept_last` (EngineStatements) | |
| `Attempt` | a language that searches can back out of a conflict | relative | `run_attempt_conflict` (Design.v): to restate | |
| a round for a question that assumes something of itself | a question that asks itself has an answer | over every design (abstract) | `cycle_answer_is_least`, `cycle_rounds_are_forced` (Joins) | |
| a task waits in place: it is its continuation | wait in place of doing again | over every design (abstract) | `waiting_is_forced`, `waiting_is_in_place` (Waiting) | |
| tasks run in any order, with no order of runs; propagation is task steps alone | determinism; runtime performance (no sorted list of tasks) | relative (abstract) | `every_order_ends_alike`, `held_back_ends_alike` (Wakes); over the engine `propagation_ends_alike`, by the fixed point of `fixpoint/` | today a comparison of places at each task written, gone |
| every step that reads a settled group's stability or moves a layer is a decision: a group's own step (keep, give its refusal or its failure, start a round again, open a candidate, a block's answer, a round kept as it answers) | determinism: propagation only adds, so its end is a least fixed point | relative | without it, propagation takes information away and no operator of what the rules add describes it (`fixpoint/Information.v`) | |
| an action posted runs once in its group and in each inside | an action does its work once | relative | argued; the search's `actions/posted_twice_runs_once`, `actions/posted_in_frame_not_again_inside`, `actions/posted_in_failed_attempt_posted_again`, `actions/frame_waits_attempt_posts_again`, `actions/posted_inside_and_in_frame_runs_in_both` and `equations/through_made_hole_in_attempt_and_frame` | |
| a conflict is the top of its attempt's lattice: the attempt is failed, nothing in it steps any more, and it ends by its own step, its waiter answered `Refused` | a failed try leaves nothing; determinism | over every design (lower bound) for taking back; relative for the top | `undo_restores` (DCore), `restoring_writes_every_change` (Lower); without the top, a conflict takes information away in a step of propagation | |
| blocks share facts alone: a block reads another's fact once it has left, and a block leaves with its facts, each value read through its store; its holes and posts end with it (`leave`) | determinism; runtime performance (no block waits on another but for a fact it reads) | relative | the search's `blocks/head_not_taken_apart_beside_block`, `blocks/head_not_taken_apart_in_try`, `blocks/one_description_in_two_blocks`: a barrier froze a class another block then joined through a value with no hole; `blocks/action_runs_in_each_block`: a block skipped an action another had posted | none: a block's store is its own |
| the error from an explanation: the roots at the least place; a source is a run's place or a name of what it read, never a copy; a conflict is kept on what it met and read through the store at its end | determinism: the error is the program's, not the order's | over every design (abstract) | `told_first_follows_the_order` (Necessity): the first conflict a run meets follows the order; `blame_follows_the_order` (boundary); over the engine `roots_order_free`, `error_order_free`, `explanation_finds_the_conflict` | only a definition that fails pays: 4 bytes per binding and fact value |
| a limit only refuses: the tell's depth (`tell_fuel`), `run`'s fuel | a limit only refuses | relative | `budget_only_refuses` (DBounds): to restate over `run` | |
| the language's laws, checked by the net | determinism | assumption | `laws` in Engine.v ("What is assumed") | twice the joins, in the net only |
| an equation task is read by the two classes it joins, under the equation's law (`equation_law`) | determinism: which pair a meeting handed the language's equation follows the order | relative | without it, the tasks a run reaches follow the order (`fixpoint/Information.v`, `covered`) | the net runs each equation again, below |
| one `steps`: the relation, the evaluator, the reference | one model | a structure | the statements are over `steps`; the search extracts it | |
| the record of an answer, the key, cutoff, the index of readers | an answer given again is the one computed; early cutoff | over every design (abstract) | `record_is_forced` (Records), `cutoff_is_forced`, `cutoff_reuses_more` (Cutoff), `key_is_forced` (Persist), `found_wherever_it_stands` (Canonical) | `check_reads_every_item` (Lower), `key_reads_every_used_variable`, `cutoff_finds_every_inner_answer` (DCost) |
| which records are kept | cost | a policy | `keeping_is_a_policy` (Persist) | |

### The parts the redesign takes out

| Part | Door (`../kernel-on-machine/engine.md`) | What breaks with it, or why it is not forced (file) |
|---|---|---|
| `Leads`, `lead`: a hole read through the value told first | 1 | `told_first_follows_the_order` (Necessity) |
| reading absence in the unifier: `ReadsAbsence`, `Absence`, `as_they_are` | 2 | `seeing_absence_breaks_it` (Monotone) |
| `OrderOfRuns`, an order written by hand for every run | 3 | not forced: propagation reaches one state in every order (`propagation_ends_alike`), so only choices need an order (`ties_need_an_order`); and a hand order that leaves a field out was a measured cause of order bugs |
| a number of creation read as an order | 4 | `creation_follows_the_schedule` (Necessity) |
| a join told which value came first (`Join::join(old, new)`) | 5 | `order_free_iff` (Joins): a join ends alike in every order exactly where "a then b = b then a" |
| a node read as it stands, branching on "a hole here" | 6 | `now_breaks_it` (Monotone) |
| `stable`, `peek`, `any_filled`, and the fault `AnsweredBlocked` | 2 | not forced: a body that answers only from what it peeked told answers nothing while the first hole it found open is open (`no_answer_while_the_first_is_open`), so a read that waits in place on that hole answers alike at every store (`waiting_on_the_first_is_enough`, Necessity). `HeadOf` is that read: no bracket, no re-run, and an answer after an open peek cannot be written |
| `Each`, every value of a class | | not forced: no user (`every_value` has none); it reads each value as told |
| the roles of a question's code (`role_of`: `AnyFilled`, `Settled`, `AsItIs`, `Makes`, `Decides`) | | not forced: a verb for each, typed, where the code was read by a role |
| the puts, the views, `Depth`, `TypeAt`, `ValueAt`, `KnownAt`, `InForce`, `Ruled q uses` | | not forced: no user in any crate (`../kernel-on-machine/engine.md`, section 1) |
| `NewCell`: holes named by place, and names | | not forced: holes are named by description; a name is the world's handle |
| law `Every`: contributions and vetoes | | not forced: `Contribution` has no user |
| `passes` (`Question::admits`) | | not forced: no question overrides it |
| `otherwise` | | not forced: a rule that names anything (`otherwise_is_a_rule`, Declares) |
| the log a block's try met, `said` | | not forced: no step reads it; the error comes from the explanation |
| an equation's sides in the order of their words | 4 | the imitation first, else the order by structure: `told_first_follows_the_order`, `least_is_order_free` (Necessity) |

## The statements, by layer, and which to prove

`NECESSARY.md` says which of them, with the statements of `necessary/`
(`Barrier.v`, `Trials.v`, `Explanation.v`), are proved before the Rust
starts, and why the rest can wait.

Each is weighed by how hard it is, what it guards, and what the search
already shows. "Prove" means a Rocq proof over `steps`; "search" means
it stays a stated assumption, checked by the search on every program it
runs, and named where a theorem uses it.

**Layer 1: propagation.**

| Statement | Hard | Guards | Search today | Choice |
|---|---|---|---|---|
| `reads_are_thresholds` | moderate: four reads, each over a lemma that `held` and `class_head` only rise | the base of every order theorem | alike machines step alike, on every state | **proved** (EngineLayer1.v) |
| `barrier_reads_wait_for_a_barrier` | trivial | no read of absence outside a barrier: a settled or whole read steps only on a freeze of its chain | | **proved** (EngineLayer1.v) |
| `frozen_stays` | easy: `fault_now` names the least freeze that moved | what a barrier froze is what every order holds | `facts/read_whole_then_told` and the programs read whole | **proved** (EngineLayer1.v) |
| `alike_steps_alike` | large but closed once (`alike_step`, rules/Respect.v) | that "alike" is the right equality | every state | prove, porting Respect.v |
| `propagation_ends_alike` | by the least fixed point of `fixpoint/` (below), where no class at either end holds two heads | determinism of propagation | every state of every program reaches one end (`holes.sh`) | prove, by the fixed point below |

**Layer 1: the end of propagation as a least fixed point.** As LVars and
Datalog are proved: the end of propagation is the least fixed point of
what the rules' runs add, so every run that rests holds it, and two of
them are alike. `fixpoint/Information.v` is the contract:
- the information (`items_of`): each group with its facts, equalities,
  holes made, posts, outcome, freezes, reads by head and marks; each
  task at its point; each attempt waiting, each choice;
- the order (`covered`, `below`): a fact by its lattice in the group's
  view, an equality by the closure and one its rule decided by the same
  decision, a hole made and an action posted by the view, a task as `holds_task` reads it (an equation task by the two
  classes it joins), the pairs a tell met not at all, everything inside a
  failed group;
- the operator (`operator`): every task's step, Engine.v's own
  (`step_task`, `step_ends`), taken on the state the information holds
  (`state_of`);
- the fixed point (`derivable`): what the start holds, closed under the
  operator taken on well-formed information; `IStepped t` says the task
  at `t` has a step there; a run that rests covers it where it holds an
  item, or failed a group the item is inside (`covered_by_run`);
- soundness, completeness, the frontier, and the assembly.

The statements are proved apart. Each verb has a file of four, beside
`Meeting.v` (the tell's meeting), `Ends.v` (the end of a step) and
`AtBarrier.v` (the reads a barrier answers, each a read of a freeze). `Assembly.v` proves
the four statements of every step from those of every verb, and states
how soundness, completeness and the frontier give the end.

| Statement | File | Rests on | Hard |
|---|---|---|---|
| `sound_<verb>`: what a step reads is the state's items (`local`) | each verb's file | `ends_read_groups`; through `equate`, `meeting_reads_groups` | easy for the reads, `MakeHole`, `MakeDecided`, `Require`, `Post`; moderate for `Tell`, `HeadOf`, `Decide`, `Ret` (an equation's acceptance tells), `Ask` (a round), `Attempt` |
| `grows_<verb>`: a step keeps what the state held (`grows`) | each verb's file | `ends_grow`, `wf_clash_free`; that a well-formed running state covers what it holds (`covered_running`, fixpoint/lemmas/KeepsNone.v: `covered_refl_given` where a run that is not explaining keeps no conflict, which `well_formed` holds and every step keeps, `steps_keep_none`); `meeting_grows`; the joins' laws for `TellFact` | **proved**, `ends_grow` and `wf_clash_free` with them |
| `rises_<verb>`: a step enabled on some information is enabled on more (`rises`) | each verb's file | `reads_are_thresholds` (proved); a conflict, a cycle and a refused equation stay as information grows (the joins' laws, `equation_law`) | easy for the reads; moderate for `Tell`, `TellFact`, `Ret` |
| `closed_<verb>`: a state at rest is closed under the step (`closed`) | each verb's file | `rises_<verb>`, `grows_<verb>`, the run (`path`); for `Tell`, `HeadOf`, `Decide` and an equation's `Ret`, `equation_law` and `one_head_parts_one` | the heart of it: hard for `Tell`, `HeadOf`, `Decide`, `Ret`; moderate for the rest |
| `meeting_reads_groups`, `meeting_grows`, `meeting_joins` | Meeting.v | `names_apart`; for `meeting_joins`, a group of the state; for `meeting_reads_groups`, one mode | **proved** (fixpoint/lemmas/Equate.v: the meeting only grows each group, and adds no decision but the one it tells); without their premises they are false (`meeting_grows_fails`, `meeting_joins_fails`, `meeting_reads_groups_fails`, fixpoint/lemmas/FoundationsCounterexamples.v) |
| the four of `Tell` and of `Ret` | Tell.v, Ret.v | `steps_within` (fixpoint/lemmas/Reads.v): a step alike on the state and on its items, but the tasks it may drop; `meeting_grows`; for `grows_ret`, a body that returns once (`bodies_unanswered`, a part of `well_formed`) | **proved** |
| the four of `HeadOf`, `Decide`, `TellFact` and `Attempt` | HeadOf.v, Decide.v, TellFact.v, Attempt.v | `chains_nest` and `chains_rise` (fixpoint/lemmas/Reads.v), **proved**, the second where nothing on the less's chain of the task's group has failed in the more (`chain_unfailed`, a premise of `rises`) | `rises_attempt` **proved**; `rises_decide` and `rises_tell_fact` **proved**; `rises_head_of` to re-prove (below); each other's state is in its file, the `closed_*` outside the set |
| `ends_read_groups`, `ends_grow` | Ends.v | `names_apart` | **proved**; `ends_grow` by each conflict met being an edit that keeps what is covered (`covered_met_conflict`, fixpoint/lemmas/Edits.v) |
| `sound_at_barrier`, `grows_at_barrier`, `closed_at_barrier`, `rises_at_barrier` | AtBarrier.v | the step reads its chain's freeze alone (`frozen_read_alike`, fixpoint/lemmas/Reads.v) | `sound_at_barrier` and `grows_at_barrier` **proved**; `closed_at_barrier` and `rises_at_barrier` open, as for the other reads |
| `local_of_verbs`, `grows_of_verbs`, `closed_of_verbs`, `rises_of_verbs`, `verbs_cover` | Assembly.v | the verbs' files | **proved** |
| `soundness_from_local` | Assembly.v | `wf_steps`, `wf_items`, `local`, the rule `by_step` | open: an induction on the run, over `mode_along` (fixpoint/lemmas/Assembly.v, to re-prove) |
| `start_kept_from_grows` | Assembly.v | `grows`, `ends_grow`, `wf_steps`, `covered_transitive` | moderate: `covered` carried along a run (D) |
| `completeness_from_closed` | Assembly.v | `closed`, `start_kept`, `names_are_points` | moderate: induction on `derivable`; a point passed is read by its name, which `names_are_points` makes one task (D) |
| `frontier_from_rises` | Assembly.v | `rises`, soundness, completeness | moderate |
| `alike_from_the_fixed_point` | Assembly.v | the three above, `equation_law` | hard: from holding the same items both ways to `alike` (closures, facts by their latest value, tasks each held by the other as `holds_task` reads them) |
| `ends_from_the_fixed_point` | Information.v | a run is a `path`, rest is `at_rest`, `wf_reached` | **proved** (fixpoint/lemmas/Assembly.v) |
| `wf_start`, `wf_steps`, `wf_reached`, `wf_items`, `wf_clash_free` (the model's track) | Information.v | `well_formed` (Engine.v), its parts read alone (`wf_groups_apart` and the rest) | `wf_start` and `wf_items` **proved** (fixpoint/lemmas/WellFormed.v); `wf_steps` large: every step keeps each part, `names_owned` making the names it takes free; `wf_reached` easy from the two; `wf_clash_free` **proved** (fixpoint/lemmas/Bounded.v), from `views_bounded` and the join's laws |
| `run_covers`, `left_by_its_step`, `names_are_points` (track D) | Information.v | the verbs' `grows`, `ends_grow`, `covered_transitive`; for the second, that a propagation step takes a task away only by stepping it; for the third, that a step's continuation reads only by threshold | moderate |
| `covered_refl`, `covered_transitive` (track D) | Information.v | the laws, `wf` of each state (Root, decisions that name a hole and agree, one entry of a fact, no conflict kept running), no clash in the state covering (`clash_free`); `covered_refl` of a running state | `covered_refl` **proved** (`covered_refl_holds`, fixpoint/lemmas/KeepsNone.v); `covered_transitive` moderate |
| `ends_covered` (track A) | Information.v | `wf` of the resting state: every refuted group has failed, Root holds no cycle, no round has failed; a running state | moderate |

No proof needs a diamond of propagation: `propagation_ends_alike` is the
fixed point; `every_order_ends_alike` and `trial_ends_alike` are the
induction over barriers with the fixed point between two of them;
`alike_steps_alike` is what `decision_reads_the_stable_state` rests on,
and no longer what propagation does. `steps_diamond` and
`decision_waits_for_no_one` are diamonds of the barriers, kept until the
same argument is written for layer 2.

What a statement may assume of a state is named once, in
`fixpoint/Information.v`:
- `wf`, well-formed (`well_formed`, Engine.v): what every reached state
  keeps (`wf_start`, `wf_steps`), and what `local` and `grows` assume of
  the state, `rises`, `closed` and `by_step` of the information a step is
  taken on, and every statement of a run of its start; `closed` and the
  statements it serves assume the start reached;
- `names_apart`, its part that no two groups share a name, which is all
  `ends_grow`, `meeting_grows` and `meeting_joins` read (`wf_names_apart`);
- `clash_free`: outside a failed group, what the layers of a view hold of
  a fact has an upper bound, which a well-formed state has
  (`wf_clash_free`); `quiet`: that, and no conflict mark, which `rises`
  assumes of the more information.

A run that rests where a view outside a failed group holds a class of
two heads is left out (`one_head_each`). The tell meets two heads as
unequal in the step that joins them, so no such run rests: that is
`rests_with_one_head` (layer 2).

The contract is frozen at the tag `engine-model-contract-6`: `Engine.v`,
`EngineStatements.v` and `fixpoint/Information.v`, with the verbs'
files. A lemma is proved in the file its statement is in, beside it,
against the tagged statements.

**Findings.** A statement goes to a track only once the search has
failed to break it. A track that finds a statement false all the same,
or a statement missing, writes an entry, one file in `fixpoint/findings/`
with the counterexample proved in a file of `fixpoint/lemmas/`;
`fixpoint/FINDINGS.md` says how, and holds the causes found so far.
What a track does then, and when the contract changes, is in
`TRACKS.md`.

**Building.** `sh check.sh` builds what a change reaches and stops at the
first file that fails: every `.v` at the root and under `fixpoint/` and
`necessary/` (a new file needs no entry), and the search's
`search/Checks.v` and `search/Reflection.v`, whose `.vo` is missing, or
older than its `.v` or than the `.vo` of anything it imports, directly or
not. After a merge it
is the one command that makes the compiled files agree with the sources,
and where nothing changed it takes seconds. Do not run `coqc` by hand on
a file of a tree you have merged into: its `.vo` then disagrees with the
rest ("inconsistent assumptions"). Remove only the build files you made,
by name; never run `git clean -X` without reading its dry run (`-n`)
first. A push of a commit that changes `scratchpad/proof/` runs
`check.sh` first (`.githooks/pre-push`) and is refused if it fails, or if
the tree holds changes that are not in the commit (a file not added is
built here and missing there).

**Helpers.** A helper is looked up before it is written:
`sh lemmas.sh word ...` lists each lemma of the model, with its file,
line, name and statement, narrowed to those that have every word. A
helper that is general (about lists, paths, numbers and the like) goes in
`fixpoint/lemmas/General.v`, which imports nothing of the proof, and not
in the file of a track; the next track then finds it there.

**Editing `.v` files.** Edit with a tool that replaces exact text, or from
Python with raw strings (`r"""..."""`). In a Python string that is not
raw, and in a shell heredoc that is not quoted (`<<'EOF'`), a `\` at the
end of a line joins that line to the next, so a `/\` at a line end loses
its backslash and its line break. `check.sh` refuses a `/` followed by two
spaces or more, which is what that leaves where the next line was
indented; it cannot see the damage where the next line was not.

**Naming.** Rocq refuses a theorem named as the definition it proves, so
a statement `name` is proved as `Theorem name_holds … : name … .`; the
proof of `local_of_verbs`-style assemblies, which are no statement of
their own, keeps its name.

**What revisions 6 and 7 left to re-prove.** They changed `equate` (a
class that met a conflict takes in what is told of it; a tell its view
holds but its own layer does not meets the layer's classes), `met_conflict`
(a conflict is kept in the block's work, resting on those met before),
`cleared`, `read` (it names what it read), `decision_of`, `fault_now`,
`steps` (the explanation takes one order), `make_parts`, the posts (a
group runs what its own layer posts) and an equation's run (it keeps
what it would write in its frame until it accepts, facts told, posts
and decisions with its tells, and waits where a verb would open a task
or a group). The proofs that
followed the old steps were removed, not admitted; each track re-proves
those of its row of `TRACKS.md`:
- after the set: `soundness_from_local_holds` (Assembly.v) and the
  `mode_*` lemmas of fixpoint/lemmas/Assembly.v it stood on, and
  `propagation_is_step` (Assembly.v), which needs `mode_of s = Running`.
Lemmas left with no user are kept for that work: `some_eq` and
`split_on` (fixpoint/lemmas/Assembly.v).

**What the read of a decided hole's head left to re-prove.** A read by
head of a decided hole now waits for its decision and, where that is a
head, reads it as it is (`head_read_of`). `rises_head_of_holds`
(fixpoint/HeadOf.v) was removed, not admitted: where the less's decision
is a head, the more must hold the same decision, which `rises_bound`'s
proof does not give (it shows the more holds some decision). The heads
track re-proves it.

**Layer 2: barriers.**

| Statement | Hard | Guards | Search today | Choice |
|---|---|---|---|---|
| `decision_reads_the_stable_state` | easy from `alike_steps_alike` | a decision is a function of the stable state | | prove |
| `decision_waits_for_no_one` | hard: the cases of a group's step against every other (rules/DiamondGroups.v) | the step of the induction over barriers | local confluence | prove, porting DiamondGroups.v |
| `steps_diamond` | the union of the two above, and rounds (rules/DiamondRounds.v) | the same | | prove |
| `every_order_ends_alike` | moderate from the diamond, by tiling (rules/Tiling.v, Closing.v) | the criterion itself | every program in every order | prove |
| `every_order_ends` | hard, and the bound refuses where it fails | that a run ends | every run of the search ends or is cut | search: stated assumption (`improves_finitely`, `rounds_rise_finitely`, `finitely_many`) |
| `head_is_the_imitation` | trivial | the read of a head is canonical | | prove |
| `one_head_parts_one` | moderate: an invariant of `equate`, `meet` and the inner meetings | a read through any value of the head | every state of `holes.sh`, with its premises (`reached_met`) | **proved** given `reached_met` (`one_head_parts_one_holds`, necessary/Classes.v) |
| `reads_see_the_closure` | moderate: `heads_in`, `canonical` and `least_by` read a list only as a set; a walk down never goes into a class above it, so its fuel is never reached | what a read sees is the closure's | every program ends with one state; `heads/one_head_two_numbers_of_parts` and `equations/class_reaches_itself` | **proved** (necessary/Closure.v) |
| `through_the_imitation_closes_like_pairs` | moderate, small model | meeting a class through its imitation loses no equality | `THROUGH=1`, every program alike | prove |
| `one_equation_per_value_is_least` | moderate, graph connectivity | the cost row | | prove |
| `rests_with_one_head` (fixpoint/lemmas/Assembly.v) | moderate: the meetings owed of `necessary/Classes.v`, with a meeting of two heads discharged by the conflict it meets, then an induction over the steps of a run, which `reached_met` lacks too | the premise `one_head_each` of `propagation_ends_alike` | `one_head_each` on every state at rest of `holes.sh`, the `rises` premise | prove |

**Layer 3: trials.**

| Statement | Hard | Guards | Search today | Choice |
|---|---|---|---|---|
| `trial_holds_its_frame` | moderate | nothing is done twice; the trial decides for its frame | every state | prove |
| `trial_given_back_or_kept` | moderate (`undo_restores` over the engine) | a failed try leaves nothing | every machine a set-aside trial gives back | prove |
| `trial_ends_alike` | easy from layer 2 restricted to a trial | a search's answer is the program's | | prove |
| `holds_to_end_kept_last` | trivial | the next candidate is tried | | prove |

**Layer 4: the explanation.**

| Statement | Hard | Guards | Search today | Choice |
|---|---|---|---|---|
| `explanation_is_the_run` | easy | the explanation explains this run, up to the sources it keeps beside it | | prove |
| `roots_order_free` | by construction: the explanation takes one order (`explaining_step`) | the error is the program's | every named program explaining | holds by the definition of `steps` |
| `error_order_free` | easy from `roots_order_free` | the same | | prove, once the above is |
| `explains_every_refusal`, `explains_only_refusals` (necessary/Explanation.v) | moderate to hard: the explanation can leave more groups stuck than the run | the explanation reports an error exactly where the run refuses | every end of every named program explaining | the set (`NECESSARY.md`) |
| `sources_commute` (necessary/Explanation.v) | moderate: no step copies another thing's sources | what a binding keeps | every pair of task steps, explaining | left out: an explaining state steps to one state at most (`explaining_steps_one`, necessary/ExplainingSteps.v) |

**Necessity.v**, the small models: all eleven are **proved**, each as
`name_holds` beside its statement, with no assumption. An order is
total there as `lt a b = false -> lt b a = false -> a = b`: the form
`a <> b -> lt a b = true \/ lt b a = true` gives only that two elements
are not not equal, which is no equality without an axiom.

The order to prove them: Necessity.v; the trivial and easy ones of each
layer; `propagation_ends_alike` by its fixed point; `alike_steps_alike`;
`every_order_ends_alike` by induction over barriers;
the trials; the explanation once the search holds it.

## What is assumed, and who makes it true

| Assumption | Who makes it true | Where it is used |
|---|---|---|
| `shape_of` and `rebuild` agree: a value is the hole or the head over parts its shape says (`laws`) | the language's `Solution` | the tell, `HeadOf`, settling |
| each fact's join idempotent, commutative, associative; nothing above a final value; a fact read whole joins from its least value and never refuses (`value_laws`) | the net checks the first two and the least value on the values it meets; the author promises the rest | layers 1 and 2 |
| the language's equation is an equivalence read by the two classes it joins, agrees with taking apart, and only rises (`equation_law`) | the language's author; the net checks it on the language's real equation, on the values the measure meets: each equation run again with its two sides swapped, and with each side replaced by its class's canonical member, to the same end and the same closure; of two accepted, `a = b` and `b = c` in one class, `a = c` run and accepted; each pair of one head run against its parts run one by one, accepted exactly where all of them are; each equation that ended run again at the end of its definition, to the same end | the fixed point: an equation task read by its classes (`holds_task`), `closed_tell`, `closed_ret` |
| a question's join of answers commutative (`laws`) | the default join, or its author | rounds, `Require` |
| the orders by structure strict and total (`laws`) | `#[derive(Identity)]`; the net checks no two data it orders are alike | the order of choices, settling a class of `Other` values |
| each fact rises finitely often (`improves_finitely`), as `every_order_ends` assumes in Wakes.v; so does each round's answer (`rounds_rise_finitely`); a run reaches finitely many questions, actions and holes (`finitely_many`) | a feature's author; where it fails, the bound refuses | `every_order_ends` |
| a rule is a function of what it was given | `prog` by construction: the engine sees only its verbs | every theorem over rules |
| a rule's run reaches `SettledValue` and `WholeValue` only as an action | the Rust, by the `Acting` token; Engine.v lets any task wait on them, and a question's rule that does so is refused as stuck | layer 2 |

## What Engine.v leaves out of Design.v and Machine.v, and why

- **Design.v's relations** (`run` and the seven of DSimulate.v): one
  model. A relation proved and a machine run were two models with no
  theorem between them.
- **The surface no crate uses** (the rows marked "no user" above): what
  is not asked for does not exist, and every case of `steps` is a case
  a proof pays for.
- **Numbers as data.** Machine.v codes holes, facts, questions and
  actions as `nat` with Cantor pairs (`hole_of`, `act_run`,
  `part_name`). Engine.v types them (`hole`, `fact`, `action`, …), so a
  part's name is a constructor and nothing decodes it. The search's
  language maps its integers onto them.
- **The roles of a question's code.** Each is a verb with its own type.
- **Holes named by place** (`hole_of`, `NewCell`): a hole is named by
  description, a part by its hole.
- **`AtLeast` of a hole** (`hole_entails`, `compare_sides`): no reader;
  a hole is read by its head.
- **`Each`, `Handles`, `Took`, `taken_up`**: no user.
- **The trial opener**: a choice is an action of a later stage; the
  barrier opens its trial with the choice's run as its body.
- **The log `said`, `steps`'s counter**: no step reads them.

## What is left to write in Engine.v

- The catalogue and the seven programs that read a fact whole, on
  Engine.v.
- A block given as having left (`conductor`'s `answered` in Machine.v),
  where the memory needs it.

## The files that go

Each goes once `Engine.v` proves what it did, by the statement named in
the tables above:
- `Design.v`, `Model.v`, `Machine.v`, `Observations.v`, `Assumptions.v`;
- every `D*.v` but `DCost.v`, which is a small model and stays;
- `rules/` and `machine/`, Machine.v's proofs and checks;
- `search/Extract.v`, to extract `Engine.v` in its place;
- `conduct/`, `catalogue/`, `boundary/` and `cost/` where a file
  imports `Design.v`: each is ported to `Engine.v` or goes with it.

## How far "least" holds

- **Over every design.** The state, the record per answer, the key, what
  waiting keeps, the join's law, and what a rider must be given. These
  are minimal-realization arguments (Myhill and Nerode): two histories
  that some later step tells apart must leave any system in two states.
- **Relative.** The verbs, the reads and what a language gives are
  least relative to two things:
  - the grain of an operation: one tell or one read;
  - the capabilities rules must have: an answer a listing dispatches to
    the most precise rule (Laws.v), and a search that backs out.

  At a coarser grain one operation could do everything. Against another
  set of capabilities, the design would be another language.

## Design.v and Machine.v, until Engine.v replaces them

What follows is the record of the two old models, and of the theorems
proved over them, which `Engine.v` is to prove again.

### Rows proved in the other parts of the proof

These are proved in `conduct/`, `disk/`, `terms/` and `rules/`, over
`Design.v`; each README there has its full table.

| Part | Criterion | Status | Theorem (directory) |
|---|---|---|---|
| the order of blocks a conductor runs | the order changes nothing | not a part: a policy over cost | `every_conductor_ends_alike`, `ordered_never_waits`, `done_iff_grounded`, `stuck_has_stuck_need` (conduct) |
| any number of threads, joining between blocks | the same store as one thread | relative (cells by occurrence) | `sound_stores_end_alike` (conduct) |
| a final fact | what is finished does not change | over every design (`final_is_kept`) | `final_is_frozen` (conduct) |
| for each look, the answers whose record holds it, kept across runs | a change of one line redoes almost nothing, at a cost that follows the change | cost only in meaning, but held: derived when read, it costs the whole program | `judging_reads_every_entry`, `index_finds_exactly_the_redone`, `redone_cannot_be_reused` (conduct) |
| a record on disk: the question's key, each look by value with what it found, each inner question's key and answer, the answer in canonical numbers | an answer given again is the one computed, across runs | over every design | `each_look_is_needed`, `judged_through_names` (disk) |
| a record names inner questions by key, never by a pointer to their records | evicting changes no verdict; judging costs no more than running | over every design | `evicting_an_inner_record_changes_no_verdict`, `judging_costs_no_more_than_running` (disk) |
| two processes on one store | a merge in either order gives the rule's answer | relative (each record final when written, whole, with the version in its looks) | `answer_is_decided_by_looks`, `merged_in_either_order`, `unsound_record_breaks_the_order` (disk) |
| a kind says its outline, its parts each with the number of variables it stands under, and the part a use computes on | evaluation, read-back, comparison, rewriting and scope derived with nothing more written | relative (the engine sees a kind only through `map`) | `slots_are_forced`, `used_is_forced`, `used_must_be_exact` (terms) |
| what the engine derives is right for every kind | read-back of what a term comes to gives the term; comparison part by part is sound and complete | over every signature | `quote_eval_identity`, `quote_closure`, `alike_quote`, `quote_alike` (terms) |
| a mention of a cell carries a term for each variable of its scope | a call reaches a hole made under its binder | over every design | `contextual_commutes`, `call_reaches_a_hole_through_its_mention` (terms) |
| a kept answer's open cells are parameters: a template, their count and their types | an answer found again is the answer there; two askers share no hole | relative to opacity | `kept_is_the_template`, `taken_again_is_answered_again`, `askers_share_no_hole`, `taking_again_is_reading_through` (terms) |
| a step is taken only where asked, never where a value is made | a limit only refuses; cost follows what is read | over every design | `made_eagerly_never_answers`, `asked_answers`, `made_eagerly_pays_the_unread_part` (terms) |
| an index in a term, a level in a value; a canonical term and a value with closures | equal by shape, and a step costs what it reads | over every design | `terms_stay_where_moved`, `canonical_pays_the_body`, `closures_are_not_canonical` (terms) |
| the canonical key as a function of terms: cells, names and variables numbered by first appearance | answers kept across runs, by shape | over every design | `canonical_renamed`, `canonical_translated_back`, `data_hides_it` (terms), with `found_wherever_it_stands` (Canonical) |
| a veto is decided when it runs, never kept | a restriction only refuses; a relaxation only admits | relative; proved over the design before settling (845efcf1). With settling the claim is about the verdict once every check has settled, not yet proved | `restriction_only_refuses_design`, `common_answers_agree` (rules) |

### Proved for a model of a part

These theorems are proved over a small model of one part, not over
`Design.v`. Each says what any system with that part must do. That
`Design.v` is such a model is argued, not proved; the argument is the
last column.

| Family | Files | The model | Why `Design.v` is one |
|---|---|---|---|
| waking in any order | Wakes.v | a store that joins, checks as monotone functions from the store to what they tell, steps in any order | a fact's `improve` is the join; a kept check run by `checked` tells what its question's rule tells; it is monotone because it reads facts only by `AtLeast` and `Final` (Monotone.v) and what a run throws away settles. Attempts holding checks back are `held_back` steps |
| what waiting keeps | Waiting.v | facts that join, checks as black boxes on one fact | **waiting in place is proved over the design**: a check kept until its fact is told ends where telling first and checking after ends (`waiting_is_in_place`, DWaiting.v). That any system must keep the check, its fact and that it has not run stays argued: a `pending` holds each |
| monotone by construction | Monotone.v | readings `Need`, `See`, `AtLeast`, `Now` over facts | `Final` is `Need` of a sealed fact, `AtLeast` is `AtLeast`; the design has no `See` and no `Now` (`only_final_gives_values`, `at_least_is_needed` are over the design) |
| joins and cycles | Joins.v | a join on answers; rounds from an assumption | `tell_fact` joins by `improve` into what is known; `rounds_found` and `rounds_again` are the iteration of `cycle_answer_is_least`, with `join_of` and `assumed` |
| laws and declarations | Laws.v, Declares.v | rules as patterns over two kinds, listed in any order | `rule` in `Design.v` is the dispatch; rules/DRules.v writes it from a listing over the design (`rule_of`) |
| records and cutoff | Records.v, Cutoff.v, Persist.v, Lower.v, DCost.v | a rule as a decision tree of looks | **proved over the design**: the record of the items read is sound (`reuse_is_sound`), and so is the record with cutoff, where each inner question is found again and nothing is asked of what its rule read (`cutoff_is_sound`, on `simulate_found`, DCutoff.v). That no record does with less: two states that differ in any item are told apart by a program (`readings_separate_store`, DForced.v). The lower bounds on what a check reads stay argued |
| the key | Canonical.v, Persist.v | a question that mentions variables, read through their order of use | **proved over the design.** A question names the variables it uses (`Ruled q uses`) and its rule runs on their view; its key is its kind and the whole binding of each variable of the view (`key_of_injective`); two asks that make one view give the same outcome wherever their variables stand (`found_wherever_it_stands`, DKey.v). Forming the view reads each used variable once, the lower bound of `key_reads_every_used_variable` |
| parts handed back | Parts.v | a rule answering part by part; a rider over it | a part's question and puts are an `Ask (Ruled q)` under `Put`s; the rider is another question's rule |

`DSimulate.v` holds the one simulation the coverage, needed-reading,
reuse and attempt proofs are instances of (`simulate`). `DCore.v` holds
what a run does to the state (`extent`, `grows`, `undo_restores`,
`told_stays_told`).

### The machine: the design run in any order

`Machine.v` runs the design's surface (the verbs, questions, puts and
declarations of `Design.v`) with nothing run again: a task that cannot
go on is blocked where it stands, each attempt, trial, round and block
is a group with its own layer of the store, and a group takes a step of
its own only where nothing inside it can move. A choice is the least
stage, then the earliest place. Inside a round, what is told of a fact
made outside it stays the round's until the round is kept, and no read
sees it before, so no read sees less after a step than before. A body,
and a block's question, answer their group only from the group itself:
one a trial took waits until the trial is kept or gives it back.

An action is a question's code the language reads as one (`role_of`):
a check of it posts it, and it runs once in the group it is posted in
and in each group inside, a group that lists it or one around it taking
no step for it; the equation the machine posts where two values meet at
a hole is posted the same way. The Rust engine posts an action by its
key, the action on its view, as `Machine.v` lists it by its key and the
answer its check requires; the search's language makes the answer part
of the action, so the two name the same posts. A code may also be read
as whether any of the holes it names is filled (`AnyFilled`), which the
Rust engine reads after a `Watch` of each hole. A hole's description
(`luminus_rules::hole`) is not in `Machine.v`: Design.v's surface, which
the catalogue builds against, has no value a hole is made with. It is
kept in the space that made the hole and goes with it, as the holes a
group made are, which is all that orders could tell apart. The memory's
posted actions are not in the proofs either: they are in
`rules/Memory.v`, which `rules/check.sh` does not reach today.

The Rust engine also opens an attempt in the order of the source
(`Order::Source`): of its tasks that can step, the one at the earliest
place steps. That is a choice of `pick`, which every order theorem
already covers. Such an attempt logs the conflict that fails it, as a
try's is logged. The log is no part of `alike`, and no step reads it, so
the theorems hold as they stand. The attempt's refusal stays
`taken_back`: a refusal that named the first conflict would follow the
order for an attempt of the engine's own order, and is a value its
waiter reads.


from: a set that many rules add to. A barrier with no item left inside
it freezes every such fact its tasks wait to read (`Final`), all at once,
each by the innermost group on the reader's line, but rounds, told the
fact on its line to its frame, at what was told of it or else the value
it starts from (`held_whole`), and gives each reader that value. The proofs hold for any starting value; the
join's identity is the one that makes a fact nothing told read as one
told it, and the Rust engine checks that law on the values it meets. A write that then moves what the group sees of the
fact, a tell or a kept group's join, leaves the fault as the only step
(`enabled`, `faulted`): the run ends with Root alone, and the log names
the fact, the group that froze it and the group whose layer moved it.
Whether a run faults follows the order where a conflict can drop the
writer first: the search has a program that faults in one order and is
refused in another. So the theorem for freezing is quasi-confluence:
two runs that end without taking the fault end alike. It is proved by
tiling the steps of tasks and groups with the fault check left out
(`does`): two of them from a reached machine meet again within one step
each, and a run that never takes the fault is a run of them.

The Rust engine (`compiler/crates/luminus_machine`, `freezing.rs`)
freezes as Machine.v does, and differs where its structure makes a
condition hold by itself or a scan cost the size of a space:
- Only a block's fact can be read whole. The engine holds a hole final
  at any value it holds, so a `Final` read of a hole steps as soon as
  the hole is filled, and no freeze is left for it to wait on.
- Of several facts one space may freeze, it freezes the least by kind,
  then by the word of the form; Machine.v the greatest code. Any order
  the facts fix serves the proof. A form that interns itself has the
  word of its interning, which can follow the order of the run: two
  facts of one kind, with such forms, read whole in one space at once,
  may then be frozen in either order.
- The fault ends the run where it stands: `run` gives `Faulted`, and
  `Machine::fault` names the fact, the space that froze it and the space
  whose layer moved it, each by its place. Machine.v leaves Root alone
  and puts `FedBack` in the log. No step reads either.
- `moved_frozen` is not a scan of every frozen fact at every state. Each
  fact keeps the spaces that froze it, and the engine checks, after each
  step, the facts whose layer the step changed, and at a round kept,
  those told inside it. What a space sees of a fact changes only so: a
  layer it sees changes, or a round kept shows what it held back. As in
  Machine.v, a kept space whose later join conflicts moves nothing,
  since the check comes after the whole step.
- A task waiting to read a fact whole is listed, as it is counted, on
  each space that may freeze the fact for it: from its own space out to
  the fact's maker, those that are told it on their line to their frame,
  but rounds. A space reads its list, not every task inside it.
  `Machine::audit` holds the list to the scan at every quiet state.
- A run that read a fact whole is not kept by the memory: the value
  depended on the space having settled, which no record can check where
  it is taken. Machine.v's `replays` holds with freezing in, but a
  freeze is a group's step, not a step of the run's task.

`machine/quick.sh` checks it in about a minute and a half: every case
of the catalogue against `Design.v` (143 alike; 17 where `Design.v`
waits and the machine refuses the block and names what it waited on; 2
explained), every counterexample found so far in every order, about
4,000 systems of the search's families and a random search, each in
every order, comparing verdicts with `Design.v` and checking every
invariant below on each state, about a million, and on every machine
a set-aside trial gives back. Seven programs read a fact whole, each in
every order: a total after three writers, a write after the freeze that
changes nothing, two that move the total (both fault in every order),
one beside a conflict (faults in one order, refused in the other), a
trial that reads its frame's total with its own, and a total read before
a choice of its own space (refused as stuck). Local confluence is
checked on the pairs of steps that reach no moved frozen fact.
`rules/check.sh` builds the proofs against Machine.v, in about a minute
and a half.

The theorems of this table are of Machine.v as it was at `f141ee57`,
where a hole was a cell filled once. Since the holes became a store of
equations, `rules/check.sh` builds to `rules/Alike.v`, with `alike`
restated over the store: a layer's owned facts by their latest value,
its equations as a multiset. `rules/Respect.v` stops at
`layer_of_alike`, the first lemma that reads a layer whole. What the
store gives is proved in `rules/StoreOutcomes.v`, and its fuel is
enough for every unification (`unify_fuel_enough`). The search checks
on every state it reaches that alike machines step alike, that the
layers of every chain agree as a step ends, and local confluence, on
every program of the holes' store by hand and at random, with
attempts, trials and rounds nested (`search/README.md`, "The holes'
store"); nothing fails. `rules/README.md`, "The holes' store", says
what is left.

| What | Theorem (file) | Rests on |
|---|---|---|
| alike machines step alike, for every rule, the freeze and the fault in | `alike_step` (rules/Respect.v) | nothing: closed |
| two runs that end without taking the fault, end alike, for rules where no question assumes anything of itself (later stages, items and trials in) | `ends_alike_unrounded` (rules/Closing.v), from local confluence of `does` (rules/DiamondTasks.v, rules/DiamondGroups.v) and the tiling lemma (rules/Tiling.v); no run is asked to end | the invariants of a reached machine, admitted in rules/Invariants.v |
| two runs that end without taking the fault, end alike, for every rule | `ends_alike` (rules/Closing.v), the cases of a round kept as its rule answers in rules/DiamondRounds.v | the same invariants |
| such rules reach no round | `reached_unrounded` (rules/Unrounded.v) | nothing: closed |
| two tasks never make one hole, and none makes a hole made already: two runs of one question at once, on any threads, make and fill holes apart | `holes_made_once` (rules/HolesMadeOnce.v), from `places_fresh` | the invariants of a reached machine (`reached_full`) |
| the invariants of a reached machine | `reached_wf` and the others (rules/Preserved.v) | 7 step lemmas, admitted: a group cleared, kept or resumed, and a trial opened or given back; the freeze and the fault are proved (`gstep_freeze`, `step_fault`) |

### Not proved

- **The late write in every order or none.** It does not hold: a write
  that moves a frozen fact beside a conflict that drops the writer
  faults in one order and is refused in the other (search, "a write
  after the freeze beside a conflict"). It would hold where nothing can
  drop a writer, which no rule can promise.
- **The invariants of a reached machine, in seven steps.** rules/Preserved.v
  proves them but for clearing, keeping and resuming a group and for
  trials. The search checks every invariant on every state, but for the
  clauses about hole names (`places_fresh` clauses 3 and 4,
  `holes_apart`) and those about a task's continuation (`terminal_shape`,
  `waiters_shaped`), which compare cell codes and closures.
- **Which conflict a refused block's log names first** follows the
  order the machine runs in; the verdict does not.
- **That a run ends.**

- **A refused block does not say what conflicted.** A block's rule is its
  try, an attempt, and an attempt gives its continuation one fixed
  refusal for any conflict of its body. The subject, the value and the
  place the stop carried end there: the block's verdict says it was
  refused by a conflict and nothing else, and nothing is left in the
  store (#1038: a block that tells one fact 5 and then 6). The design
  owes a way for that data to leave that no rule can act on.

- **That `Design.v` is a model of each part proved over a small model.**
  See "Proved for a model of a part": records and the key are proved
  over the design; the others are argued.
- **Two asks of one key from one place, in `run`.** `run` answers a
  question again rather than taking it from the store, and a cell's path
  names the asks above it by key, not by occurrence; so two asks of one
  key from one rule make cells of one name, where every take should get
  fresh cells (terms/Kept.v). Naming an ask by its place among its
  asker's steps, as a cell is, closes it.
- **What cells a value mentions.** One function from a value to the cells
  it mentions, a parameter of the design like `improve` and `final`, at
  one price: the signature of every relation and theorem changes, and
  every peer ports once. It would buy three things: refusing at its first
  ask a rule that tells a name a value mentioning a hole of its own run
  (today it is refused at its second ask, which makes another hole);
  `answered_once` for rules that make holes, up to the names of the holes;
  and terms/Kept.v over the design. The real elaborator keeps the first
  by its order (a member's type is told whole, after its unknowns are
  settled, #1036), and every made-once case of catalogue/ tells a name
  only a value with no hole in it (#1038).
- **`answered_once` with checks.** For checks kept and settled within the
  run; holes wait on the cells-of-a-value parameter above.
- **Every effect with checks kept.** `every_behaviour_is_a_program` and
  `every_keeping_change_is_made` hold on a store with no check kept; with
  checks kept, a tell also wakes them, which the waking rows describe.
- **A kept answer taken again with fresh holes.** `asked_again`
  (DFresh.v) is proved, but it is empty for holes renamed by place. Its
  hypotheses ask the renaming of places to commute, at every place, with
  beginning a rule and with a step on; `[1]` is a step on from both `[]`
  and `[0]`, so the only such renaming is the identity
  (`moved_is_identity`, DFreshInstance.v). So a hole is renamed only
  through its block's key, and the theorem says nothing of the same
  question asked at two steps, or under two stacks of questions open.
  Closing it relates places only on the subtree the question's run
  reaches.
- **Restriction and relaxation over the settled verdict.** Proved over
  the design before settling (845efcf1), not over `settled_verdict`.

### The root's theorems over the machine

What each theorem printed by `Assumptions.v` becomes where `Machine.v`
runs the design. Nothing is ported yet. Kinds:
- **stands**: about the surface, the store, the joins, the records or a
  small model, with no run of `Design.v` in it;
- **restated**: about running, and true of the machine; the line gives
  it in the machine's terms;
- **goes**: about something the machine does not do; the line names
  what takes its place, if anything;
- **reuse**: a theorem of the memory, treated after the table.

| File | Theorem | Kind | Over the machine |
|---|---|---|---|
| Records, Cutoff, Persist, Lower, DCost, Canonical | `record_is_forced`, `absorbing_implies_cutoff`, `chain_space`, `cutoff_is_forced`, `cutoff_reuses_more`, `answer_read_is_maximal`, `handle_is_not_a_read`, `keeping_is_a_policy`, `key_is_forced`, `merged_reads_miss_reuse`, `check_reads_every_item`, `restoring_writes_every_change`, `cutoff_finds_every_inner_answer`, `key_reads_every_used_variable`, `positions_miss_it`, `translated_back` | stands (16) | records and keys over small models |
| Joins, Laws, Declares, Parts, Monotone | `cycle_answer_is_least`, `cycle_rounds_are_forced`, `order_free_iff`, `told_twice_iff`, the six of Laws.v, `answered_is_forced`, `otherwise_is_a_rule`, the five of Parts.v, the four of Monotone.v | stands (21) | joins, listings, parts, reads over small models |
| Waiting, Wakes | the seven of Waiting.v, the four of Wakes.v | stands (11) | models of waiting and waking; over the machine, `ends_alike_unrounded` (rules/Closing.v) |
| Design, DCore | `at_least_reads_up`, `fact_of_code_code`, `conflict_stays`, `improve_least` | stands (4) | the joins and the codes |
| DKey | `key_of_injective`, `path_of_code_code`, `asked_twice_names_alike_holes_apart` | stands (3) | the machine names cells by `cell_name` |
| DNeeded, DPuts | `each_put_is_the_one`, `puts_exact` | stands (2) | a put's edit; the machine's `entered_put` is `enter` written again, and should call it |
| DCore | `extent` | restated | a put's or a question's `Back` frame gives back the scope, contexts and questions open it held |
| DCore | `grows`, `told_stays_told` | restated | along a step that drops no group, what each group sees of a fact (`held`) only goes up its join |
| DCore | `undo_restores` | restated | a dropped group leaves every layer outside it as it was |
| DWork | `tell_writes_one`, `undo_takes_back_what_was_written` | restated | a tell adds at most one entry to one layer; a dropped group's layer goes whole |
| DPersists | `reading_later`, `tell_later` | restated | a read that answered answers alike from any machine whose groups see more (rules/DiamondTasks.v) |
| DCoverage | `readings_decide` | restated | machines `alike` take alike steps (`alike_step`, rules/Respect.v) |
| DExact | `at_least_is_needed`, `only_final_gives_values` | restated | without `AtLeast`, no task tells a fact absent from one not final: `Final` is blocked on both |
| DNeeded | `needed_look`, `needed_tell`, `needed_new_cell` | restated | a task that never makes a reading cannot tell apart machines that differ only in what it sees; without a tell no layer changes; a step that makes no name keeps the place |
| DKey | `found_wherever_it_stands` | restated | a question's task (`entered`) depends on its key, its view and the questions open, not on the asker's place |
| DBlocks | `blocks_keep_to_themselves` | restated | a task changes no layer outside its frame's chain, and a tell of another block's fact fails |
| DHeadline, DNet | `every_behaviour_is_a_program`, `runs_keep`, `every_keeping_change_is_made` | restated | over tasks: each change of the store a task makes is a tell it was allowed (`made_here`) |
| DForced | `readings_separate_store`, `state_is_forced` | restated | each part of a task and of a group is read by some step; to be proved, not only restated |
| DChoosing | `a_default_needs_its_stage`, `a_default_told_where_written_conflicts`, `the_stage_orders_what_the_text_does_not` | restated | the same programs on `run`: items are chosen by stage, then place |
| DEffects | `answer_alone_is_not_enough` | restated | the same program on `run` |
| DChoosing | `mark_is_read` | goes | no mark: a tell is judged by its frame's group (`made_here`) |
| DSimulate, DCutoff | `simulate`, `simulate_found` | goes | the induction over the seven relations; the machine's tool is the diamond (rules/Diamond.v) |
| DBounds | `budget_only_refuses`, `caught_bound_changes_an_answer` | goes | `run` is itself the evaluator with fuel, and no attempt catches a bound |
| DWaiting | `never_bounded`, `waiting_is_in_place` | goes | no bound stop; a blocked task is its continuation, so waiting is in place by construction |
| DKept | `every_part_of_a_kept_check_is_read` | goes | no check is kept and run again: a check is a task |
| DUnique | `kept_apart`, `start_apart`, `settled_apart` | goes | owed in its place: no two groups share a name (`gid`), groups being named by place |
| DFreshInstance | `moved_is_identity` | goes | with DFresh's place laws |
| DReuse | `reuse_is_sound`, `cutoff_is_sound`, `memory_asks_again` | reuse | below |
| DOnce | `answered_once`, `answered_once_asking` | reuse | below |
| DMemory | `asked_alike`, `answered_once_by_key`, `cutoff_by_key` | reuse | below |
| DFresh | `asked_again`, `renamed_runs_alike`, `taken_again` | reuse | below |
| DEffects, DKept | `answer_and_change_suffice`, `told_is_not_in_the_store` | reuse | below |

Counts: 107 printed; 57 stand, 25 are restated, 12 go, 13 are reuse.

**The memory over the machine.** The rule an implementation follows to
reuse an answer. Nothing checks it yet but the argument below; the
implementation's test against the machine (the same programs, with
reuse and without) is what will.

An answer is what a question's task returns to its `Back` frame. A
record of it holds:
- the key: the question's kind and view;
- each read the run made, with what it answered and the group whose
  chain it was read through;
- the contexts in force it read;
- each question it asked whose key was open, with the value assumed:
  the answer depends on those, and on nothing else of the stack;
- what it told, each tell with its fact and value; and the cells it
  made, named relative to the place the question was asked at.

When a record is made: once the question's run has finished whole, its
answer returned and every task it spawned ended (its checks passed, its
attempts closed, no item of it left to choose). Before that, the answer
is not the whole of what the question does: a check still running may
yet fail. A question that asks itself is recorded once its round is
kept.

Where a record is taken: where the same key is asked, in a group whose
chain contains the group each read was read through, with the same open
keys holding the same assumed values, and none of the record's groups
dropped. It is not taken where its key is itself open: there the
question answers from what it assumes.

Why it is sound:
- Every read the machine answers is a threshold read (`AtLeast`,
  `Final`, the scope, the contexts, the questions open), and what a
  group reads of a fact only goes up while the group stands, also inside
  a round, where a read leaves out the round's provisional tells. A
  group whose chain contains the reading group reads at least as much.
  So each recorded read answers alike where the record is taken, and the
  run, done again, would take the same steps: taking the record is doing
  it again.
- Taking it does its tells again, by the machine's tell, in the asking
  group, with its cells renamed to the new place; a conflict met there
  is met as it would be by running it.
- Dropping a group ends every record read through it.

### The design and the Rust code

| Rust (`engine.rs`, `derived.rs`) | Design.v |
|---|---|
| `Cx::ask` of a question a rule answers | `Ask (Ruled q)` |
| `Cx::ask` of a fact | `Ask (AtLeast f v)`, `Ask (Final f)` |
| `Depth`, `TypeAt`, `ValueOf`, `InForce`, `NewCell` | `Depth`, `TypeAt`, `ValueAt`, `InForce`, `NewCell`, on the rule's view |
| the step of a refined variable (`taken`), `Unfold` | `KnownAt` |
| `Cx::tell` of a fact | `Tell` |
| `Cx::tell` of a question a rule answers (a check) | `Check` |
| `Cx::scope` with `Bind`, `Define`, `Refine`, `Context` | `Put` |
| `Under` | a replay of `Bind`, `Define` and `Refine` (`puts_exact`) |
| `Cx::attempt` | `Attempt` |
| `Record` | `kept`, with `read` and `key` |
| `Frame`, `fail`, `close_into_parent` | `closed`, `undo` |
| `Law::Every`, `Question::join` | `law_of`, `join_of` |
| `Question::assumed`, `How::Leaned` | `assumed`, `rounds` |
