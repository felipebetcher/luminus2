# A bounded search of the design for counterexamples

## Engine.v's programs (`holes.sh`)

`./holes.sh [PREFIX]` extracts `../Engine.v` (`EngineExtract.v`), builds
`holes.ml` against it and runs every named program, each a file of
`compiler/crates/luminus_machine/tests/reference/programs/` (its README
says their language): the holes, the
imitation, the barrier, trials, rounds, decided holes, facts, two and
three blocks, holes named by their makers (`makers/`) and equations
through holes they make (`equations/`) in every order, then 200 random
programs of three holes checked against an independent unifier (`DRAWS`,
`SEED`). States alike are merged by a fingerprint: lists as multisets, a
layer by its latest value of each fact and its equations by their
closure, the pairs a tell met left out, as no read sees them. Each
program must:
- end as expected, and alike in every order: block 0's verdict or the
  fault, every other block's verdict, and each fact Root holds;
- leave each block that answers with one store in every order: each
  hole its group made, settled, at the step it leaves (a refused block's
  store is the top of its lattice and is not read);
- from every state it reaches, reach one end, but where it faults:
  every two steps meet again, at the latest at the end, which for a run
  that ends is local confluence (Newman);
- be well formed in every state it reaches (`well_formed`, Engine.v).
`SHOW` prints every ending, `PATHTO=fault` the path to the first ending
that starts so, `UNMET=1` the first state that reaches two ends, `TRACE`
one order step by step. The search alone takes about 6 seconds; with
every statement below, about 40.

The programs that read a hole as it is (R1 to R5), every value of a
class (V1 to V6, IM1, IM1x, I2), whether any hole is filled (F1, F2, C4)
and a hole at least a value (5c) read what Engine.v has no verb for, and
are not ported. Where Engine.v's rules differ from Machine.v's, the
expectation follows Engine.v and the program says so:
- a class with a head settles at its head: `settled/at_its_head`,
  `settled/at_its_head_in_attempt`, `settled/imitation_read_through`,
  `settled/part_of_pairs`, `settled/part_after_joining`,
  `imitation/part_holds_two_numbers`, `imitation/part_of_two_numbers_told`,
  `choices/settled_read_waits_for_default`,
  `choices/default_settles_over_propagation` and
  `decided/bound_to_hole_settled_at_head` settle at 4, where Machine.v
  settled at the least by text, next(3);
- two makers side by side that each made and told a hole fault, whether
  or not the frame made it too: `makers/two_attempts_make_hole_two_values`,
  `makers/two_attempts_make_hole_two_lists` and
  `makers/two_attempts_and_frame_make_hole` end at `OneHoleTwoUnknowns` in
  every order;
- a decided hole is read by its decision, and its class is any class:
  `decided/class_of_two_heads_refused` is refused (its class holds Nat and
  List(Nat)), `decided/told_what_rule_decides` answers Nat (a tell of the
  value its rule decides), and `decided/told_other_than_rule_decides`, a
  tell of another value, is refused; two decisions of one hole are a
  conflict of the innermost group whose view holds both: in one group the
  group is refused (`decided/two_decisions_refused`,
  `decided/two_numbers_decided_refused`), and a frame's decision fails an
  attempt that decided otherwise, whether the attempt decided first, the
  frame did, or the attempt was kept first
  (`decided/attempt_decides_otherwise_fails`,
  `decided/attempt_decides_otherwise_before_barrier`,
  `decided/frame_decides_after_kept_attempt`,
  `decided/frame_decides_after_barrier`).

The language of the programs gives facts: fact `f` is block `f / 10`'s;
by its last digit it rises over the atoms 0 to 9 by the greatest, final
at 9 (0 to 4), is told once (5 to 7), or is read whole, a set joined by
the greatest from 0 (8, 9). A block's rule that opens its try as its
first step answers what the try comes to (`try_`). Questions 80 to 89
stand at their code, as a question about a node of the source does;
every other question at no place. The programs:
- `facts/`: a block's facts told, read at least a value, read final,
  read whole and frozen (`facts/read_whole_then_told` faults `FedBack`),
  told twice and three times once (a conflict), asked from an attempt
  inside the try, told of another block (a conflict), told beside two
  tells of one hole in either order, so that two states alike hold the
  hole's tell in different layers
  (`facts/tell_beside_attempt_in_either_order`);
- `blocks/`: two blocks and three. A block reads another's fact once it
  has left; a block's holes and posts end with it, so
  `blocks/head_not_taken_apart_beside_block`,
  `blocks/head_not_taken_apart_in_try` and
  `blocks/one_description_in_two_blocks` answer `next(3)` whatever
  another block tells, `blocks/action_runs_in_each_block` runs its action
  in each block, and `blocks/fact_holding_hole_read_by_other_block` reads
  a fact whose value held a hole as its block settled it;
  `blocks/each_reads_other_fact`, two blocks that each read the other's
  fact, ends with neither;
- `barriers/stuck_check_beside_trial_in_try`,
  `barriers/stuck_check_beside_trial_in_block` and
  `barriers/trial_inside_trial_stuck`: a barrier in a trial, with a check
  of its block stuck beside the trial's frame and a second block that
  tells, attempts and leaves beside it; in the second the frame is the
  block's group, in the third a trial opens inside the trial;
- the other programs of `barriers/`: a barrier beside other blocks' work.
  `barriers/three_blocks_read_settled` has three blocks, each with a
  barrier; in `barriers/settled_read_beside_other_block_fact` a barrier
  waits beside a read of another block's fact until that block leaves; in
  `barriers/default_trial_beside_other_block` a block's default opens a
  trial in its frame while another block's barrier decides; in
  `barriers/settled_read_beside_other_block_cycle` another block's cycle
  is refused at its step's end; in
  `barriers/settled_read_beside_refused_block` another block's fact met a
  conflict, so its block is refused, leaves no value, and the read of it
  waits until the reader is refused as stuck;
- `sources/`: tells and reads from actions, each at a place of its own,
  so that where each thing comes from is seen: a run of a question has no
  place;
- `explanation/`: refused runs, each explained with a root. In
  `explanation/two_reads_each_meet_other`, two runs each read what the
  other then meets. `explanation/rule_refuses_itself`'s rule refuses by
  itself, and is no refusal of the engine's.
  `explanation/rule_gives_engine_refusal`'s rule writes the engine's
  refusal, `explanation/question_asks_itself`'s question asks itself, and
  `explanation/answers_failed_frame` answers what a failed frame came to:
  each block meets `GivenUp`. `explanation/fact_told_again_after_conflict`
  tells a fact that met a conflict again, after a read that rests on that
  conflict;
- `facts/clash_walked_outside_in`: a fact told in a try meets a round
  inside it, a frame inside the round and a trial inside the frame, each
  of whose views now clashes: the walk outside-in meets the round, which
  fails the try, and nothing inside it after;
- `explanation/each_refused_block_has_its_error`,
  `explanation/stuck_on_a_refused_block`,
  `explanation/error_placed_by_its_questions`: each refused block has an
  error of its own, a block stuck on the fact of a refused block among
  them, and an error placed by the questions it is met in;
- `explanation/cycle_members_each_wrong`,
  `explanation/cycle_member_reads_what_another_got_wrong`: a cycle, one
  block, whose members each go wrong on their own and each leave a root;
  and a member that reads what another got wrong, which leaves none of
  its own;
- `explanation/frame_tells_what_block_holds`,
  `alike/frame_tells_what_action_tells`: a frame tells an equation its
  block holds already, before or after the block tells it, and is kept: a
  script reads only what the store around does not entail;
- `choices/default_list_taken_apart_in_trial`,
  `decided/two_decisions_of_lists_refused`,
  `decided/two_decisions_of_lists_fail_attempt`: a trial's reader taking a
  hole of its frame apart, and two decisions of one hole over parts, in
  the block and in an attempt;
- `trials/trial_given_back_after_action`, `trials/trial_given_back_in_try`:
  a trial given back while its block, or the try around it, posted an
  action that tells; the barrier opens the trial only once the action has
  told, so its copy holds every meeting. The first sets aside a group
  whose layer holds four equations (`../fixpoint/FINDINGS.md`, cause 28);
- `trials/frozen_fact_wakes_class_tell`:
  `trials/frozen_fact_wakes_outer_frame` with a class: while choice 50's
  trial waits, the try's barrier freezes fact 8, and an action woken by it
  tells into a frame around the trial's a value an attempt inside the
  trial's frame holds a head of; the trial, stuck, is given back, and the
  copy meets what was told (cause 29);
- `trials/class_named_twice_in_frame`: a value `wrap(v)`, which no head
  takes apart and which the language's equation computes to `v`, stands
  for conversion with computation; a class's values in a frame are
  `wrap(List(List(Nat)))`, named twice on the frame's line, and an attempt
  inside holds `List(List(?r))` in the class, which a tell in the frame
  meets there (`../fixpoint/FINDINGS.md`, cause 23).

### The statements of layer 1 (`Checks.v`)

`Checks.v` writes each statement of `../fixpoint/Information.v`,
`Ends.v`, `Meeting.v` and `propagation_ends_alike` as a boolean of its
premises and its conclusion, over Engine.v's own functions; the
booleans of `covered`, `holds_task`, `covered_by_run`, `clash_free`,
`quiet`, `one_head_each` and `alike` are written there once.
`Reflection.v` proves each of `holds_task`, `alike` (with each of its
parts), `covered`, `clash_free`, `quiet` and `one_head_each` to be its
Prop, the last three under the laws; `../check.sh` builds both, so a
boolean that drifts from its Prop stops the build. `Checks.v` is extracted with
the engine. Two things come from the search: task
equality, as the same bytes (a continuation is a function), and
`well_formed`, kept once for each state reached. Each check answers that
a premise fails, which is no counterexample, or that the statement held
or broke. The run prints, for each statement and for each verb of a
template, how many it ran on, how many met the premises and how many
held, and the first counterexample with its program and the states it
reads. `CHECKS=0` runs the search alone; `COST=1` prints the work of
each program, and of each check, in words allocated.

The checks run on every program, named and drawn, running. A run is the
parent chain of a state, kept state for state, back to the last state
no task's step reached (a decision, a fault, the start): that state is
the run's `s0`. What each reads:

| Statement | Run on | Leaves out |
|---|---|---|
| `wf_start` | each program's start | |
| `wf_reached`, `wf_clash_free`, `wf_items`, `covered_refl` | every state | |
| `wf_steps` | every step | |
| `local`, `grows`, per verb | every step of a task | |
| `ends_grow` | every step of a task before its end, of the items it covers | other states before an end |
| `ends_read_groups` (proved) | the step that first reached each state, against the state of its groups and conflicts alone | the other steps |
| `meeting_grows`, `meeting_joins`, `meeting_reads_groups` (proved) | every state, the meeting each Tell or Decide task names, in the task's group, from no source and no kept group, at the depth `equated` gives | other depths, tellers and kept groups; meetings no task names |
| `start_kept` | every state, from its `s0` | |
| `rises`, per verb | each task of a state's parent, on the parent's items and on the state's; a state at rest also on its `s0`'s | other pairs of one run |
| `covered_transitive` | the same pairs, of the items of the first's parent | other pairs and items |
| `run_covers`, `left_by_its_step` | every state at rest, its whole run | |
| `completeness`, `names_are_points` | every state at rest, of the items of every state whose run starts at its `s0` | what is derivable and no state of the search holds |
| `closed`, per verb | every state at rest, the step of each task on the items of its run's states 0, 1, 2, 4, ... before the end, and of its `s0` | the other states of the run, and information no state holds |
| `rest_is_frontier` | every state at rest, each of its tasks, on the items of each state of its run that holds it | information no state holds |
| `ends_covered` | every state at rest, the steps into the states sampled for `closed` | other steps |
| `propagation_ends_alike` (and `fixed_point_alike`) | the states at rest one `s0` reaches by propagation, each against the first | pairs of two others |

`derivable` has no finite form. The items of a state reached by
propagation from `s0` are derivable (soundness, from `local`), and they
stand for it: a counterexample to `completeness`, `closed`,
`rest_is_frontier` or `names_are_points` is one where `local` holds.
`covered_by_run` reads `inside_derivably` through the groups of those
items and of what the step checked adds; a derivable group no state
holds is not read, so a failure there may be the stand-in's.

The programs of `facts/`, `blocks/` and `sources/` hold `TellFact`,
`AtLeast` and `FinalValue` tasks, and those of `decided/` `Bound`.

### The statements of `../necessary/`

On every state of the named programs, running, it checks
`alike_steps_alike` (every list of the state reversed, the steps the same
up to `alike`), `barrier_stays` and its counterpart for a group's own
step, with `beside_keeps_reads` on each step beside a barrier's decision
whose state has no fault and holds the barrier unfailed,
and `block_still_beside_barrier` at each barrier's decision,
`waits_on_is_enough`, its premise `takes_tell_stays` and the two that
prove it (`reached_structured`, `kinds_stay`, ../necessary/TakesTell.v),
`frame_untouched`; on every state, running
and explaining, `one_head_parts_one` of every group's view that has not
failed, on a class that met no conflict and whose values with a head
have one head over one number of parts, and `reached_met`
(`../necessary/Classes.v`): the same with equation tasks running, and
every pair posted on a group's chain of one head over as many parts
having its parts in one class; on every state at rest, running,
`rests_with_one_head` (`../fixpoint/lemmas/Assembly.v`): no class of two
heads outside a failed group. With `PAIRS` set, it checks `alike_steps_alike` as
stated too: each two states one program reaches that `alike_b` takes as
alike, each step of one against every state the other runs to, counted
again per case of the assembly (`../necessary/AlikeAssembly.v`): the
verb of a task's step, a group's own step, the barrier's step, the
fault. It reads `alike` as an equivalence, a class of states each
compared with the first of its class, and a step as matched where the
class of its end is among those the other state runs to, so it costs a
comparison per state and class, not per pair; every named program with
it, `PAIRS=1 DRAWS=0 ./holes.sh`, takes about 50 seconds.
`BREAK=alike_steps_alike` takes the first task out of the end of every
step, which the other state's runs keep, to show it breaks. The programs
of `alike/`, but `alike/frame_tells_what_action_tells`, set each case
beside an equation through a hole it makes, whose run partway is alike
to the same run further on, so that the case is taken from many states
alike. It runs every program again explaining, named and drawn, which
takes one order (`explaining_step`), and checks on each end that faults
`explanation_faults_as_the_run` (every running end holds the same
fault), and on each end that does not
`roots_order_free`, and for each block, against each running end,
`explains_every_refusal` (where the run refuses the block `TakenBack`) and
`explains_only_refusals` (where it answers), with
`refused_where_the_run_is` and `answers_where_the_run_does`, which they
are proved from; and on every state, for each block,
`explaining_keeps_a_root`,
`sources_commute` (two steps of tasks in either order, the two ends
compared by `alike_b`, the boolean of `alike`), `barrier_stays` and its
counterpart for a group's own step, with `beside_keeps_reads`. Once a
program has run, running and again explaining, it checks
`decision_reads_kept`: each barrier's decision against every state the
program reaches that keeps what the decision read. On every state,
running and explaining, it checks three invariants a barrier's locality
rests on: no task in Root, no group of another block inside a group's
frame, and no group of a block that has left. On every barrier's
decision of a running state with no fault, it checks the barrier's case
of `alike_steps_alike`: the state with every list reversed decides the
same; and on every explaining state, its one step with every list
reversed. `explains_only_refusals`
is checked where every block answers, block 0 and each other. A program that gives the rule 11
runs a second block, and one that gives 12 a third. Each statement prints
how often its premises held and how often it failed, and the first
failure. The drawn programs run without the checks of every state, and
with the checks of the explaining run's ends.

**The gate of the set.** A whole run (`./holes.sh` with no prefix) ends
by reading the table "The set and its checks" of `../NECESSARY.md`: each
statement of the set names the checks that test it, each of which must
exist and have met its premises somewhere, or says `none:` and why. A
statement with no check fails the run (`UNCHECKED`), so a statement goes
to a track only once a machine has failed to break it.

**Breaking a check.** `BREAK=name` breaks the check of that name on
purpose, to show it runs and can fail. For `decision_reads_kept` the
second decision loses a task inside the barrier, and so does the
reversed decision for `alike_steps_alike (every list reversed) the
barrier's step`; for each invariant
the state checked gets a task in Root, a group of block 99 inside a
block's group, or a verdict for a block that holds a group.

**What a run must answer** (`checks_answers.ml`, `../necessary/Answers.v`).
The statements above say that every order ends alike; these say what the
end is. On every step, running and explaining: a refusal returned to an
action's run, a required answer's check or an equation's run fails the
attempt or is kept there (`refusal_reaches_its_work`); a block that
answers answers its question's answer, read through its store, with no
hole (`answers_its_run`); Root's facts move only where a block answers
(`root_moves_only_by_an_answer`), and Root holds values alone, with no
source (`root_holds_values_alone`); no step beside a refusal of stuck
groups lets a task inside them step (`stuck_wakes_never`). On every end:
a block with no verdict waits on blocks with no verdict
(`undecided_only_on_each_other`); against the explaining run, read step
by step, each block that ends, in every end, is refused exactly where
its own work returned a refusal or met a conflict
(`refused_exactly_where_its_work_refused`), and each root of its
explanation stands at places of its own runs (`roots_stand_in_its_work`).
The programs `actions/refuses_after_block_answers`,
`actions/refuses_after_try_answers`, `actions/refuses_in_attempt_caught`,
`blocks/refused_by_rule_gives_no_fact` and
`explanation/root_rests_on_other_block_fact` are the cases they found.

**Where a check goes.** A track adds its checks in a file of its own,
`checks_<track>.ml`, which registers each with `add_state_check` (each
state a named program reaches, running), `add_explaining_check` (each
state of its explaining run), `add_barrier_check` (each barrier's
decision) or `add_run_end_check` (the end of each run);
`holes.sh` compiles every such file after `holes.ml` and before
`run.ml`, the run, so tracks that add checks side by side touch no line
in common.

**What the Rust's store is checked against.** `STORE=1 CHECKS=0
EXPLAIN=0 DRAWS=0 ./holes.sh` writes the reference's `store.cases`
(`checks_store.ml`): each state the named programs reach, by its groups,
what each view reads of its classes, and what each tell, decision, read
of a head, fact told and equation kept that a task of the state could
take leaves in every layer. `luminus_machine`'s store builds each state
from the same equations and takes the same cases
(`src/model_states.rs`).

### What it finds

Every named program, and every one of the 200 random ones, ends as
expected and alike in every order, every state reaches one end and every
state is well formed: 86,553 states, and 65,046 pairs of steps checked to
meet again. Every statement of the set holds on everything it runs on.
Each statement has a check (the gate). With `PAIRS` set,
`alike_steps_alike` holds on every named program it was run on, the
programs with trials (those of `trials/` and `choices/`) among them. Each case's
count is a row of "What the set rests on" in `../NECESSARY.md`. `one_head_parts_one` holds with its three
premises: the view has not failed, the class met no conflict, and its
values with a head have one head over one number of parts; without them,
`decided/two_decisions_of_lists_refused` and
`decided/two_decisions_of_lists_fail_attempt` break it explaining. `reached_met`,
its premise in `../necessary/Classes.v`, holds on every state: 131,561
checks. The one outside
the set that does not hold, a group's own step coming undone beside
another step, ends alike. 600 more random programs (`SEED=11
DRAWS=600`) do the same.

The statements of layer 1 hold on everything they run on, the named and
drawn programs and 600 more drawn (`SEED=11 DRAWS=600`), but on
`actions/frame_run_reads_hole_only_attempt_told`,
where `propagation_ends_alike` breaks: a table at the
end of each run gives, per statement and per verb, how often it ran, how
often its premises held, how often it held. `covered` reads a hole made
and an action posted by the view, and `alike` compares views, not
layers, since which layer holds an item follows the order where a group
inside finds it done around it; a meeting by rule is of a hole the view
has not decided, as `decided_in` makes one.

Evidence, not proof. Every program up to a size, over a small alphabet,
is run by the design's own evaluator, and checked against the statements
that are about to be proved. A search that finds nothing up to size n
says that, and only that.

`./run.sh SIZE SMALL CHECKS` extracts the evaluator from the head of the
branch, builds the search in a directory of its own and runs it.
`CHECKS` is `all`, `pmono`, `pexact`, `blocks` or `wake`. `BROKEN=join`
or `BROKEN=final` runs it with a join or a set of final answers that
break the laws, to show that the checks can fail. `./run.sh compare SIZE
SMALL` compares three designs (below).

## What is run

- **The evaluator.** `go` of `../DBounds.v`, extracted to OCaml
  (`Extract.v`, `extract.sh`). Natural numbers are native integers. Cantor
  codes are a table that gives each pair a fresh number from 2^24 up and
  reads it back (`codes.ml`). That is a bijection on what it meets, so the
  design's equalities and decoding read the same, and a code never
  collides with a literal value. `budget_only_refuses` (DBounds.v) says
  that what `go` gives, short of running out, is what the design gives.
- **The programs** (`lang.ml`). The alphabet:
  - asks: `Final` and `AtLeast` of a fact, `NewCell Hole`, and the
    questions 0 and 2 (stage 0) and 1 (stage 1);
  - tells of a fact;
  - checks of a question with an answer;
  - attempts, each continuation branching on an answer or a refusal;
  - values: 0, 1, 2, and the results of the asks so far.

  The facts are each block's facts 0 and 1, and the cells the program
  made. A block's facts join by the greatest and are final at 2. A cell's
  fact is told once. The size of a program is its number of nodes. There
  are 4, 72, 1,600 and 42,848 programs of sizes 1 to 4.
- **The blocks.** Questions 10 and 11, asked with no variable. A block's
  rule is its try: an attempt of its work, whose answer is the verdict.
  The conductor checks each block's question, in no frame, in a given
  order.

## What is checked

The statements are those of `../rules/Persistence.v` (#1039), and (B)
over the design's conductor.

- **No stuck path**: the evaluator gives an outcome.
- **A limit only refuses**: where it does not run out, twice the fuel
  gives the same outcome and facts. This is checked on one run in
  sixteen.
- **(P-mono) `persistence`**:
  - q0 is asked inside block 0's try, from every set of the blocks' facts
    (each absent or at 0, 1 or 2), at two places.
  - Where it answers and keeps no new check, it is asked again from every
    store above (each fact as high or higher, any fact s lacks added).
  - Those stores hold no fact of a hole, so `fresh_under` holds.
  - The second run must give the same answer, ending above, or a
    conflict.
- **(P-exact) `persistence_exact`**:
  - Block 0 is asked at the top from every set of facts.
  - Where it answers keeping no new check, or conflicts, it is asked again
    with block 1's facts it lacks added, final.
  - It must give the same outcome, with the same frame and checks kept,
    and end with what the first ended with beside those facts.
- **(W) `waking_order_free`**:
  - Two or three checks of q0 and q2 are kept on block 0's facts, inside
    its try, from every set of facts.
  - They are woken in every order.
  - Every order must give `Ok 0` with the same facts, or every order a
    conflict.
- **(B) the order of blocks**: the conductor in both orders must end with
  the same outcome, the same facts, and the same checks kept.
- **A wait on a hole nothing holds**: a run that stops waiting on a hole
  that nothing in the end state mentions.

## What was found

The design at `35d496c8`. Nothing failed.

| Check | Bounds | Instances |
|---|---|---|
| (P-mono) | q0's rule of size ≤ 4, q1's ≤ 1 | 36.8M |
| (P-exact) | block 0's work ≤ 4, q0 ≤ 1 | 2.1M |
| (W) | q0 ≤ 4, q2 ≤ 2; 2 or 3 checks kept | 1.48G |
| (B) | block 0 ≤ 4, block 1 ≤ 3, q0 ≤ 1 | 298M |
| a wait on a hole nothing holds | block 0 ≤ 4 | 178k |

The runs told facts, conflicted, waited and kept checks: each by the
millions. Programs of size 5 are not enumerated: the enumeration is built
whole and overflows the stack.

## How far it reaches

The checks were shown to fail where the laws are broken:
- with `BROKEN=join`, (W) fails;
- with `BROKEN=final`, (P-mono) fails.

(P-exact) and (B) have no such test: no breaking of a join or of the
final answers makes them fail within the bounds.

## Three designs compared

`designs.ml` writes two other designs of how work that cannot go on is
kept and taken up, beside the design (A). It uses the same programs,
facts and verbs, and the same rule for where a tell stands (C1).

- **B, nothing run again.** A read that cannot answer parks the rest of
  its program on the fact, and the tell takes it up there. A check is a
  task beside the rule that made it. An attempt is a group of tasks,
  taken back whole. A group decides and chooses only where it is stable:
  nothing in it waits on a fact made outside it, or on a fact of a block
  that has ended. This is AKL's stability (Janson and Haridi). A conflict
  fails the group and drops what is parked in it. A group that is stable
  and can neither move nor choose is refused: nothing can provide what it
  waits on.
- **C, no check kept.** A read that cannot answer stops the block, taken
  back, and the conductor runs the block again whole once another block
  has ended.

B has three variants (`execution-rules.md`):
- **B1:** a body that refuses or conflicts gives one fixed refusal at
  once, with no settling.
- **B2:** inside an attempt, a tell of a fact made outside it, in the
  same block, is an ask. It stands where the fact holds the value
  already, and waits otherwise.
- **B3:** later items are chosen in the order they were kept.

`compare.ml` runs all of them over every pair of blocks: block 0's work
up to size 4 (44,524 programs), block 1's up to size 2, and q0's rule of
size 1. That is 13.5M pairs, each in both orders.

| Criterion | A | B, B1, B2, B3 | C |
|---|---|---|---|
| 2 blocks in any order: same verdicts and facts | pass | pass | pass |
| 3 ready work in two other orders | (the search's (W)) | pass | nothing ready |
| 4 another block's facts, final, change no answer | pass | pass | pass |
| 5 no block left waiting on what nothing provides | 4.25M left | pass, 0 left | 4.10M left |
| 6 extra steps when a fact comes late, after k = 0, 1, 2, 4, 8, 16 steps | 8, 10, 12, 16, 24, 40 | 1 each | 3, 4, 5, 7, 11, 19 |
| 7 a refusal names the same conflict in every order | its verdict names none | pass | pass |

Where A and a B variant both decide (22.8M verdicts), they agree. Each B
variant decides every block A leaves undecided, by refusing it.

The smallest program that fails criterion 5 under A and C is a block that
waits on its own fact, which nothing will tell. Within these bounds no
program tells the variants of B apart.

## The quick check

`../machine/quick.sh` is the check after every change to Machine.v. Its
cost is counted, never timed: a time moves with what else the machine
runs, a count does not. Each part has a share of states, and of pairs
checked for local confluence (`shares` in `wide.ml`), and prints what it
counted against it, with the machines it stepped (each a call of the
machine's `enabled`) and the fingerprints it took; a part over its share
fails, and is the finding, made smaller, not given more. A bound of time
only stops a run that does not end. It runs:
- the catalogue on the machine (`../machine/check.sh`);
- `wide quick`:
  - every named program in every order, with local confluence,
    `settled_stays` and the invariants: the programs written by hand,
    #1039's witnesses in their own language (Reach.v, Reach6.v, Reach7.v,
    the round-tell hypothesis), and the smallest program of every pair of
    steps that once did not meet. Every counterexample becomes one, on
    the commit that fixes it.
  - each family below, cut to its share, checking criteria 3, 4 and 5
    and the invariants, with local confluence on `bare` and `witness`;
    a difference from Design.v counts as a failure but where Design.v
    follows the text, or where the machine refused as stuck what Design.v
    ran on and the block went on past the refusal (`bare`, "Rounds"
    below);
  - the programs of the holes' store, by hand, and at random (below);
  - a random search, seed 1, 200 draws: every verb, a try or none,
    rounds, holes made by the frame, checks beside, rules that go on
    after a refusal. Each draw is run in every order, with every check, up
    to 5,000 states. A failure is shrunk to its smallest program. `SEED`
    and `DRAWS` choose another search.

`PART` runs only the parts whose name starts with it. The search steps
each machine it reaches once, and fingerprints it once as it is and once
alike: the check of local confluence reads, for each step, what the
search found of the machine it reaches. It stepped and fingerprinted
each again before, once more for each machine that stepped to it:
3,992,941 machines stepped and 18,007,263 fingerprints over the same
states and pairs, where it now takes 1,569,805 and 6,443,063.

| Part | Systems | States (share) | Pairs (share) | Stepped | Fingerprints |
|---|---|---|---|---|---|
| catalogue: 143 same, 17 waits refused, 2 explained | 162 runs | | | | |
| named programs | 23 | 7,717 (8,000) | 21,254 (22,000) | 7,717 | 28,768 |
| witnesses in their own language | 8 | 226 (300) | 184 (200) | 226 | 606 |
| facts read whole | 12 | 1,909 (2,000) | 4,237 (5,000) | 1,909 | 6,706 |
| holes as a store of equations | 108 | 161,387 (162,000) | 1,074,858 (1,076,000) | 236,111 | 1,079,057 |
| holes, random | 60 | 39,009 (40,000) | 381,489 (400,000) | 40,388 | 211,537 |
| holes nested, random | 60 | 57,984 (60,000) | 1,188,876 (1,200,000) | 61,544 | 420,513 |
| holes described, nested, random | 20 | 22,029 (23,000) | 670,626 (700,000) | 22,733 | 187,653 |
| holes read by every value, random | 24 | 35,684 (36,000) | 395,812 (400,000) | 35,991 | 208,595 |
| holes settled beside defaults, random | 60 | 5,653 (6,000) | 16,854 (17,000) | 5,700 | 20,152 |
| family verbs | 46 | 37,512 (38,000) | | 37,512 | 197,042 |
| family blocks | 625 | 198,975 (200,000) | | 198,975 | 883,600 |
| family trials | 1,200 | 90,951 (91,000) | | 90,951 | 257,952 |
| family nested | 1,626 | 231,112 (232,000) | | 231,112 | 663,682 |
| family rounds | 160 | 12,586 (13,000) | | 12,586 | 35,896 |
| family witness | 140 | 101,297 (102,000) | 328,274 (330,000) | 101,297 | 401,056 |
| family bare | 480 | 101,708 (102,000) | 204,212 (205,000) | 101,708 | 347,940 |
| random, seed 1 | 200 | 133,398 (134,000) | 538,689 (540,000) | 425,700 | 1,762,784 |
| in all | | 1,239,137 (1,249,300) | 4,825,365 (4,895,200) | 1,612,160 | 6,713,539 |

Nothing failed. `bare` holds 64 systems where the machine refuses a
round as stuck and Design.v runs it again. On 4eaeac61 the random search
found two defects, each now a named program:
- a block without a try waits on its own fact, which only a try could
  tell: the block was left undecided;
- a block waits on a name's cell, which no step tells: likewise.
A block's facts are now made in its group, and a cell no step can tell
counts as stable to wait on.

A system whose two blocks read each other's facts, through their
programs or the rules they reach, is not counted as failing check 5
where it leaves them undecided. A file's blocks are the strongly
connected parts of its mentions, each admitted after those it mentions
(`../../../compiler/architecture.md`, "A block"), so two such blocks
would be one. Each waits on a fact of a block that has not left, so
neither block's group is stable, and Root takes no step; Design.v's
conductor too keeps each block on the other's fact and reports both
undecided. `SEED=2 DRAWS=1000` drew one: `block0 := ask AtLeast own1.1
1 (ok -> Refused 1 | no -> Ok 2); block1 := ask AtLeast own0.0 2 (ok ->
Ok 1 | no -> Refused 1)`, each in a try.

## The design against the machine (`wide.ml`)

`./run.sh wide SWEEP` runs the design (A) and the machine
(`../Machine.v`, M) over a wider alphabet. `./run.sh wide named` runs
the programs written by hand.

The alphabet adds these to the one above:
- puts: a variable bound, a context in force;
- the readings `Depth` and `InForce`;
- refusals that carry data, pushed for the continuation to read;
- question 2, which asks itself, assumes 0 and joins by the greatest;
- question 3, every contribution of questions 0 and 2, joined;
- a block's fact 1, which joins by the union of bits and is final at 3;
- trials inside trials.

M is run in every order of its steps. Each state reached is kept by a
fingerprint, so an order that meets a state already seen stops there.
The fingerprint is the state's parts as bytes, each list sorted, each
layer read as the latest value of each fact a block owns and its
bindings of holes in the order it holds them: two states share one only
where the order theorems say they step alike (lists as multisets, an
owned fact by its latest value); `FINGERPRINT=exact` merges only states
equal as data. Local confluence compares states alike: each group's
store read by its meaning, the bindings of its chain and the tells the
tasks there still have to make to take an equation apart, solved
(`meaning`), those tasks left out. That is what the order proofs over
the holes' store are to show, and every run checks it: two states
reached that are alike but not the same reach the same endings
(`alike_steps`). They need not take the same steps: one may still have
an equation to take apart that the other has taken apart. The log is
left out as `alike` leaves it. With `CONFLUENCE=1`, two more checks run
from every state reached (rules/Independence.v):
- `local_confluence`: two enabled steps meet again, the log left out; a
  pair fails where it does not within 12 steps each, and how many meet
  within one step each and how many need more is printed;
- `settled_stays`: a step apart from a settled group leaves it settled
  and with a step.

The sweeps:

| Sweep | What varies | Systems |
|---|---|---|
| verbs | block 0 up to 3 nodes, block 1 one | 18,150 |
| blocks | both blocks up to 2 nodes | 15,625 |
| pairs | block 0 up to 2, block 1 one | 625 |
| trials | block 0 asks or checks q1 (stage 1); q1 up to 3 | 26,325 |
| nested | q1's attempt holds an attempt, beside a waiting check | 3,250 |
| rounds | block 0 asks or checks q2 or q3; q2 up to 3 | 10,530 |
| witness | a round checks q5 against what it assumed, on a hole of the frame that a check beside it tells | 972 |

### What was found

Machine.v at 4f3bd6f9. These hold in every sweep, with 0 failures:
- criterion 3: every order of M gives the same verdicts and facts;
- criterion 4: another block's facts, given final, change no answer;
- criterion 5: no block is left undecided;
- criterion 7 for stuck groups: what a stuck group waited on is logged
  alike in every order;
- at every state reached: no two groups share a name, no hole has two
  makers, and no try is open after its block has left.

Where A and M both decide, they agree: 141,207 verdicts, 0 differ. M
decides every block A leaves undecided: 9,747 in all. No system was cut
short at the cap of 1,000,000 states.

On Machine.v at the commit of this text, the sweeps that make rounds or
holes were run again in full (pairs, trials, nested, witness, rounds,
and bare, 480 systems): the same states, the invariants on every one,
and A and M agree on every verdict both decide but 64 of bare, where the
machine refuses as stuck a round that Design.v runs again ("Rounds",
below). verbs and blocks were run at their share in the quick check.

| Sweep | States | Local confluence (pairs) | Settled stays (steps) | Seconds |
|---|---|---|---|---|
| verbs | 87.2M | not run | not run | 1,971 |
| blocks | 32.3M | not run | not run | 648 |
| pairs | 199k | 964,750 | 75,390 | 18 |
| trials | 2.0M | 2,042,739 | 470,124 | 41 |
| nested | 462k | 425,250 | 174,500 | 17 |
| rounds | 6.7M | 49,899,757 | 4,323,035 | 1,201 |
| witness | 667k | 2,115,455 | 206,585 | 56 |

The seconds include classifying each pair (below). Every pair met.
Every settled group stayed settled, or was dropped with an attempt
around it that failed: 67,732 times, all in rounds.

Criterion 7 for conflicts does not hold. In 4,620 systems a block's try
meets two conflicts, and the log names the first that runs. The verdict
is the same in every order; which conflict is named follows the order.
A conflict fails its attempt at once, so the other one is never met.
Naming the same one in every order would mean waiting for stability
before failing. The smallest case: `check q0 1` fails, and so does a
tell of block 1's fact beside it.

#### A round's work thrown away while its frame could still wake it

At 23ef9b95 a round whose answer moved was cleared as soon as it was
stable against its frame. A task of the frame could tell what the
round's work waited on first, and wake that work: #1039's Reach6.v,
where the block is admitted in one order and refused in the other.
Design.v refuses it. Now a round throws its work away only where
everything in it waits on a fact made in the round; until then it
defers to its frame.

No sweep had the shape. It needs three things together:
- a question that asks itself on a hole of the frame;
- a check, made by that round, which waits on the hole, of a question
  whose answers join only where equal (with joins by the greatest, a
  stale check passes whatever comes);
- a check beside it in the frame that tells the hole.

The rounds sweep's questions take no scope, so no round could name the
frame's hole. The witness sweep has that shape:

| Machine.v | Criterion 3 fails | Pairs not met | Settled stays fails |
|---|---|---|---|
| 23ef9b95 | 20 systems | 10,395 | 4,725 |
| 4f3bd6f9 | 0 | 0 | 0 |

Two more changes came from it:
- a round whose answer moves nothing is kept as its rule answers, which
  leaves `settled_stays` true;
- a frame refused goes on at the place after it, whatever its body had
  done, which leaves local confluence true.

#### Pairs of steps

Every pair of enabled steps in the confluence sweeps is classed by what
each step is and how their groups stand: 55,447,951 pairs, 309 classes.
The full table, with the smallest program for each way of meeting, is
in `pairs.md`. Folded by failures (a check or a tell that fails, which
drops the attempt it is in), other task steps, and group steps:

| Step | Step | Their groups | Pairs | Equal | One side only | One step each |
|---|---|---|---|---|---|---|
| a failure | a failure | any | 714,686 | 714,686 | 0 | 0 |
| a failure | a group step | the group inside the failure's | 67,732 | 0 | 67,732 | 0 |
| a failure | a group step | apart | 386,902 | 0 | 0 | 386,902 |
| a failure | a task step | any | 8,426,345 | 0 | 6,491,835 | 1,934,510 |
| a task step | a task step | any | 41,188,840 | 0 | 0 | 41,188,840 |
| a task step | a group step | the group inside the task's | 1,129,222 | 0 | 0 | 1,129,222 |
| a task step | a group step | apart | 3,402,670 | 0 | 0 | 3,402,670 |
| a group step | a group step | apart | 131,554 | 0 | 0 | 131,554 |

No pair failed to meet. That gives the cases of the proof:
- Two steps neither of which fails meet in one step each. Two task steps
  are `independence`. A task step and a group step, or two group steps,
  are `settled_stays`: the task is never inside the settled group, and
  two settled groups are never one inside the other.
- Two failures reach one machine. Each drops an attempt, and one of
  those attempts holds the other or both are the same.
- A failure and a step whose work lies inside the attempt it drops meet
  on one side only: the drop after the step is the drop alone.
  `settled_stays` covers this only for a settled group dropped from
  around it. `independence` covers a tell whose join is refused, but not
  a check that fails or a drop that absorbs a step, so this case needs a
  lemma of its own: a drop absorbs any step inside what it drops.
- A failure and a step outside the attempt it drops meet in one step
  each, as `independence` gives.

### The programs by hand

Each runs on A and on M in every order. M ends alike in every order.

| Program | A | M |
|---|---|---|
| a body refuses with data 1, a check waits outside (B1) | the data reaches the continuation | the same |
| a tell of the block's fact inside an attempt, told the same value beside it (B2) | refused (C1): answer 2 | an ask, answered: answer 1 |
| two later items fill one hole; the one first in the text is kept later (B3) | answer | refused: the items by their values |
| the same, the other item first in the text | refused | the same |
| the two items made by two tasks side by side | answer | refused: the items by their values |
| a trial reaches an attempt open in its frame, whose continuation conflicts | undecided | the trial fails; the inner attempt is refused as stuck; answer |
| a block waits on a block that failed | undecided | refused, its wait in the log |
| a trial beside an unrelated check that waits | answer | the same |
| a trial inside a trial | answer | the same |
| a block reads another's fact through an attempt, before that block leaves | answer | the same: it waits, and is not refused |

#1039's programs from rules/Reach.v run too, in their own language. In
every order, no two groups share a name, no hole has two makers and no
try is opened again:
- a question that asks itself and makes a check (`run_twice`);
- a block's question that asks itself, whose try makes a hole
  (`made_twice`);
- one block asked twice (`two_tries`).

Two of them end undecided because they read cell 0, which nothing makes:
a program reaches that only by writing a name as a number.

The orders of items are where B3 shows. Design.v takes items by the
text, so the first and second B3 programs differ only by the text:
answer, then refused. Under B3 the order would be the order the checks
were kept; in the third program that follows the schedule, so the
verdict would too. M takes an item where the language places its value
(`run_at`), whoever made it and wherever, so all three end alike: q1 is
chosen first. The search counts such a difference from Design.v apart,
where two items of a later stage may be chosen.

## The holes' store (`wide holes`)

The named programs of this section run on Engine.v (`holes.sh`, above);
what follows is what they found on Machine.v. `./wide holes` still runs
the random families on Machine.v.

`./wide holes` ran, on the machine in every order, with local
confluence and the invariants, the programs of the holes as a store of
bindings, an equation of two values taken apart by the language's rule
`equate` (`../Machine.v`, "the holes"; the rule is `lang.ml`'s). Values
are terms: a head over arguments, one number for each term
(`codes.ml`). The holes are given to checks, each a task beside the
others, through slot 0 of the scope. By hand, each with its verdict:
a trial of a later stage that decides a hole of its frame, alone
(`trials/later_stage_decides`) or as the second of two trials, the first
refused by a check of the frame (`trials/two_candidates`); two producers that agree below the head (`?a = List(?U)`, `?a =
List(Nat)`), clashes at and below the head, chains of holes, cycles of
one, two and three holes, a reader of the head of `?a.0` and `?a.1`
before anything is known, entailment read by `AtLeast`, a part kept as
the producer's own hole and reduced once the holes it reads have heads,
and attempts: holes made in them against holes made outside, kept,
refused, refused as stuck, producers inside on holes made inside or
outside; a reader in a frame inside the frame that made a hole bound to
it, beside a tell outside of the hole it is bound to
(`attempts/frame_hole_read_in_inner_frame`,
`attempts/frame_holes_side_by_side_read_inside`); a trial
that tells of a hole made outside its frame what a tell beside the frame
refutes, which fails the trial alone in every order and leaves the frame
to answer (`trials/candidate_fails_frame_kept`); and rounds, below.

The barrier (`../Machine.v`, `own_step`, `barrier_step`), each with its
verdict in every order; codes 50 to 57 are of stage 1, 58 and 59 of
stage 2, and a default tells a hole in a trial, given up where it does
not fit:

| Program | Verdict |
|---|---|
| `choices/attempt_reads_what_default_decides`: an attempt's body reads `?a` with `Final`, and only a default decides it | `Nat`: chosen while the body waits |
| `choices/block_reads_what_default_decides`: the same in the try | `Nat` |
| `choices/two_defaults_one_given_up`: two defaults, each deciding the other's hole through a rule | `Nat`: the first runs, the second is given up |
| `choices/two_defaults_both_given_up`: the same, each default leading to a clash | refused as stuck: both given up |
| `choices/attempt_reads_default_of_block`, `choices/nested_attempts_read_default_of_outer`: an attempt, or two nested, reading a hole of the try a default decides | `Nat` |
| `choices/default_posted_inside_attempt_stuck`: the default posted inside the attempt, deciding a hole outside it | the attempt is refused as stuck |
| C4: in an attempt, a read whether `?x` (its own) or `?b` (made outside) is filled, `?b = Nat` beside | `Nat`: suspended, not stable, until `?b` is told |
| `choices/members_defaults_of_two_stages`: two members, each with a default of its own, of stages 2 and 1 | both stand |
| `choices/trial_inside_trial_clashes`: a trial inside a trial wakes an attempt's body, then clashes | refused as stuck: the body answers its attempt only from it |
| `settled/not_proved`: a decider of a hole nothing tells | not proved |
| `settled/second_freeze`: a decider of `?b`, which a reader of a first freeze tells | `Nat`, at the second freeze |
| `choices/default_of_earlier_place_first`: two rules post one action whose run makes a default, a default between them | `Nat`: the run's default stands at the place its value is given, whoever posted it |
| `trials/hypotheses_to_the_end`: p tries `h1: P(1)` then `h2: P(2)`, q tries `k: Q(2)`, each a trial that holds to the end of its frame (52, 53) | `2`: q finds nothing under `h1`, so p's trial fails and p takes `h2` |
| `trials/hypotheses_kept_first`: the same, each trial kept once its body has answered (50, 51) | refused |

On the base rule (a frame chose only once its body answered or read a
total, and one hole made inside was enough for a wait on any of
several), `choices/attempt_reads_what_default_decides`,
`choices/block_reads_what_default_decides`,
`choices/two_defaults_one_given_up`, `choices/attempt_reads_default_of_block`
and `choices/nested_attempts_read_default_of_outer` are refused as stuck
and C4 ends two ways; with a run standing at its first poster,
`choices/default_of_earlier_place_first` ends `Nat` or `Bool`.

A hole read as it is (`AsItIs`): R1 decides `?b = ?a` by reading `?a`
and telling `?b` its value, or `?a` where it is open; R3 waits on any of
`?a` and `?b`, reads both again and tells what `?a = ?b = ?c` entails
(R3b with a clash). Each ends alike in every order. R2 tells `?c` one
value where it reads `?a` filled and another where it reads it open, and
R4 tells which of two holes woke it: each ends two ways, which the search
expects of them (`Differs`), and their pairs that do not meet are no
failure. R5 is the shape the unifier had: it solves `?a = List(?b)` where
it reads `?a` open and only compares `?a`'s head where it reads it told,
so `?b` is decided in one order and open in another (`Differs`); R5b
tells the solution whether `?a` is told or not, and ends `Nat` in every
order.

Every value of a hole's class (`Each`), each taken up as a run of its
own as it joins, past and future: V1 tells `?a` `next(3)` and `4` beside
a rule that tells `?b` `List` of every value of `?a`, and `?b` settles at
`List(next(3))` in every order. V2 tells `?b` `List` of the value `?a`
leads to, the one told first: it ends two ways (`Differs`), and its
machines alike that end apart are no failure. V3 and V4: a value joined
in an attempt is taken up there, and goes with the attempt refused or
kept. V5: the read made in an attempt waits for the first value, so the
attempt is not kept before; its copy binds `?b`, made outside, which
nothing around binds, and the attempt is refused as stuck in every
order. V6: the same with `?b` told around, so the copies only add to its
class: kept, `List(next(3))`. `./wide copies` draws programs of the
family the quick check holds 24 of (`SEED`, `DRAWS`): producers tell
three holes values among `4`, `next(3)`, `Nat` and `List` and `Pair` of
them, and a copier tells a fourth hole every value of one of them, or
`Wrapped` of it, a head no producer tells, beside them or in an
attempt. A copier that tells `List` of each value, where a producer
tells `List` too, may tell a value that the class it reads holds a part
of: where that class is one that will fail, the copies grow it without
end in the orders that put off the equation that fails it, as any rule
that tells larger values does.

The values a hole's class holds: at the end of every order, each hole
Root holds and the values the equations posted there hold equal to the
one it leads to, compared across the orders (`hole_classes`). The
language's equation takes `next(3)` and `4` as one number and tells
their parts nothing, so a value met with the first value of a hole's
class alone would make a part one with that value's part only.
`settled/part_of_pairs` tells
`?a` `Pair(next(3), Nat)`, `Pair(4, Nat)` and `Pair(?c, Nat)` beside each
other; `settled/part_after_joining` tells `?a` `List(next(3))`, `?b` `List(4)` and `List(?c)`,
then `?a = ?b`. Each settles `?c` at `next(3)` in every order. With an
equation posted only against the first value told, each ends `next(3)`
in some orders and `4` in others; with every pair of the two classes
posted (`equation_posted`), one way.

Holes named by what their makers say (`Makes`, codes 74 to 77: the code
and the values it is asked on describe the hole, `QMade`; Machine.v
`described`). The language's equation describes the hole it takes two
values of `through` apart through by the pair, so the two equations of
`equations/two_equations_through_made_holes` make two holes and the runs
of `equations/through_made_hole_in_attempt_and_frame` in an attempt and
its frame make one. Each ends alike in every order, with the verdict
given:
- `makers/element_made_by_two_rules`: two rules each make the element of
  `?a`, one tells `?a = List(?e)`, the other `?e = Nat`: `Nat`.
- `makers/trial_makes_frame_hole`: a trial makes the hole its frame made
  and decides it: `Nat`.
- `makers/candidate_makes_hole_again`: a trial that made the hole and
  told it `Bool` is refused by a check of the frame; the next makes it
  again and tells `Nat`: `Nat`.
- `makers/attempt_makes_hole_frame_waits`: an attempt makes the hole and
  tells it `Nat` while a check of its frame made it and waits on its
  head: `Nat`.
- `makers/two_attempts_make_hole_alike`: two attempts beside each other
  make the hole and tell it `Nat`: `Nat`.
- `makers/two_descriptions_two_holes`: two descriptions of one value
  make two holes: `Bool`.
`makers/two_attempts_make_hole_two_values`, two attempts beside each
other that make the hole and tell it `Nat` and `Bool`, ends two ways
(`Differs`): a description that leaves out what tells two unknowns
apart. With a hole kept in the outermost group that made it alone (the
run's holes' rule before), `makers/attempt_makes_hole_frame_waits` and
`makers/two_attempts_make_hole_alike` end two ways too: in one order the
attempt decides the hole as its own and is kept, in the other the frame
made it first and the attempt waits for ever on the store around to
entail what it told.

A hole its maker decides (code 77, Machine.v `decided`) is bound by its
rule alone (code 78, `Decides`); a tell that would bind it, or a second
binding of it to another value, is the rules' fault, the run's end in
every order (`Faults`):
- `decided/bound_by_its_rule`: bound to `Nat` by its rule, read by
  another: `Nat`.
- `decided/two_decisions_refused`: bound to `Nat` and `Bool` by two
  rules: fault.
- `decided/class_of_two_heads_refused`: `?b` told the hole, then
  `List(Nat)`, the hole's rule binding it to `Nat`: `?b` is bound to the
  hole, so its second tell tells the hole: fault, in either order of the
  two rules.
- `decided/action_decides_in_attempt_and_frame`: made and bound by one
  action posted in an attempt and its frame: `Nat`.
- `decided/two_numbers_decided_refused`: bound to `next(3)` and to `4`,
  one number by the equation: two bindings, fault.
- `decided/same_decision_twice`: bound to `Nat` by two rules alike:
  `Nat`.
- `decided/bound_to_hole_settled_at_head`: bound by its rule to `?b`,
  which two rules tell `next(3)` and `4`: `?b`'s class grows, its
  binding does not, and it is settled at `next(3)` in every order.
- `decided/told_what_rule_decides`: a rule tells it `Nat`: fault.
A rule that refused a second value in the class of such a hole ends
`decided/bound_to_hole_settled_at_head` at the fault: the hole leads
where `?b` leads.

The unifier's imitation of a told hole tells it its head over new holes,
one for each part (`Classes`: the answer, and how many values the
largest class at the end holds):
- `imitation/two_runs_tell_imitation`: `?h` told `List(Nat)`; two runs
  each read its head and tell it `List` of its part, the part described
  by `(?h, head, 0)`: one hole, so `?h`'s class holds `List(Nat)` and
  one imitation, 2 values, in every order.
- I2: the same, each run making a part of its own (`NewCell Hole`): 3
  values, one more for each run that imitates.

The engine imitates too (Machine.v, `told_value`): a hole told a value of
a rigid head is bound to that head over parts named `(hole, head, place)`,
and the value is taken apart against it in the same step. Only a pair the
engine cannot take apart, two heads apart or a neutral value, is the
language's equation, run as a task. `./run.sh wide join` runs the join's
programs with it on; `HOLE=` a prefix runs the programs of holes
whose names start with it, `HOLE=` empty all of them. `NOIMITATE=1` turns
the imitation off and `THROUGH=1` meets a class with an imitation through
it alone; `NOCONFLUENCE=1` leaves local confluence out and `CAP` bounds
the states of each program. Each program alone runs in seconds; three,
`imitation/part_is_told`, IM1 and `imitation/part_holds_two_numbers`,
which imitate by an action of their own as well, need
`CAP=100000`. A class is counted by the values told, the imitation left
out, and compared between orders as a reader reads it (`classes_read`).

At random, three kinds, each with no verdict asked but one in every
order, and with every check above:
- `DRAWS` (400, seed 7): three holes, two producers of one or two
  equations of atoms, `List`, `Pair` and the holes; half read a head
  after them, against a reference unifier; half add a hole made in an
  attempt and two producers inside it.
- `NESTS` (400, seed 11): levels nested two deep. A level makes holes,
  gives every hole made so far to up to two producers beside each other,
  may make a check of stage 1 whose trial runs a level of its own, and
  then reads the head of a hole or goes on in an attempt or a round
  around a level inside. A round's first run is that level; its next
  run, from what the first answered, may tell equations of its own. A
  failure is shrunk to its smallest program.
- the same levels, seed 13, each making the elements of up to two holes
  by their description and telling each hole the `List` of its element, as
  every maker of the element tells it, and reading a hole or its element:
  the quick check holds 20 (`holes described, nested, random`). 300 drawn
  end alike in every order, every class alike, with local confluence on
  29,013,512 pairs; `settled_stays` fails on 3 steps of one program, where
  a step outside a round binds a hole the round made and bound alike, and
  posts into it an equation it entails: no ending differs.

The rounds, q25 asking itself from 0, each run of it on the holes the
try made:

| Program | Verdict |
|---|---|
| `rounds/frame_refutes_round`: the round tells `?y = Bool` and reads its own `?x` through `?x = ?u`; the frame tells `?u = ?y` and `?u = Nat` | refused |
| `rounds/round_binds_outside_hole_stuck`: the round tells `?y = Bool`, which nothing else binds, and runs again | refused as stuck |
| `rounds/round_binds_outside_hole_told_beside`: the same, the frame telling `?y = Bool` | `Bool` |
| `rounds/round_runs_disagree_stuck`: its first run tells `?y = Bool`, its second `?y = Nat` | refused as stuck |
| 9g: the same, the first run reading `?y` through `?x = ?y` of its own `?x` | refused as stuck |
| `rounds/round_runs_disagree_on_own_hole`: the first run tells `?x = ?u` and `?x = Bool` of its own `?x`, the second `?x = Nat` of its own `?x`, made at the same place | refused as stuck |
| `rounds/round_runs_disagree_on_own_hole_refused`: the same, the frame telling `?u = Nat` | refused |
| `rounds/round_reads_own_hole`: the round reads its own `?x` through `?x = ?u`, the frame telling `?u = Nat` | `Nat` |
| `rounds/round_inside_round_reads_part`: the round tells `?y = Bool`, the frame `?y = ?w` and `?w = Nat`; a round inside it (q26) reads its own `?x = List(?w)` at least `List(Bool)` | refused |
| 11b: the same, an attempt in place of the inner round | refused |
| `rounds/round_tells_own_hole_kept`: the round tells `?x = ?u` and `?x = Bool` side by side, of its own `?x`, reads `?x` at least `Bool` and answers what it assumed | `Bool` |

Design.v answers `rounds/round_binds_outside_hole_stuck` (`Bool`),
`rounds/round_runs_disagree_stuck`, 9g (`Nat`) and
`rounds/round_runs_disagree_on_own_hole`: its next run
starts from the store before the round and forgets what the last run
told. The machine refuses them as stuck: the first run told of a hole
made outside the round what the store around never entails, and a round
is not cleared to run again before it does
(`rounds/round_binds_outside_hole_told_beside`, where it does).

On Machine.v at the commit of this text, with 200 nests in place of 400
(70 seconds; 400 run past the minute): every program by hand and at
random has one verdict in every order, the expected one; of 2,881,533
pairs of steps, every one meets again: all but 1,199 within one step
each, 1,103 within two, 96 within three; 130,707 pairs of states alike
but not the same reach the same endings; the invariants hold on 289,545
states. Of the nests, 31 are cut short at 5,000 states. The 400 draws
alone, in 40 seconds: every verdict the reference unifier's, 1,519,285
pairs, of which 837 meet within two steps each and 60 within three.

A pair needs more than one step each where one order meets a
contradiction at once and the other only once a task has taken an
equation apart: `?b = List(?a)` told before `?b = List(Pair(?b, Bool))`
makes a task whose tell `?a = Pair(?b, Bool)` meets the cycle, where the
other order binds `?b` to the second value and meets it as the step
ends. The same holds where a binding around a group meets the group's
own: the group's task tells what the binding around adds.

The checks fail where they should: an `equate` that tells nothing fails
local confluence on 80 pairs and alike machines end apart on 261; an
engine that makes no task where a binding around meets a group's own
ends 7 programs by hand two ways
(`attempts/made_inside_clash_outside` first) and 2 of 100 nests.

### Rounds

A round reads what it told of the holes made outside it, and its answer
seeds its next run. Machine.v makes a round answer for that as every
attempt and trial does: its script is what its layer says of the holes
made outside it, against the store around. It fails with the attempt
around it in the step where the store around refutes the script, and is
not cleared to run again before the store around entails it. Then what
a run read of the outside is in the store around when the run goes, and
every read joins the whole chain, whose layers agree as each step ends.

The 64 `bare` systems are counted apart in the sweeps: the round tells
the block's hole and answers what moves it, before the check that tells
the hole runs. The machine refuses the round as stuck, the block goes on
past the refusal and answers; Design.v keeps the round's next run, and
the check then clashes with it.

## `Asks` against its derived form (`asks.ml`)

`./run.sh asks SWEEP` runs `Asks [q1, …, qn]` as the engine would, a
step added to the extracted Machine.v, against its derived form, a
program of Machine.v (`../../kernel-on-machine/waiting-and-threads.md`,
section 1 and L1). `./run.sh asks named` runs seven programs by hand.
Both are run in every order. A system passes where the primitive ends
alike in every order (verdicts and facts, but where a fault follows the
order), its endings are the derived form's (verdicts, facts, what a
stuck block waited on, what a refused one met; a cell compared as a
cell, since the derived form names its cells one level deeper), and no
hole is made twice in any machine reached.

Every order is not every path. A machine is kept by a fingerprint, the
digests of its parts, and a part a step left alone keeps its digest from
the machine before. Where a task can take a step that reads and changes
nothing but itself (a reading of its scope, a put, a question entered,
a return to its asker, a check made or one that agrees), only that step
is taken there: no other step can see it, so every ending and every set
of groups reached by the other orders is reached after it (the argument
is at `explore`). `REDUCE=0` takes every step in every machine. The two give the same
endings and the same answer on holes made twice, system by system, on
named, blocks and rules, and on every tenth system of twice that every
step can finish: in 4 of those 344, every step passes the cap of
400,000 states, which the reduction stays far under. On a mutant whose
holes of a block are all named alike, both find a hole made twice in the
same 16,000 explorations of blocks.

States are those reached with the reduction, and with `REDUCE=0`;
seconds with it, and without it with the fingerprint of parts.

| Sweep | What varies | Systems | States | States, every step | Failed | Seconds | Seconds, every step |
|---|---|---|---|---|---|---|---|
| blocks | block 0 every program of up to 3 nodes that asks at once; q6 up to 2; q7 one of two | 16,000 | 2.08M | 13.7M | 0 | 8 | 85 |
| rules | two questions asked at once: q6 every rule of up to 3 nodes over asks, holes, attempts, later stages and rounds; q7 one of six | 17,490 | 2.70M | 31.5M | 0 | 11 | 278 |
| twice | one question asked twice, a round beside a question, asks inside an attempt; q6 every fourth rule of up to 3 nodes | 3,438 | 2.16M | passes the cap | 0 | 25 | |

With `VARIANT=first_asked` the derived form asks the first question
itself after checking the others, so it runs at a place after theirs.
It fails, the same with the reduction and without:
- blocks: 2,000 systems differ, all only in the log;
- rules: 2,597 differ, 20 in a verdict or the facts;
- twice: 715 differ, all only in the log;
- the programs by hand: none.

The first that rules reports: `block0 := ask q60 (ok -> tell own0.0
x1; tell own0.1 x0; Ok 0 | no -> Refused); q6 := check q7 0; Refused;
q7 := attempt {tell own0.0 2; Ok 0} (ok -> Ok 1 | no -> Ok 3)`. Both
refuse block 0; the primitive logs that it waited on own0.0 twice, the
derived form once.
