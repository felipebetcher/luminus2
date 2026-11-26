# The Rust engine: the plan

The engine of `engine.md` is written once, from `../proof/Engine.v`, in
`luminus_machine`, `luminus_rule` and `luminus_rules`, after the
statements of `../proof/NECESSARY.md` are proved. This is the order to
build it in, what each step is measured by, and how it reaches the
switch of `design.md` (step 8.5, on `origin/explore/one-store`).

Every step is measured in counts that the machine's load does not move:
the engine's steps, the instructions of the measure, and the bytes held
at the peak. A count past what the step should cost is the finding
(`../../CLAUDE.md`).

## The reference

The model runs. `../proof/search/holes.sh` extracts `Engine.v` to OCaml
and runs every named program in every order. The Rust is checked
against that extraction, program by program:
- **the programs**: the named programs, one file each, and the drawn
  ones, written once as data (their rules and their expected ending)
  and run by both (`luminus_machine/tests/reference/`). The Rust runs
  them as tests of `luminus_machine`, each a program and what the
  engine must say of it (`tests/CLAUDE.md`);
- **what is compared**: for each program, every block's verdict, the
  fault, each fact Root holds and each hole a block settled, in every
  order the Rust's drawn orders take; explaining, the roots and the
  least roots;
- **what is counted**: the states the search reaches, the meetings, the
  equation tasks, the part holes made and the barriers taken. The Rust
  counts the same on the same program, so a count that differs points at
  the step that differs.

The model's counts are taken over every order at once: the search
reaches each state every order reaches, merges the states `alike`
takes as one, and counts over what is left (`tests/reference/README.md`,
"What the model says"). A count of one order, or of drawn orders, is
none of these. So the engine owes its tests a run of every order of
one program, as the search makes it:
- **a state that can be copied**, whole, so that each step enabled in a
  state is taken from a copy of it;
- **every step enabled in a state**, each a task's step, a group's
  decision or the fault, as `labelled_steps` lists them, and not only
  the one the engine would take;
- **a fingerprint by which alike states are one**: what `alike` reads
  and no more, lists as multisets, a layer by the latest value of each
  fact and its equations by their closure, the pairs a tell met left
  out (`../proof/search/holes.ml`, `fingerprint`). A fingerprint that
  tells apart two states the search merges counts more states, and one
  that merges two it tells apart counts fewer.

Without them the tests compare the endings and the explanation, and
none of the counts.

## The order to build in

Each step is a commit that builds and passes what it can reach. The
earlier a step, the more of the later ones rest on it.

1. **Data and names.** `Place`, the order by structure
   (`#[derive(Identity)]` writing `ContentOrder`), `#[derive(Datum)]`,
   handles with no order, names as points (`advance`). Measured by: no
   `Ord` on a handle outside `luminus_structures`, by the structure test;
   the 58,916 ties of choices ordered, each in about one node walked.
2. **The store of a group.** Layers, views as chains, classes as a
   union-find per view with the canonical member and the groups inside
   that hold more of a class; the walk outside-in. Measured by: the
   `class_of`, `canonical` and `settled_value` of the search's states,
   built by the Rust from the same equations, equal; a tell costs one
   find per side, one union and its meetings, counted per tell.
3. **The tell.** `equate`, `meet`, `meet_one` with the measure that ends
   them (`depth`, `meeting_depth`); the imitation and its parts; decided
   holes and `decided_in`; facts, `told_in` and the clash in a group
   inside. Measured by: the meetings and the equation tasks of each
   program equal to the extraction's; one taking apart or one equation
   for each value a class meets, never one for each pair.
4. **Tasks and reads.** The verbs of `prog` on the engine's flat stack,
   `#[waits]` runs copied as bytes; `read` by threshold, waiting in place
   with the index of readers (`waits_on`); the equation's run, which
   keeps what it writes until it accepts. Measured by: a wake runs a
   task only where a target it waits on changed (`waits_on_is_enough`);
   no reading runs twice.
5. **Groups and barriers.** Attempts, tries, trials with the copy they
   set aside, rounds; `stable`, `script_of`, `settled`; `own_step` and
   `barrier_step` in their order; the stuck groups at the least place;
   blocks, `leave` and the store a block discards. Measured by: every
   named program ends as the extraction does in every order the Rust
   draws, and its states, counted, are the extraction's.
6. **Faults and the end of a step.** `fault_now`, `refuted`. Measured
   by: each fault program ends at the same fault, named the same.
7. **The explanation.** Sources kept only while explaining, the one
   order by names, conflicts kept on what they met, `resolved_here`,
   `GivenUp`, the roots and the least roots. Measured by: the roots of
   every named program explaining equal to the extraction's; nothing of
   it allocated while running (bytes held by a run that does not fail,
   unchanged).
8. **The interface and the migration.** The traits and verbs of
   `engine.md` (sections 1 to 6) and the migration of its section 9, in
   `luminus_checker`, `luminus_elaboration` and the old kernel's one
   file. Measured by: the suite's programs and the oracle's mutants
   admitted as before, block by block; `measure.py --permute=SEED` with 0
   differences between orders; the library's instructions, steps and
   peak bytes against the base, each difference named.

The equation's run is built last within step 4, as `engine.md` section 8
gives it: a copy per group whose own layer joins its two classes, its
writes kept in its frame until it accepts, and found by every reader
through the frames of the questions it asks (`equation_run`). Measured
by: the equation tasks of each program, and the copies of one equation
run on one chain, equal to the extraction's.

## How the work is done

The work is on `explore/engine-rust`. Each session works on a branch of
its own made from it, and lands on it. `main` moves only with the user's
yes.

**One cut, no bridge.** The interface of `engine.md` (sections 1 to 6)
replaces today's in one change: no adapter, no flag, no second path
kept working beside the new one. Code written to keep two versions
running at once is written to be thrown away, and is where a transition
breaks. Until the migration lands, the crates over the engine
(`luminus_checker`, `luminus_elaboration`, `luminus_kernel`,
`luminus_cli`) do not build, and that is expected. Meanwhile the engine
is guided by its own tests of the reference (`cargo test -p
luminus_machine`), and the migration by `cargo check -p <crate>`.

**Who does what.**

| Session | Its work, in order |
|---|---|
| interface | the interface of `luminus_rules`, the derives, and `MIGRATION.md` |
| reference | the programs of the search as one file both read; the Rust tests of the reference; then T6 |
| engine A | steps 2 and 3 |
| engine B | steps 4 to 7, after engine A |
| mechanical | T1, then T2, then T5 |
| unifier | T3 |
| checker reads | T4 |

The transformations of the migration, each named in `MIGRATION.md`:
T1, `#[derive(Datum)]` and the renames; T2, `OrderOfRuns` to `Placed`
and `Choice`, with `order.rs` and the orders of `runs.rs` gone; T3, the
unifier on `head`, bindings as variables with their definitions beside
them, opened only where needed, and `left_out`; T4, the checker's reads
of a value; T5, faults through `Runs::fault`; T6, the old kernel's one
file.

**One hand for each transformation.** A transformation is applied by one
session, in every crate it reaches, after its worked example in
`MIGRATION.md`, so the same idea is written the same way everywhere. A
case no example covers is added to `MIGRATION.md` before it is written a
second time.

**What the compiler refuses.** Each door of `engine.md` is closed by a
type, a visibility or a lint, so that code that would follow the order
does not build. What no type can hold (a law of a function the language
gives, such as a join's symmetry) is listed in `MIGRATION.md` with the
check of the net that covers it at run time.

**A defect is fixed by whoever finds it**, after claiming its cause, as
the proof tracks did (`../proof/TRACKS.md`). Where the Rust and the model
differ and the model is right, the Rust is fixed. Where the Rust shows
the model wrong, on a case the search never reached, the model is fixed
and the case becomes a program of the search. The model, the design and
the Rust are edited on `explore/engine-rust` alone, so one change of the
engine lands once, with its program, its model and its code together.

**Nobody waits, and nothing is written twice.** Code that needs a part
another session owns and has not landed is written against that part's
signature, and runs once it lands. A second version of it, to run
sooner, is a second mechanism.

**Checks.** While working, only what takes seconds: `cargo check -p`,
one crate's tests, one program of the reference. The long checks (the
whole `compiler/check.sh`, the measure with `--permute`) run at the close
of a phase, in a worktree of their own, on a fixed commit. What fails there comes back to its owner
as a finding; no session waits for them. Every test or program run goes
through `compiler/capped.py`, which kills it past 4 GB in one process. A run that
reaches it is a defect of the implementation, found in the code, never
run again bigger. Every command a session runs has its limits, and no
session waits for another:
- every run has a limit in seconds of its own, chosen for what it
  takes: about ten times what it took the last time, so that a test of
  ten seconds that goes on for an hour is found at once. One
  `capped.py --seconds N` around the run, which kills every process
  under it (a wrapper's alarm stops only the wrapper). No limit is set
  on a batch as a whole: a run meant to take long has a limit to match.
  `core.py` chooses each program's limit itself, from the time it kept;
- a run is made to answer a question written before it, and what it
  said is read whole from the output `core.py` keeps; a run is never
  made again to see another part of what it said, nor to measure what a
  run already measured (it says its instructions every time);
- cost is read in counts, never in times: the instructions retired that
  `/usr/bin/time -l` prints for a run, and the engine's steps. Before
  and after are one count each;
- 4 GB in one process;
- a build on at most three cores (`CARGO_BUILD_JOBS=3`): the Mac has
  ten, and three sessions build at once at most.

The net `core` is run and counted through `compiler/core.py`, which
keeps these limits itself (`tests/CLAUDE.md`, The core against the
marks): `core.py run FILTER` for a folder or a program, `core.py run
definition=NAME` for a block of the library alone with the engine's
traces, and `core.py count` for the count of a commit, made once and
kept for every worktree. A task's before is the kept count of its base,
its after the count of its commit, and `core.py compare BASE` says what
moved; no session counts its base again, and no session keeps a runner
of its own.

**What a change is checked against.** The language. The aim is to accept
the programs `language/` says are right and refuse the others, with the
error it says. Neither today's compiler nor the new one before a change
is taken as right: a verdict a change moves, either way, is read against
`language/`, and the change says why the new verdict is the language's.
A test's annotation is a claim about the language; where it disagrees
with `language/`, the language decides and the test is fixed. Today's
elaborator and kernel are a reference to read, not a compiler to run in
a check.

**Models.** Opus at high effort for what needs judgment, Opus at medium
for the mechanical, and Sonnet only for what is trivial.

**Subagents.** A session does its own implementing and testing. Agents
compiling side by side on one machine go no faster, since the builds
queue on one `target`, and code written by several hands loses its one
style. A subagent is worth it only for a change that repeats an example
exactly, many times over; that is weighed case by case, and the report
says where one was used and why. A subagent that compiles works in its
session's worktree, never in one of its own, which would build from
nothing beside the others.

**The report** of a session gives what it landed, each finding with its
owner, and what kept going wrong while it worked.

## How it reaches the switch

The engine is part 1 of step 8.3 of `design.md`, and it is all of it:
the old machine's verbs of scope, puts and views go, and the model's
engine takes their place. The checker and the core move onto it at step
8 above, which is part 2 of 8.3. The measure of 8.3 part 3 runs on it:
each program in orders drawn, the verdict, the fault and the terms
compared, a bound of steps that refuses, and a cap of memory that
reports a program stopped. The old kernel keeps running beside the
checker as the measure of 8.3 until the switch, through the one file it
reaches the engine by (`oracle/conductor.rs`, `engine.md` section 9).

Step 8.4 writes the rest of the elaborator as rules of this engine. At
8.5 the switch is turned: the new elaborator and the checker are the
compiler, `luminus_kernel` and `luminus_elaborator` are deleted, and
the engine has no user left but those two. Nothing of the engine
changes at 8.5.

## What the first whole run must look at

The migration changed what some readers see before anything ran. When the
crates build again and the measure runs, each of these is read in its
lines, definition by definition against the base:
- **A binding's value** (T3): the weak head opens only what a branch
  taught, and conversion opens a definition only where two heads
  differ. A reader other than conversion, `holes_read` and the deciders
  that needs a let-bound value now sees its name.
- **The 5 `Mismatch` of `fixed_integers.lus`** (T3): `holes_read` now
  reads a binding's definition, the cause found and not yet confirmed.
- **The unifier's test scenarios** (T3) read `settled_value`, and are
  checked again.
- **A part's share** (T4): `place` reads the part's type to erase its
  share. Where that type's head is a hole the same rule tells only after
  placing, the rule waits on itself and is stuck.
- **A constructor's declared type** (T4) is read at its weak head, so a
  type written through a definition opens where it did not.
- **`closed_number` and `taken_from`** (T4) compare by conversion, so
  they accept more.
- **Reads by head that wait for a barrier** (T3): a class of proofs, of
  functions, of `Equal`s, of let-bound names or of taught variables has no
  head, so a rule that reads it by head waits for a barrier where it had
  one. Each is counted.

## What the Rust can take as proved

From the final check of `explore/engine-model` at `b14033e5`: `check.sh`
builds; `Print Assumptions` finds the proof of every statement of the
set but one closed under the global context; the search runs 190 named
programs and 200 drawn, 86,272 states and 64,922 pairs of steps, with no
failure; and the pair check holds on 2,165,344 pairs of every named
program. A statement proved outright needs no test of its own in the
Rust beyond the reference above. A premise that rests on the search, and
the one statement with no proof, are checks the Rust keeps in its debug
net (`engine.md` section 11), on the programs of the reference. Each
count is the search's check of it on that run.

| What | Statements | The Rust may take it | What rests on the search |
|---|---|---|---|
| a step reads only the state's items | `sound_` of every verb, `ends_read_groups` | proved | |
| a step of propagation only adds | `grows_` of every verb, `meeting_grows`, `meeting_joins` | proved | |
| a step enabled on less is enabled on more | `rises_` of `AtLeast`, `FinalValue`, `Bound`, `Tell`, `HeadOf`, `Decide`, `TellFact` | proved | |
| what is kept is what is read; a meeting reads the groups alone | `covered_refl`, `meeting_reads_groups` | proved | |
| a frozen value that moves is a fault; a read sees the closure | `frozen_stays`, `reads_see_the_closure` | proved | |
| the index of readers is enough | `waits_on_is_enough` | proved from two premises | `reached_structured` 46,919; `kinds_stay` 349,341 |
| a barrier's decision stays beside other steps | `barrier_stays` | proved from two premises | `beside_keeps_reads` 686; `decision_reads_kept` 17,934 |
| two values of one head in a class have their parts in one class | `one_head_parts_one` | proved from one premise | `reached_met` 131,561 |
| no step reads a list's order | `alike_steps_alike` | proved from its cases, a premise for each verb, a group's own step, the barrier's step and the faults | the pair check of each case, 2,165,344 pairs in all; `wf_reached` 86,272; `running_sources_none` 46,919 |
| a refused run explains with a root | `explains_every_refusal` | proved from two premises | `explaining_keeps_a_root` 3,796; `quiet_explanation_is_the_run` 136 |
| a run that answers explains with none | `explains_only_refusals` | proved from one premise | `a_conflict_explained_is_a_refusal` 36 |
| a trial's own step moves nothing of its frame | `frame_untouched` | not proved | `frame_untouched` 3,375 |
| every order ends alike | `every_order_ends_alike`, the induction over barriers | not in the set | every program in every order |

The premises of `waits_on_is_enough`, `barrier_stays`,
`one_head_parts_one` and the two `explains_` are facts of every state a
run reaches, which an induction over runs would prove; those of
`alike_steps_alike` are lemmas of one step each, at the scale of the old
machine's diamond for the barrier's step. The search covers values as
deep as its programs and up to three blocks. What lies past that rests
on the Rust's own measure (step 8).
