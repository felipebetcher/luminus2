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
- **the programs**: the named programs of `holes.ml` and the drawn
  ones, written once as data (their rules and their expected ending)
  and run by both. The Rust ports them as tests of `luminus_machine`,
  each a program and what the engine must say of it (`tests/CLAUDE.md`);
- **what is compared**: for each program, every block's verdict, the
  fault, each fact Root holds and each hole a block settled, in every
  order the Rust's drawn orders take; explaining, the roots and the
  least roots;
- **what is counted**: the states the search reaches, the meetings, the
  equation tasks, the part holes made and the barriers taken. The Rust
  counts the same on the same program, so a count that differs points at
  the step that differs.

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

## What the Rust can take as proved

From `../proof/NECESSARY.md` ("The set and its checks" and "What the
set rests on"), as it stands when the Rust starts. A statement proved
needs no test of its own in the Rust beyond the reference above; one
that rests on the search is a check the Rust keeps in its debug net
(`engine.md` section 8), on the programs of the reference.

| What | Statements | The Rust may take it | What rests on the search |
|---|---|---|---|
| a step reads only the state's items | `sound_` of every verb but `Ret`, `ends_read_groups` | as proved | |
| a step of propagation only adds | `grows_` of every verb but `Ret`, `meeting_grows`, `meeting_joins` | as proved | |
| a step enabled on less is enabled on more | `rises_` of `AtLeast`, `FinalValue`, `Bound`, `Tell`, `HeadOf`, `Decide`, `TellFact` | proved from `chain_unfailed`, a premise the contract takes | `chain_unfailed`, 127,459 checks |
| what is kept is what is read | `covered_refl` | proved of running states (`covered_running`) | |
| a meeting reads the groups alone | `meeting_reads_groups` | proved from the two modes equal | |
| a frozen value that moves is a fault | `frozen_stays` | as proved | |
| a read sees the closure | `reads_see_the_closure` | as proved | |
| the index of readers is enough | `waits_on_is_enough` | proved from `reached_structured` and `kinds_stay` | both, 25,841 and 173,552 checks |
| a barrier's decision stays beside other steps | `barrier_stays` | proved from `beside_keeps_reads` and `decision_reads_kept` | both |
| two values of one head in a class have their parts in one class | `one_head_parts_one` | proved from `reached_met` | `reached_met` |
| an explanation has a root exactly where the run refuses | `explains_every_refusal`, `explains_only_refusals` | proved from `explaining_keeps_a_root`, `quiet_explanation_is_the_run`, `a_conflict_explained_is_a_refusal` | all three, 3,034, 116 and 29 checks |
| the return to a frame | `sound_ret`, `grows_ret` | not proved | their checks |
| no step reads a list's order | `alike_steps_alike` | proved by verb from cases, most of them lemmas | the pair checks of each verb, with `PAIRS=1` |
| a trial's own step moves nothing of its frame | `frame_untouched` | not proved | `frame_untouched`, 3,358 checks |
| every order ends alike | `every_order_ends_alike`, the induction over barriers | not in the set | every program in every order |

The search covers values as deep as its programs and up to three blocks.
What lies past that, deeper values and more blocks, rests on the Rust's
own measure (step 8).
