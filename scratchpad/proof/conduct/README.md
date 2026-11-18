# Conducting a run

What the least structure is for the work of a run of the type checker:
which block is checked when, what runs at once on several threads, and
what passes from one to another. `./check.sh` builds every file against
the design (`../Design.v`) as of the commit it names, in a directory it
removes after; it takes about a minute and needs Rocq 9.2 from the opam
switch `luminus-model`, with only the standard library. `Assumptions.v`
prints what each theorem rests on: every one is closed under the global
context, with no axiom and nothing admitted.

Over `Design.v` itself: `Determinism.v`, `Locality.v`, `Places.v`,
`Ends.v`, `Cells.v`, `Frozen.v` (and `Verdict.v`, what they build runs
from). Over the model of `../Wakes.v` (a store that joins, checks that
are monotone): `Order.v`, `Threads.v`. Over small models of their own,
stated at the top of each: `Kernel.v`, `Change.v`, `Index.v`.

## The answer in short

- **No part of the design orders the work.** Checking a program is
  asking one question per block. Over the design, any two orders of the
  blocks that end, end at the same facts: every block's verdict and
  every fact each block told (`ends_alike`). What still waits at the
  end is the report of a cycle or of a missing block. An order read
  from the mentions only saves the runs of blocks that wait
  (`ordered_never_waits`): a policy over cost, like which records to
  keep.
- **What the design needed for it, all now in it** (#1037):
  - an attempt, a question or a round that ends with a check of its own
    still kept gives that check's wait, so no answer and no refusal is
    decided on a check that has not run;
  - a check's and a tell's continuation receive nothing: a refusal is a
    stop that only an attempt catches;
  - a cell is named by what made it: a hole by the keys of the questions
    open and its place inside them, never by the conductor's position
    or a count (`identity_is_what_made_it`), so a block runs alike
    wherever the conductor asked it (`moved_all`).
- **Threads.** In the model: any number of threads, any division of the
  blocks, any number of rounds of running apart and joining, one result
  (`sound_stores_end_alike`); a conflict refuses in every order.
- **What crosses frozen is exactly what is final** (`final_is_frozen`,
  `unfinished_snapshot_waits`).
- **The kernel's verdict depends only on what crossed**, and any way the
  elaborator hands over can only make it refuse (`any_way_only_refuses`).
- **A change of one line** asks nothing new of the conductor; it costs
  what the change touches exactly where the store keeps, for each input,
  the answers that read it (`judging_reads_every_entry`,
  `index_finds_exactly_the_redone`).

In the tables, "who" says who makes a condition true: the engine by
construction, a feature's author, or whoever conducts the run.

## 1. Is there a conductor?

| Property | Theorem | Condition | Who |
|---|---|---|---|
| Any two orders of the blocks that end, end at the same facts | `ends_alike`, `conduct_ends`, `ended_alike` (Ends.v) | facts told once; each block tells only its own facts and never its verdict; it checks only questions whose rules read its own facts; the rules it reaches have no guard; the conductor's question per block is `admit` | feature's author; whoever conducts |
| A run of the design is a function of where it starts | `deterministic` (Determinism.v) | — | engine |
| A block's run from more of other blocks' facts does the same, with the same tells; what a run adds is the block's own | `more_facts_same_run`, `adds_all` (Locality.v) | as above | feature's author |
| A block's run does not depend on where the conductor asked it | `moved_all` (Places.v) | a hole is named inside its block | engine |
| The conductor's check of a block holds or stops, whatever the block's verdict; waking such checks refuses nothing | `block_check_never_refuses`, `waking_blocks_never_refuses` (Ends.v) | as above | whoever conducts |
| In the model: any two orders end at one store, and a block is done at the end exactly where it is grounded | `every_conductor_ends_alike`, `done_iff_grounded` (Order.v) | blocks are monotone checks | — |
| A block still waiting waits on one that waits too, or on one the program does not have | `stuck_has_stuck_need` | — | — |
| Where every block comes after those it needs, no block waits | `ordered_never_waits`, `unordered_waits` | the order is read from the mentions | whoever conducts (cost) |

**There is no part for ordering work.** The least conductor:
1. tells the inputs (the text of each file);
2. checks one question per block, whose rule (`admit`) reads the block's
   verdict through its guard and does nothing once it is told, and
   otherwise tries the block's program and tells its verdict, all
   inside one attempt;
3. when nothing more wakes, reads the verdicts and the checks still
   kept.

Why `admit` is so: the design's waking runs a list taken before nested
waking ran some of its checks, so a block may be asked again after it is
done; the guard makes that a no-op. The verdict is told inside the
attempt whose end wakes every check kept before it, so a block that
waits on the verdict is tried again.

**Who notices a cycle.** Nobody, while the run goes on. At the end
every block is done, or kept where it stops on a fact still absent
(`conduct_ends`); each kept block waits on one that waits too or on one
the program does not have. The checks still kept, each with the fact it
waits on, are the report.

**Where a refusal is reported.** Inside a block's attempt only its own
checks are woken, and none outlives the attempt; the only checks of one
block that another's program wakes are the conductor's checks of whole
blocks, and those refuse nothing. So every refusal is received in the
block whose program made the check, at the check's own place (#1038,
`boundary/Intake.v`, `place_in_force`, `kept_check_keeps_its_place`).

**How far it holds.** `ends_alike` is over the design, for every
program of the stated kind. The condition that a block checks only
questions reading its own facts is that of `Locality.v`'s simulation;
#1039 is proving the general case (`rules/`), which would drop it. Facts
several blocks tell are outside it (see "Not proved").

## 2. Several threads, and the identity of a cell

| Property | Theorem | Condition | Who |
|---|---|---|---|
| Every store a thread reaches from the frozen store is sound; the join of sound stores is sound; from any sound store the end is the one-thread end | `reached_is_sound`, `join_is_sound`, `sound_stores_end_alike`, `two_threads_end_alike` (Threads.v, model) | checks monotone; each thread's store only grows from the frozen one; join only between blocks | engine; whoever conducts |
| A conflict between two threads refuses in every order | `conflict_in_every_order` | the refusal is the top | feature's author |
| A naming the same in every schedule and distinct within a run names each cell by what made it; a count is not such a naming; a shape two makers share is not enough | `identity_is_what_made_it`, `counting_is_not_schedule_free`, `shape_is_not_enough` | — | — |
| Over the design, the order checks were told in changes no hole's name | `woken_cells_are_named_by_their_maker` (Cells.v) | — | engine |
| Where no question is open, two holes have one name | `top_level_cells_alias` | — | whoever conducts: no cell where no question is open |

What makes threads join: checks are monotone, a thread's store only
grows from the frozen one, and joining two stores joins the facts they
hold, which needs a cell named by what made it. Sharing a finished block
with no lock is correct because what it holds is final (part 3); joining
what threads made is correct only because cells are named so. Both are
properties of the design, not of an implementation.

## 3. What crosses frozen

| Property | Theorem | Condition | Who | What would change |
|---|---|---|---|---|
| A fact whose answer is final keeps it through every later run: every question, check woken and attempt taken back | `final_is_frozen` (Frozen.v, over the design) | a final answer takes nothing above it (`final_is_kept`) | feature's author (the join); engine for facts told once | — |
| What a guard sees of the handed store is what it sees of every later one | `guards_see_alike` | as above | — | — |
| A run gives back the scope, the contexts in force and the questions open | `frame_is_given_back` (`extent`) | — | engine | — |
| A fact not final, handed frozen, makes a reader wait for what the live store gives it | `unfinished_snapshot_waits` | — | — | — |

**The moment of handing over** a block (to another thread, a later
block or the next run) is where three things hold:
1. its question has answered (the engine);
2. none of its checks is kept: it is settled (the engine: an attempt
   does not end, answered or refused, with a check of its own kept);
3. every fact told of it that another reads is final, told once or
   sealed by its own last tell (the feature's author).

What is final then is:
- its answer;
- the facts told of it;
- its verdict;
- the way the kernel followed;
- the record of what it read.

What is not final is left behind:
- its scope and contexts, which are given back by `extent`;
- its checks, of which none is left;
- its cells, which the admitted term no longer mentions.

A set that several blocks add to (instances, for one) is not final at
any one block. Each block's part travels in that block's answer, and
whoever reads the set joins the parts. That is the design's rule on
facts, and the reason it holds is `unfinished_snapshot_waits`.

**What crosses, and when.** #1038 (`../boundary/Leaving.v`) proves what
must leave a block: the term, its type, the facts others read, the way,
and the record. This part adds when they leave, and the condition under
which they can leave frozen. None of it is in addition to theirs; their
five are what is final at the moment above.

**How far it holds.** "Exactly what is final" has two directions. The
"if" is proved over the design for every run: a final fact cannot
change. For the "only if", one example is proved: a fact that may still
improve, read from a frozen copy, leaves the reader waiting where the
live store would let it go on. Getting it there takes a channel back (a
join and a wake), which is no longer "frozen".

## 4. The elaborator and the kernel

| Property | Theorem | Condition | Who | What would change |
|---|---|---|---|---|
| The kernel's verdict depends on the kernel's store and on what crossed, nothing else of the elaborator's store | `verdict_reads_only_what_crosses` (Kernel.v) | the kernel runs in a store of its own | engine (two stores; the prototype's two contexts) | — |
| Whatever way crosses, the kernel admits only what the theory accepts | `any_way_only_refuses` | the kernel follows the way and checks each step | the kernel's rules (they do not search) | — |
| What says a block is admitted carries the kernel's check, and nothing else makes one | `admitted_is_valid` | its one constructor needs the check | the types | real compiler: `Admitted`, made only by `Kernel::admit`; prototype: a fact only the kernel's rule tells (`untold_stays_untold`, #1038) |
| Where the elaborator found a way the kernel follows, the block is admitted | `found_is_admitted` | one rule text, two readers | feature's author (`rules/Readers.v`) | — |
| What must cross: the term, the way, and the facts later blocks read | `the_way_leaves`, `what_leaves_is_read` (#1038, `../boundary/Leaving.v`) | — | — | — |

What crosses from the elaborator to the kernel:
- the block's term, with every hole replaced, so no cell of the
  elaborator crosses;
- the way each comparison took, named by the part it was asked for
  (`rules/Handing.v`, `by_slot_is_exact`);
- the identities of the admitted blocks it mentions, which the kernel
  resolves in its own store.

Nothing the elaborator told crosses as a fact the kernel trusts. The
kernel's store grows only by blocks it admitted, so it is a function of
the sequence of what crossed.

**How far it holds.** `Kernel.v` is a model in which "depends on nothing
else" is true of the types. Its content is the condition: the kernel
runs in a store of its own, and follows rather than searches. The
lower bound, that the way must cross, is #1038's over the design.

## 5. A change of one line

| Property | Theorem | Condition | Who | What would change |
|---|---|---|---|---|
| Asked again and answered by records where they hold, every answer of run 2 is the one its rule gives on run 2's inputs | `again_is_exact` (Change.v) | the record with cutoff (`../Cutoff.v`) | engine | — |
| A rule runs again exactly where something its record read gives another value now | `redone_iff_a_look_changed` | — | — | — |
| That is an input it read that changed, or a question it asked that was redone and came out different | `redone_is_caused` | — | — | — |
| Records cross to the next run frozen | `final_is_frozen`, `handle_is_not_a_read`, `key_is_forced` | a record holds values under keys with no run numbering | engine | — |

**What the conductor must do: nothing beyond part 1.** It tells the
inputs and asks the blocks' questions. Each answer is found in its
record where the record holds, and by its rule where it does not. The
rules run again are those reached from what changed through what read
it, and the walk stops where an answer comes out the same. Part 5 adds
to the store, not to the conductor: records kept from one run to the
next.

**Judging, and the index of readers** (Index.v).

| Property | Theorem | Condition | Who | What would change |
|---|---|---|---|---|
| A judge given the changed inputs and the records, and nothing else, reads every entry of every record it lets stand | `judging_reads_every_entry` | the judge is sound for any records | — | — |
| Given, for each look, the questions whose record has it, the questions found from the looks that changed are exactly those redone | `index_finds_exactly_the_redone` | — | engine: the index, written with the records | prototype and design: the records turned around, kept across runs |
| None of those can be given again soundly | `redone_cannot_be_reused` (`record_is_forced`) | — | — | — |

So with the index, the work of a run after a change is the questions that
read something that changed, and those that read their answers while an
answer comes out different, which is the least any sound scheme runs
again. Without it, the work is every record of the program: an entry not
read could name the input that changed.

The index holds no information the records do not: it is the records
turned around, one entry for each entry of a record, so writing it costs
what writing the records costs. Derived where it is read, it would cost
the whole program at every run (`judging_reads_every_entry`), so it is
held from one run to the next beside the records. In meaning it is cost
only: the answers are the same without it (`again_is_exact`). For "a
change of one line redoes almost nothing" it is a part the store must
hold, and it is the index the kept checks already have (each check by the
fact it waits on), kept across runs.

## What this adds to the design's table

| Part | Criterion | Status | Theorem |
|---|---|---|---|
| a conductor's order of blocks | none | **not forced**: a policy over cost, read from the mentions | `ends_alike`, `ordered_never_waits` |
| one question per block, as `admit` | a block's verdict is the same in every order | how a run is conducted, no part | `ends_alike`, `block_check_never_refuses` |
| the report at the end: the checks still kept, with their facts | a run says why a block was not checked | over the design | `conduct_ends` |
| a cell named by what made it, a hole inside its block | the store at the end is the same in every order, on any number of threads | over every naming, given that criterion | `identity_is_what_made_it`, `moved_all` |
| what crosses frozen is what is final | what is finished does not change | over the design (if); by example (only if) | `final_is_frozen`, `unfinished_snapshot_waits` |
| for each input, the answers that read it, kept across runs | a change of one line costs what it touches | cost only in meaning; held, since derived when read it costs the program | `judging_reads_every_entry`, `index_finds_exactly_the_redone` |

## Not proved

- **Several threads over the design.** `sound_stores_end_alike` is over
  the model; over the design the join of two threads' stores and the
  waking after it are not modelled. The parts are there: a block's run
  is deterministic, local and independent of where it was asked.
- **Facts several blocks tell.** `ends_alike` takes each fact told once
  and by one block. A fact several blocks tell with a join that never
  refuses (external symbols, shapes, the admitted set) is outside it;
  the model's theorem covers it.
- **Checks of any question.** `Locality.v` needs a block's checks to be
  of questions reading its own facts; #1039's `persistence` (`rules/`)
  is the general case.

## Settled with the other parts

- **A cell that escapes the question that made it.** A hole an answer
  leaves open is a parameter of the answer, and each asker supplies
  holes made at its own occurrence (#1040, `../terms/Kept.v`:
  `askers_share_no_hole`, `kept_is_the_template`,
  `taken_again_is_answered_again`).
