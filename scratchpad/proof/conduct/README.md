# Conducting a run

What the least structure is for the work of a run of the type checker:
which block is checked when, what runs at once on several threads, and
what passes from one to another. The files here are about the engine of
`../Design.v`. `./check.sh` builds them against the design as of the
commit it names, in a directory it removes after. It takes a few seconds
and needs Rocq 9.2 from the opam switch `luminus-model`, with only the
standard library. `Assumptions.v` prints what each theorem rests on:
every one is closed under the global context, with no axiom and nothing
admitted.

Two kinds of file:
- `Verdict.v`, `Optimism.v`, `Reports.v`, `Determinism.v`, `Cells.v`
  and `Frozen.v` are about `Design.v` itself.
- `Order.v` and `Threads.v` are about the model of `../Wakes.v`: a store
  that joins, and checks that are monotone. `Kernel.v` and `Change.v`
  are about small models of their own, stated at the top of each.

## The answer in short

- **No part of the design orders the work.** Checking a program is
  asking one question per block. The order of blocks changes no answer
  (`every_conductor_ends_alike`). What still waits at the end is the
  report of a cycle or of a missing block, and it is the same in every
  order (`done_iff_grounded`). An order bought from the mentions only
  saves the runs of blocks that wait (`ordered_never_waits`). It is a
  policy over cost, like which records to keep.
- **Over the design, for every program of the stated kind: any two
  orders of blocks end at the same facts** (`ends_alike`, Ends.v, at
  e5ab5325). Three things had to hold for it, all in `Design.v` since
  bb532b42:
  - An attempt settles: it does not end with a check of its own still
    kept. Without it the verdict read when a block's question returns
    depends on the order (`verdict_on_return_depends_on_order`,
    `attempt_end_receives_the_refusal`).
  - A refusal settles too. A kept check lets the program go on as if it
    held; where the program then refuses, the design takes the attempt
    back with the kept check in it, and the refusal stands though the
    check never ran (as at 42a8a8e7, over
    the design with attempts that settle). Wherever the design throws a
    state away (an attempt refused, a question refused, a round found
    again), a check kept in it now makes the outcome its wait
    (`refusal_over_a_kept_check_waits`).
  - A cell is named by what made it, not by a count: the path of
    questions open and its place among the innermost rule's cells. With a
    count, the store at the end depended on the order checks were told
    in, and two threads' stores could not be joined; named by its path,
    neither (`woken_cells_are_named_by_their_maker`,
    `cells_of_two_questions_join`). Where no question is open the path is
    empty, so a thread makes no cell there (`top_level_cells_alias`).
- **Where a refusal is reported.** With attempts that settle and blocks
  run as checks that tell their verdicts, waking blocks gives no refusal
  to whoever woke them (`block_check_never_refuses`,
  `waking_blocks_never_refuses`): every refusal is received in the block
  whose program made the check, at the check's own place.
- **Threads.** Any number of threads, any division of the blocks, any
  number of rounds of running apart and joining: one result, the one a
  single thread reaches (`sound_stores_end_alike`). A conflict refuses
  in every order (`conflict_in_every_order`).
- **What crosses frozen is exactly what is final** (`final_is_frozen`,
  `unfinished_snapshot_waits`). A block is handed over where:
  - its question has answered;
  - none of its checks is kept;
  - every fact of it that others read is final.
- **The kernel's verdict depends only on what crossed.** Whatever way
  the elaborator hands over can only make the kernel refuse
  (`any_way_only_refuses`).
- **A change of one line asks nothing new of the conductor.** It tells
  the inputs and asks the same questions, and the records answer
  (`again_is_exact`). The rules run again are those reached from what
  changed, and the walk stops where an answer comes out the same
  (`redone_is_caused`). Judging costs the change, not the program, exactly
  where the store holds the records turned around: for each input, the
  answers that read it (`judging_reads_every_entry`,
  `index_finds_exactly_the_redone`).

In the tables below, "who" says who makes a condition true: the engine
by construction, a feature's author, or whoever conducts the run.

## 1. Is there a conductor?

| Property | Theorem | Condition | Who | What would change |
|---|---|---|---|---|
| Any two orders of blocks, run until nothing changes, end at one store, and everything read of it at the end is the same | `every_conductor_ends_alike` (Order.v) | each block is a monotone check; the store joins | engine (a fact is read only by `Final` or `AtLeast`); feature's author (a semilattice join) | — |
| A block is done at the end exactly where it is grounded: in the program, with every block it needs grounded | `done_iff_grounded` | as above | — | — |
| A block still waiting waits on one that waits too, or on one the program does not have | `stuck_has_stuck_need` | — | — | the report at the end: each check still kept, and the fact it is kept on |
| Where every block comes after those it needs, no block waits | `ordered_never_waits`, `unordered_waits` | the order is read from the mentions | whoever conducts (a policy over cost) | — |
| The verdict read when a block's question returns depends on the order of blocks | `verdict_on_return_depends_on_order`, `attempt_end_receives_the_refusal` (Verdict.v, over the design) | — | — | design: an attempt settles (see below) |
| Run as checks of questions that try the block and tell its verdict, the verdicts are the same in both orders | `settled_verdicts_are_order_free` (over the design) | a block's question does not return while a check of its own is kept; the conductor's check of a block never refuses | engine (an attempt settles); whoever conducts (the verdict is a fact the block's own question tells) | prototype: `program.rs` checks one `Admit`-like question per block instead of calling `verdict` in a loop |
| A refusal decided while a check of the block is still kept waits, so both orders end with the same verdicts | `refusal_over_a_kept_check_waits` (Optimism.v, over the design) | a refusal settles | engine (bb532b42) | — |
| The conductor's check of a block holds or stops whatever the block's verdict; waking such checks refuses nothing | `block_check_never_refuses`, `waking_blocks_never_refuses` (Reports.v, over the design) | the check's rule tries the block and tells its verdict; its answer 0 passes and joins with itself; it assumes 0 where it meets itself | whoever conducts | — |
| A run of the design is a function of where it starts | `deterministic` (Determinism.v) | — | engine | — |
| A block's run from more of other blocks' facts does the same, with the same tells; everything a run adds is the block's own | `more_facts_same_run`, `adds_all` (Locality.v) | a check only of questions whose rules read the block's own facts; tells only of its own facts | feature's author; engine for made cells once #1037's rule is in | — |
| Any two orders of the blocks that end, end at the same facts: every verdict and every fact told | `ends_alike`, `conduct_ends`, `ended_alike` (Ends.v) | as above; facts told once; a fact told by one block; the conductor's question reads the verdict through its guard and tells it inside its attempt | whoever conducts (the question's rule); feature's author | prototype: the conductor's question per block as in `admit` |

**There is no part for ordering work.** The least conductor:
1. tells the inputs (the text of each file);
2. asks one question per block, as a check whose rule tries the block
   and tells its verdict as a fact of the block;
3. when nothing more wakes, reads the verdicts and the checks still kept.

The blocks of a program are themselves an answer: a question about the
sources whose rule reads the files. "When nothing more wakes" is the
end of the engine's waking on one thread, and on several it is a join
after which nothing wakes (part 2).

**Who notices a cycle.** Nobody, while the run goes on. At the end, the
blocks still waiting are the same in every order. Each of them waits on
a block that waits too, or on one the program does not have. So the
checks still kept, each with the fact it is kept on, are the report. To
tell a cycle from a missing block, the report needs which block tells a
fact. That is the fact's question: `GlobalOf { name }` names the block
by its name.

**What the design needed for this.** Three things, all in it since
bb532b42.

1. **An attempt that settles.** As in the
   prototype (`settled` in `engine.rs`): an attempt does not end with a
   check of its own still kept; it stops with that check's wait
   (`run_attempt_unsettled`). A block that waits stops whole, is kept by
   the conductor's check, and runs again when woken. Its first run's
   answers are found in its records.
2. **A refusal that settles.** A check that waits is kept and the
   program goes on as if it held. Where the program then refuses, the
   design took the attempt back, and the kept check with it; the
   refusal stood, though it was decided on a check that never ran. The
   design's single
   principle, applied wherever it throws a state away: a refusal, like an
   answer, is final only where no check kept since it began still waits;
   where one does, the outcome is that check's wait. The places are an
   attempt refused, a question whose rule refuses, and a round found
   again (`run_attempt_unsettled`, `asked_ruled_unsettled`,
   `rounds_unsettled`; `refusal_over_a_kept_check_waits`).
3. **A verdict that is the block's own.** The conductor's check of a
   block must hold whatever the block's verdict is
   (`block_check_never_refuses`). The verdict is a fact the block's own
   question tells, so no refusal is delivered to a block other than the
   one it belongs to (`waking_blocks_never_refuses`). That is how the run
   is conducted, not a part of the engine.

**Where a refusal is reported.** With 1 and 3, every refusal of a check
is received inside the block whose program made the check, in every
order of blocks:
- inside a block's attempt only its own checks are woken (`set_aside`),
  and none outlives the attempt (1);
- the only checks of one block that another's program wakes are the
  conductor's checks of whole blocks, and those refuse nothing (3).

Its place is the check's own, also in every order: a woken check runs
under the contexts it was kept with (`rescope`), and a rule reads its
place from the context in force (#1038, `boundary/Intake.v`,
`place_in_force`, `kept_check_keeps_its_place`).

**How far it holds.** `every_conductor_ends_alike` is over the model of
`Wakes.v`: checks are monotone functions of a store that joins, and a
check makes no cells. Under that model, the conductor's order is not
forced over every design. Two conductors that differ only in their
order end in the same store, so no later step tells them apart. Over
`Design.v`, the counterexamples show where the model's assumptions fail:
a verdict read too early, a refusal decided over a kept check, and
numbered cells. With the changes above, a block that completes has read
only facts that were there, and the model's assumptions are what the
design gives. The settled-form example proves this for one program over
the design; for every program it waits on the design (see "Not
proved").

## 2. Several threads

| Property | Theorem | Condition | Who | What would change |
|---|---|---|---|---|
| Every store a thread reaches from the frozen store is sound: above it, and below every store above it that no check changes | `reached_is_sound` (Threads.v) | checks monotone | engine | — |
| The join of two sound stores is sound; a run from a sound store stays sound | `join_is_sound`, `runs_stay_sound` | the join of two stores is the join of their facts | engine: cells named by occurrence | design: `NewCell` answers the cell's occurrence |
| From any sound store, running to the end ends where one thread ends | `sound_stores_end_alike`, `two_threads_end_alike` | as above; each thread's store only grows from the frozen one | whoever conducts: join only between blocks, never with an attempt open | prototype: a join of two stores over one frozen store (today `Engine::over` stores are read and dropped) |
| A conflict between two threads refuses in every order | `conflict_in_every_order` | the refusal is the top of the store | feature's author (the join) | — |
| Cells named by their path: two threads' questions make two cells, and their stores join | `cells_of_two_questions_join` (Cells.v, over the design) | the cells are made inside a question | whoever conducts: no cell where no question is open | prototype: `Cells::over` numbers on from the frozen store in every thread; name by the path instead |
| Cells named by their path: the order checks were told in changes no name | `woken_cells_are_named_by_their_maker` (over the design) | — | engine (`at_open`) | — |
| Where no question is open, two threads make the same cell | `top_level_cells_alias` (over the design) | — | — | — |
| A naming that gives distinct names within each schedule and one name to a cell in every schedule names each cell by what made it | `identity_is_what_made_it` | — | — | — |
| Numbering in the order made is not such a naming; naming by something two makers share is not distinct | `counting_is_not_schedule_free`, `shape_is_not_enough` | — | — | — |

**What makes it true.** The checks are monotone. A thread's store only
grows from the frozen one by what its checks tell. Joining two stores is
joining the facts they hold. Rounds compose: run apart, join, wake, run
apart again. Every store along the way stays sound, so the end is the
one-thread end.

**What breaks it:**
- **A run's numbering.** The design's state counts the cells made, and
  `NewCell` answers the count. Over one frozen store, two threads each
  make "the next" cell. The prototype's `Cells::over` numbers on from
  where the frozen store ends, in every thread alike. Even on one
  thread, the order in which checks were kept renames the cells.
- **An attempt still open.** A thread's store joined while an attempt
  in it is open could carry tells that the attempt later takes back. So
  a join is made between blocks, and with an attempt that settles,
  between blocks means nothing is open.
- **A check that is not monotone.** It is out by construction: a fact
  is read only as final or as "at least".

**The least identity of a cell** (sent to #1040). Take as the criterion
"the store at the end is the same in every order, on any number of
threads". Then a cell's name is a function of what made it alone, and
distinct for two cells of one run (`identity_is_what_made_it`). What
made a cell is its occurrence:
- the block it was made for;
- the questions asked down to the rule that made it;
- its place among the cells that rule made itself.

Each of these is the same in every schedule, because a rule is a
deterministic function of what it read, and what it read is final. A
count is not such a name. The shape of the question that made the cell,
which is what the key keeps, is not enough either: two occurrences of
one shape would share a hole (`shape_is_not_enough`).

A weaker criterion would let less do: "every observable is the same", up
to renaming cells. Since no key, record or report holds a cell's number,
a partition of numbers among threads would then avoid every alias. But
it needs the conductor to hand out the partitions, and the store at the
end is then the same only up to renaming. The occurrence needs nobody
to hand anything out. A failed attempt that is tried again makes cells
with the same names, and that is right: `undo` dropped every fact told
of them.

**On the catalogue's entry 11.1** ("frozen blocks shared across threads
is implementation only"): it is not only implementation. Sharing a
finished block with no lock is correct because what it holds is final
(part 3). Joining what threads made is correct only with cells named by
occurrence. Both are properties of the design.

## 3. What crosses frozen

| Property | Theorem | Condition | Who | What would change |
|---|---|---|---|---|
| A fact whose answer is final keeps it through every later run: every question, check woken and attempt taken back | `final_is_frozen` (Frozen.v, over the design) | a final answer takes nothing above it | feature's author (the join); engine for facts told once | Design.v: state `final_absorbs` as what `final` means (today a comment) |
| What a guard sees of the handed store is what it sees of every later one | `guards_see_alike` | as above | — | — |
| A run gives back the scope, the contexts in force and the questions open | `frame_is_given_back` (`extent`) | — | engine | — |
| A fact not final, handed frozen, makes a reader wait for what the live store gives it | `unfinished_snapshot_waits` | — | — | — |
| A verdict with a check of the block still kept is not final | `verdict_on_return_depends_on_order` | — | — | design: an attempt settles |

**The moment of handing over** a block (to another thread, a later
block or the next run) is where three things hold:
1. its question has answered (the engine);
2. none of its checks is kept: it is settled (the engine, once an
   attempt settles; until then, whoever conducts, by writing blocks that
   ask rather than check);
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

## What this adds to the design's table (sent to #1037)

| Part | Criterion | Status | Theorem |
|---|---|---|---|
| a conductor's order of blocks | none | **not forced**: a policy over cost, read from the mentions | `every_conductor_ends_alike`, `ordered_never_waits` |
| the report of what waits at the end: the checks still kept, with their facts | a run says why a block was not checked | over the model of `Wakes.v` | `done_iff_grounded`, `stuck_has_stuck_need` |
| an attempt settles: it does not return while a check told inside it is kept | a block's verdict is the same in every order | over the design, by counterexample and one example | `verdict_on_return_depends_on_order`, `attempt_end_receives_the_refusal`, `settled_verdicts_are_order_free` |
| a refusal settles: an attempt refused, a question refused or a round found again with a check kept since it began gives that check's wait | a block's verdict is the same in every order | over the design (in it since bb532b42) | `refusal_over_a_kept_check_waits` |
| a block's verdict, a fact its own question tells | the same; every refusal reported at the block and place of its check | how a run is conducted, no part | `settled_verdicts_are_order_free`, `block_check_never_refuses`, `waking_blocks_never_refuses` |
| a run is a function of where it starts | a block does one thing wherever it is woken | over the design | `deterministic` |
| a cell named by what made it (its occurrence), not by a count | the store at the end is the same in every order, on any number of threads | over every naming, given that criterion | `identity_is_what_made_it`, `woken_cells_are_named_by_their_maker`, `cells_of_two_questions_join` |
| the join of two stores over one frozen store | threads | over the model of `Wakes.v` | `sound_stores_end_alike` |
| what crosses frozen is what is final | what is finished does not change | over the design (if); by example (only if) | `final_is_frozen`, `unfinished_snapshot_waits` |
| for each look, the answers whose record has it (the records turned around), kept across runs | a change of one line redoes almost nothing, at a cost that follows the change | cost only in meaning; held, since derived when read it costs the program | `judging_reads_every_entry`, `index_finds_exactly_the_redone`, `redone_cannot_be_reused` |

## Not proved

- **Several threads over the design.** `sound_stores_end_alike` is over
  the model of `Wakes.v`; over the design, the join of two threads' stores
  and the waking after it are not modelled. With `ends_alike` the parts
  are there: blocks are monotone and deterministic over the design, and
  `Threads.v` composes such checks.
- **Facts several blocks tell.** `ends_alike` assumes each fact is told
  once and by one block. A fact several blocks tell with a join that
  never refuses (#1036: external symbols, shapes, the admitted set) is
  outside it; the model's theorem covers it (`every_order_ends_alike`).
- **The design after e5ab5325.** #1037 has since changed readings
  (8b11b8bc: views, `Check` with no result, conflicts as stops) and is
  changing cells to places and fact keys to `Named | Made`. conduct/ is
  pinned to e5ab5325 and will be ported once, to the result.

## Settled with the other parts

- **A cell that escapes the question that made it.** If a question's
  answer holds a hole its asker decides, two askers of one key could share
  it. They do not: a hole an answer leaves open is a parameter of the
  answer, and each asker supplies holes made at its own occurrence
  (#1040, `../terms/Kept.v`: `askers_share_no_hole`,
  `kept_is_the_template`, `taken_again_is_answered_again`). The condition
  is that a rule sees a hole it made only by the order it made it, so a
  cell's name is compared by identity and never read as a number.
