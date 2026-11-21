# How work waits, and how it runs on many threads

A design for a decision. Nothing here is built. It replaces the
proposal on computations that wait in place, whose measurements it keeps
as its baseline.

Each claim says what stands behind it:
- **proved**: a theorem of `scratchpad/proof/`;
- **searched**: every case up to a bound, by a program in this branch;
- **measured**: a count or a clock on the real checker;
- **prototyped**: a throwaway program, measured, then deleted;
- **simulated**: a trace measured on one thread, replayed under a model
  of a schedule on P workers;
- **argued**: an argument only. It is not settled.

## The question

Two problems were posed as one.

**Waiting.** Inside a rule, evaluation, conversion, layout and properties
are plain functions. When one reads an answer its rule has no reply to,
the step gives up. The rule asks the question, adds the reply, and takes
the whole step again from its start (`luminus_checker/src/waiting.rs`,
`settled`). Holes of the coming elaborator make this unsafe: a step taken
again fills a hole again and makes fresh holes again.

**Threads.** Asking a question is a call: the question's rule runs on a
frame above the asker's, in the same task. In the checker only one task
is ever ready. So nothing inside a block runs in parallel, and drawn
orders (`Machine::draw_order`) change nothing, so no test sees a second
order.

### The numbers

From the earlier round, on the programs net (420 programs, 29,011
blocks), measured:

| What | Count |
|---|---|
| Computations (calls of `settled`) | 22,334,274 |
| Computations taken again | 122,076 (0.55%) |
| Steps of computation, all runs | 80,447,226 |
| Steps in runs thrown away | 15,353,767 (19%) |
| … after the first missing answer | 9,262,210 (60% of those) |
| Levels deep at the first missing answer: mean / most | 1.3 / 21 |
| Time of the checker's runs of the machine / thrown away | 34.6 s / 3.4 s |
| An engine step | about 107 ns |

This round, on the same net (29,012 blocks), measured with counters on a
scratch branch:

| What | Count |
|---|---|
| Asks that ran a rule | 5,286,146 |
| Asks taken from the memory | 2,093,964 |
| Asks into a round | 1,414,643 |
| Asks answered at once (a question open on the asker) | 42,942 |
| Asks that ran a rule, per block | 182 |
| Engine steps inside an ask, median | 4 to 8 |
| Time inside an ask, median | under 4 µs |
| A rule's own time per ask that ran it, mean | 4.7 µs |
| An ask in the engine's speed example | 499 ns (108 ns a step) |

So an ask is coarse. Its rule does about 4.7 µs of its own work on
average. The engine's part of an ask is about 0.5 µs.

## Are the two problems one?

The user's intuition was tested link by link. It holds in part.

1. **One question asked as a task gains nothing.** The asker has no step
   while its question runs: it waits for the answer either way. A task of
   its own and a frame above the asker are the same run, step for step,
   but for the steps that pass the answer back. *Argued* (a stuttering
   simulation, not written down). So Machine.v's call is not what keeps
   the checker on one thread.
2. **Parallelism needs several things in flight from one rule.** Machine.v
   has that already: a check is a task beside the rule that made it. A rule
   that asks several questions at once can be written with checks and
   holes: each question past the first is checked on a hole of its own,
   its rule tells the hole what it found, and the asker reads each hole
   once the others are asked. *Proved* to end alike in every order:
   `ends_alike` (rules/Closing.v) holds for every program, and this is a
   program. *Searched*: four programs in `../proof/search/wide.ml`
   ("Asks: …") end alike in every order, and the quick check passes.
3. **Running a question first, on the asker's thread, is one schedule.**
   Machine.v's `run` takes any step enabled, so "the newest task first"
   is one choice of `pick`. *Proved* by the same theorem; *searched* by
   the same programs in every order.
4. **The real link: no thread ever blocks.** A rule waits by yielding,
   which is data. A computation inside a rule can wait in place only if
   its continuation is data too: that is the resumable computation. Then
   a thread that meets a question another thread is computing parks the
   task and takes other work. No thread blocks, so there is no pool to
   grow (Lean grows its pool by one for each `Task.get`), no deadlock
   handler (rustc's), and no unrelated work run under a waiting stack
   (Rayon's `wait_until`). *Argued.*
5. **But threads do not need the resumable computation.** Taking a step
   again is also data and also deterministic: it works on many threads as
   it does on one, throwing away the same 19%. What needs resumption is
   holes, and the principle "wait in place of doing again". *Argued.*
6. **One verb serves both.** A rule asking several independent questions,
   and a computation that stopped on several independent questions, both
   end in the same verb: `Asks`. *Argued.*
7. **One question asked by many is the memory's matter, not the
   semantics'.** In Machine.v every ask runs its rule. Today the engine
   does the same: a question running in another task is run again in the
   asker's task (`task.rs`, `enter_rule`, then `memory.rs`, `take`, which
   finds no record of a run not yet ended). Only a question open on the
   asker's own frames is caught (`AsksItself`). Waiting for the other
   run is a memo, and a memo may save work, never change an answer.

So the two problems meet in one design, but not because asking is a
task. They meet because every wait must be data, and because `Asks` is
the one door to parallelism for rules and computations alike.

## The design

### 1. The semantics: Machine.v does not change

- `Ask` stays a call.
- `Asks [q1, …, qn]` is new in `luminus_rules`. Its meaning is the
  program of point 2 above: each question runs as a task beside the asker,
  in the asker's space, and the asker goes on once every answer is in.
  It is a derived form, so `ends_alike` covers it with no new proof.
- The answers come back **in the order of the questions**, whatever order
  they were found in. A rule that stops at the first refusal stops at the
  first in its list. So the fault a block reports does not follow the
  schedule. *Argued* (by construction).
- Question i runs at the place the i-th of n asks in turn would run at.
  A place is advanced past an ask whatever the ask did (Machine.v,
  `back_to`), so this place is fixed before anything runs, and the names
  a question makes are the same in every schedule. *Argued.*
- `Asks` means "asked whatever the others answer". It may answer a
  program that asking in turn leaves stuck: one question reads a fact the
  other tells. *Searched*: "Asks: two questions in flight, the first
  reads what the second tells" answers in every order; "the same two
  asked in turn" is refused as stuck.
- A rule may use `Asks` only where it would ask every question whatever
  the others answer. Asking the argument of a call before the function
  is known to have that type is not that: it checks a term against a
  type that may not stand. Where `Asks` fits is the rule's author's
  claim; `language/` decides it.

What the Rust primitive must keep of the derived form, and what would
prove it, is under "The proofs".

### 2. The computation that waits in place

This is the earlier round's candidate B, unchanged in its core. The
measurements above still argue for it. The two other candidates stay as
they were weighed there: each level a coroutine (A) puts a cost on 22
million computations that never stop, and computations as questions (C)
costs more in asks than it saves.

- A computation stays a plain function returning `Result<_, Wrong>`.
- A missing answer **stops** it. The stop unwinds by `?`.
- Each **resume point** the stop crosses adds one frame: what its level
  needs to go on. Frames are `Copy` and hold handles only.
- At the top, the frames are frozen into one array in `Kept`. The rule
  holds it by a `Copy` handle, which has no equality, so it can be no
  question, answer or key.
- **One driver** in `waiting.rs` takes the frames up, innermost first,
  once the replies are in. A frame that stops again puts its new frames in
  front of those left.
- A level that is not a resume point is taken again from the nearest
  resume point around it. Today's design is the case where the rule's step
  is the only resume point.
- **Several questions at once.** A computation over independent parts
  (the arguments of two spines compared, the fields of two records) runs
  each part through one combinator. A part that stops does not stop the
  others. The stop then holds every part's frames and every question
  wanted, and the rule asks them as one `Asks`. *Measured* on the net:
  of 21.3 million computations, 68,607 stop at all (0.32%), with 124,412
  stops. 40% of the stops want more than one question (2: 20,399; 3:
  12,442; 4 to 7: 13,959; 8 or more: 3,400). Asking at each stop every
  question it wants would make 60% of the stops (74,725) and ask
  122,165 questions, of which 9% (11,005) the computation never reads
  once it ends. On a program and its library, 27% of stops want more
  than one. So gathering saves a few stops and asks some questions for
  nothing, and the time inside those asks is small. The combinator is
  not needed for speed: the computation that waits in place stands
  without it. Build it only if a rule needs it for its own sake.
- **Holes, by type.** Making a hole and filling one need a token that
  only the driver makes, and only for a frame's re-entry. So a level that
  is taken again cannot make or fill a hole: it does not have the token.
  The rule "every level with an effect is a resume point" is then held by
  the compiler. On many threads nothing more is needed: a hole is a cell
  named by its place, and places do not follow the schedule. *Argued.*
- The budget stops counting work taken again. A budget belongs to one
  computation (`Budget::new()` in the rule that runs it) and counts only
  its own steps, so no budget follows the schedule. *Argued* from the
  code.

### 3. The scheduler

One pool of worker threads for the whole run. Blocks and the tasks of
every block are its work.

- **Deques.** Each worker has a deque of tasks (Chase and Lev, SPAA
  2005). The owner pushes and pops at one end; a thief steals at the
  other.
- **Work first.** For `Asks [q1, …, qn]`, the worker pushes the tasks of
  q2 … qn and runs q1 at once on its own frames. When q1 returns, it pops
  q2, unless a thief took it. This is child stealing, not Cilk's
  continuation stealing. In Cilk the parent works between two spawns, and
  that work is what a thief takes. `Asks` names every question before any
  runs, so what is left of the asker after q1 is exactly the other
  questions. *Argued.*
- **The join.** The asker keeps a count and a slot for each answer. The
  worker that fills the last slot pushes the asker on its own deque.
- **Waking.** A tell that wakes a task pushes it on the teller's deque:
  the task will read what the teller just wrote.
- **A worker with nothing to do** steals from a deque chosen at random.
  Failing that, it takes the ready block that heads the longest chain of
  blocks still to check. Failing that, it sleeps until work is pushed.
- **Frames move by copy.** A rule's frames are `Copy`, kept in a table of
  their rule's type (`luminus_rules`, `listing.rs`). Each worker has its
  own tables. A stolen or woken task that lands on another worker copies
  its frames there. Under work first, the steals are few (Frigo,
  Leiserson and Randall, PLDI 1998: O(P·T∞) steal attempts).
- **Each worker allocates from a cache of its own.** The system
  allocator of this Mac is what threads of one process contend on (see
  "A real run on threads"). The binary's global allocator keeps, for
  each thread, free lists of small sizes over slabs it takes from the
  system, so an allocation and a free touch nothing another worker
  writes. *Prototyped.* What a block's world drops is freed on the
  worker that checked it; a block frozen and dropped elsewhere frees
  into that thread's lists, which a real one must bound.

**One question asked by many.** The memory keeps, for each key, the
task running it, if any. Where a task asks a question:
1. a question open on the asker's own frames answers at once, as today;
2. a record that holds where it is asked is taken, as today;
3. else, where another task runs the question and is **stepping** (not
   waiting on a fact, not itself waiting on a run), the asker waits for
   that run, and asks again when it ends;
4. else the asker runs the question itself, beside any other run of it.

A task that stops stepping lets its waiters go, and each asks again. So
a wait always points at a task that is stepping, and a stepping task
ends, waits on a fact or waits on a run in finitely many steps (each run
ends: the budget refuses where one would not). So no wait lasts for
ever. When a run ends, its waiters take its record only where it holds
for them: what the questions open said of each question the run asked
must be what they say for the waiter. Otherwise the waiter runs the
question itself. This is the memory's rule today, and Memory.v's
`replays` proves a record taken where it holds gives the run's answer.
*Searched*: `threads/once.py` runs every interleaving of 34,398 systems
of two tasks and two questions (each rule up to two steps of asks, reads
and tells), and every ending is the ending of the machine with no memory,
with no task left waiting on a run and no cycle of steps. Waiting on a
run whose task is not stepping deadlocks, and taking a record without
checking what is open gives another answer: each variant fails the
search. This is the rustc and Salsa question with one difference: their
fall-back on a cycle is an error, ours is "run it yourself", which is
always correct. So we need neither rustc's deadlock handler nor Salsa's
graph of who waits on whom: a waiter is let go as soon as the task it
waits on stops stepping.

What the wait saves is small. *Simulated* on a program and its library
(1,162 blocks, 162,467 asks taken from the memory on one thread), with
`Asks` where the probe below shows the questions independent: on 4, 8
and 16 workers, 1.4%, 2.4% and 3.2% of those asks find no record. In
about nine misses of ten the record's run has not started: it waits on
a deque, the asker runs the question, and the run, when popped, takes
the asker's record. Only a run already stepping is done twice, and
doing each of those again costs 0.05%, 0.14% and 0.24% of the work. So
rule 3 is a memo worth a fraction of a percent. Build it last, if at
all: without it, rule 4 holds everywhere and the answer is the same.

**Settling without a global lock on every step.** The engine counts,
for each space, the tasks active in it (`choosing.rs`, `recount`): a
running task in every space around it, a task blocked on a fact only in
the spaces strictly inside the one that made the fact. A space with a
count of 0 may be stable. On many threads:
- a tell takes the fact's lock, joins, and wakes under it each task
  whose threshold now holds, counting the woken task before it lets go;
- a read takes no lock where the value already meets its threshold;
  otherwise it takes the lock, reads again, and registers as a waiter;
- a count is an atomic word, changed in place;
- a step of a space takes the machine's settle lock: one at a time, the
  innermost first, as today, and only of a space whose count is 0.

*Measured* on the net (29,012 blocks, 25.1 million task steps): 98.6%
of task steps take no fact lock, and a step takes 0.016 on average.
Tells are 0.0175 a step; the checker reads no fact by `AtLeast` or
`Final`, and the one wait on a fact in each block is the block's own.
The settle lock would be taken 226,278 times (7.8 a block, at most 492),
against 1,583,911 rounds started (1,414,643 asks into a round, and the
rounds run again): most rounds end with no step of a space. It
would be held for 1.05% of all work, and in every block over 50 ms for
at most 4.1% of the block's span with `Asks`. Workers of one block
would find it free at least 96% of the time, so they would not queue on
it. Blocks where it is held longer are blocks of under a millisecond,
whose one or two settles close them, with nothing beside them to wait.

A task step takes no lock but a fact's. A space whose count is 0 has no
task in it that can step, and no task outside it can tell a fact its
tasks wait on, since a tell stands on a fact made in its frame (Machine.v,
C1). So the settle step acts on a part of the machine no other thread
touches. A teller stands inside the space that made the fact it tells, so
it is counted wherever the task it wakes is to be counted, until its step
ends: no count reaches 0 while a woken task is on its way to a deque.
*Searched*: `threads/quiescence.py` runs every interleaving of 39,529
systems on two worker threads and one settler (a frame and an attempt
inside it; tasks of up to two steps of tells, reads and conflicts),
19,604,920 states. Wherever a space steps, Machine.v's `settled` holds of
it; where nothing can move, no wake was lost and every count is what a
scan finds. A reader that registers without the lock, or a teller that
uncounts itself before it counts the task it woke, fails the search.

What the search does not cover: the steps of a space other than refusing
a stuck attempt and failing one by a conflict (keeping a group, freezing
a fact, opening a trial, a round run again). Each acts only on a part
whose count is 0, by the argument above. *Argued.*

**Conflicts, refusals and faults.**
- A conflict fails its attempt at once: an atomic mark on the attempt,
  the first one wins, and the attempt's waiter goes on at once with the
  fixed refusal. Tasks of the attempt on other workers see the mark at
  their next step and leave, uncounting themselves. Until then they can
  write only inside the attempt (C1) and into the memory, whose records
  hold for whoever their reads hold for. *Searched* for the counts
  (`quiescence.py`, programs with `fail`); *argued* for the rest.
- The log (`said`) is written in whatever order things were met.
  Machine.v already says which conflict comes first follows the order.
  On many threads it differs from run to run, so it is read sorted by
  place. The verdict and its data do not depend on it.
- A fault (a fact read whole moved after its freeze) ends the run. It is
  a defect of the rules, not of the program, and whether it happens may
  follow the order (rules/Closing.v says so). On many threads it may
  appear in one run and not the next. The tests below are what find it.

### 4. Blocks are tasks of the same pool

A block is checked by a machine of its own, over a `World` of its own,
reading only the frozen blocks it imports (`Arc<Block>`). Today the CLI
checks files in parallel (`luminus_cli/src/parallel.rs`, `in_order`),
the blocks of a file in turn, and the checker runs inside the kernel's
check of each block as its measure (`luminus_kernel/src/oracle`).

In the design a block is a root task of the pool. It is ready once every
block it imports is checked. A ready block waits in one queue, ranked by
the longest chain of blocks behind it. A worker with nothing in its
deque and nothing to steal takes the head of that queue. Within the
block's machine its tasks are like any other: a worker idle in a small
block can steal from a large one.

While a block's machine runs on one worker at a time, its world is that
worker's alone: the stores below stay as they are today, and only the
frozen blocks cross, as they do now.

### 5. The stores across threads

Within a block, tasks on several workers share its world:

| Store | Today | Across threads |
|---|---|---|
| `Arena`, `Interned` | one thread; handles numbered in push order, equality only | a chunk for each worker, read by all; interning through a table split in shards, each under a lock |
| `Filled` | one thread; filled once with a pure value | the same, its table in shards; two workers may fill one key, with equal values |
| `Kept` | one thread; not `Sync`; an array grown in place at the end of its chunk | a store for each worker, read by all, written by its owner only: an array whose chunk is another worker's is copied before it grows |
| keys of questions (`names.rs`) | interned in one table | interned in shards; equality only |
| the memory's records | one table | a table in shards; a record frozen once kept |
| facts and layers | one table | a lock for each fact, as above |
| a rule's frames | a table for each rule type | a table for each worker and rule type |

How often a task step writes each store, *measured* on the net (25.1
million task steps): the world's interning tables 6.2 times (157
million, of which 23.2 million make a new value, 0.92 a step); arenas
1.13; `Filled` 0.57; the keys of questions 0.35; the memory 0.29
lookups and 0.10 records kept; facts 0.016. So inside a block shared by
workers, the hot shared structure is the interning table, not the facts
or the settle lock. Most interns (85%) find a value already there, so
the table's lookups must take no lock, and only a new value may take
one.

What stays deterministic, and why:
- Numbers. Every handle a rule sees is compared for equality only
  (`shareable.rs`), and its number follows the order of the pushes. Two
  equal values interned are one handle, whatever the order. Numbering by
  worker chunk changes the numbers and nothing a rule can read. *Argued*;
  the type makes the comparison the only thing a rule can do with a
  handle, and the tests below look for a hash or a sort that reads the
  number.
- A value made by two workers at once is one handle, by the interning
  table's lock. *Argued.*
- What a frozen block holds crosses with no lock and no copy, as today.

### 6. The tests that make a dependence on order visible

With `Asks`, several tasks are ready, so orders differ for real.
1. **Drawn orders on the nets.** Each block in some orders drawn by
   `Machine::draw_order`: the verdict, its data, the block's facts and its
   table of levels must be the same.
2. **Threads on the nets.** The same, on 1, 2 and 8 workers. The
   prototype below already compared the verdicts of 1,174 blocks on 1 to
   10 threads: all the same (*measured*, with no `Asks`, so this shows
   only that blocks are independent).
3. **Scrambled numbers.** In test builds, each store starts its numbers
   at an offset drawn per run and steps by an odd number. A hash, a sort
   or a map walked in hash order that reads a number then gives another
   result.
4. **No global state in the rules.** The structure test
   (`luminus_cli/tests/structure.rs`) refuses `static`, `thread_local!`,
   atomics and locks in `luminus_checker` and the rules, but in files it
   lists, with what each stands on. Today one exists:
   `equality.rs`, `own_term`, a memo of a pure function under a lock.
5. **The protocols.** `threads/quiescence.py` and `threads/once.py` are
   the reference for the two protocols. The Rust is tested against them
   by running the engine's own atomic sections in every order on small
   programs, a scheduler that test builds put in place of the threads.

### 7. The proofs

Machine.v does not change, so `ends_alike` and Memory.v's `replays`
stand as they are. What is not proved, with the reason to believe each:

- **L1, `asks_simulates`**: a run of the engine with the primitive
  `Asks` is a run of Machine.v with the derived form, with the hole, the
  slot and the wrapper's steps left out. Reason: the derived form's extra
  steps read and tell only a hole made in the asker's frame, which no
  other program names. The corpus of the engine (`tests/corpus.rs`)
  compares the Rust with the model's endings, and the four programs
  above join it.
- **L2, `steps_linearize`**: on many threads, every run of the engine
  is a run of the machine in some order of its steps. Reason: a task's
  step reads and writes facts under their locks, its frames are its own,
  and a space step acts only where nothing else can move.
  `quiescence.py` covers the counts.
- **L3, `waits_end`**: no wait on a run lasts for ever, and a record taken
  after one is a record that holds. Reason: the argument and the search
  above, and `replays`.
- **L4, `leavers_unseen`**: what a task of a failed attempt does between
  the failure and its leaving is seen by no other run. Reason: C1 and
  the memory's rule for records.

Each is about the engine, not the semantics, and each has a search or a
test beside it. Writing them in the model would mean a machine with
threads and locks in Machine.v, which this round does not propose.

## Costs

**The cost of a question as a task**, *prototyped* (a throwaway example
on a scratch branch, test profile, this Mac):

| What | ns |
|---|---|
| A frame pushed and popped, as an ask does today | 3.2 to 4.2 |
| A question of `Asks` as a task: slot taken, deque push and pop, join count | 6.0 |
| The deque alone, owner side (with its fence) | 3.5 |
| 8 questions pushed, then popped, each | 2.1 |
| The owner while a thief steals hard, each (0.14% stolen) | 11.3 |
| A lock taken and let go, with no other thread | 3.8 |
| A join by compare-and-swap of a word | 1.6 |

So a question as a task costs about 2 to 7 ns more than a frame. An ask
costs the engine about 500 ns and its rule about 4,700 ns. The cost of
making asks tasks is under 1%.

**Locks a step would take**, *measured* on the net (section 5 has each
store): about 7.5 a task step, most of them interning (6.2), then
`Filled` (0.57), key interning (0.35), memory lookups (0.29), records
kept (0.10) and facts (0.016). At 4 ns each, with no other thread, that
is about 30 ns on a task step of 590 ns (one program) to 1.2 µs (the
net): 3 to 5%. A lock whose line another core wrote last costs a move
of that line between cores, several times a lock with none (*argued*,
not measured here), which is why interning must look up with no lock.
None of this is paid while a block's machine runs on one worker.

**Parallelism**, *measured* from a trace of one thread on a program and
the library it loads (`tests/tokens/meetings.lus`, 1,162 blocks; the
time of each step of each run, with the blocks each imports), the
spans computed from it:

| Where | Work | Span | Work/span |
|---|---|---|---|
| Blocks in parallel, each in turn inside | 1.15 s | 85 ms | 13.4 |
| … and the checks a rule makes (requirements) beside it | | the same | 13.4 |
| … and inside each block, the questions of one kind asked in a row in parallel, all assumed independent | | 30.9 ms | 37.1 |
| … the same, split wherever the probe below does not show the next question independent | | 31.2 ms | 36.7 |
| … and every question of a rule in parallel (a bound) | | 6.9 ms | 165 |

The trace's clocks add about a fifth to the work: 1.15 s against 0.93 s
unclocked. Two traces of the same program differ by up to 15% in the
spans (another gave 34.2, 34.6 and 8.1 ms), as other sessions load the
machine; the ratios between rows hold.

Inside blocks, with the split measured: 2.1 on this program (2.7 for the
31 blocks over 5 ms; 3.2 for its largest, of 66 ms), against a bound of
9.1. On the whole net: 1.56 inside blocks, against 1.69 assumed and a
bound of 4.1. Blocks over 5 ms (1,021, 57% of the work) gain 1.73;
blocks over 200 ms (10, 14% of the work) 1.40. The five largest (450 to
629 ms) gain nothing: each is one computation, which no ask splits.

**Whether questions asked in a row read each other's answers**,
*measured* by a probe. Where a rule received an answer and its next
verb asked a question of the same kind, the engine resumed a copy of the
rule's frame with another answer of that kind (one seen before) and
compared what it asked. On the program above, 126,148 runs of two or
more such asks, with 205,337 asks after the first:

| What the copy did | Asks | Share |
|---|---|---|
| asked the same question | 158,922 | 77.4% |
| asked another question of the kind | 32,557 | 15.9% |
| asked nothing, or a question of another kind | 6,747 | 3.3% |
| a verb came between the two asks | 4,408 | 2.1% |
| panicked on the other answer | 2,226 | 1.1% |
| no other answer was known | 477 | 0.2% |

Nearly all the dependent asks (32,485) are of `OfType`: the walk of a
property asks a batch of parts, reads every answer, and only then
computes the next batch (`features/properties/mod.rs`, `of_type`). Each
batch is independent inside; the next batch depends on the last. Of
the asks that asked nothing under another answer, most are `Infer` in a
rule that stops at a refusal, which `Asks` keeps by its order. The
checks (`Check`, 68,119 asks) are independent but for 72. No run read a
fact an earlier one in its row told. 10,877 runs (5.3%) took from the
memory a record that an earlier one in the row made: that is the
memory's matter below, not the answer's. The probe tries one other
answer: a question that changes only under some answers shows as
independent, so the share is an upper bound.

**A real run on threads**, *prototyped*: the 1,162 blocks of one run
checked again with the checker, on 1 to 10 threads (this Mac: 4 fast
cores and 6 slow ones, shared with other sessions). Each block's time,
against one thread, taking blocks in any order:

| Threads | 2 | 4 | 8 | 10 |
|---|---|---|---|---|
| The system allocator | 1.37 to 1.48 | 1.36 to 1.52 | 1.89 to 2.08 | |
| An allocator with a cache for each thread | 1.01 to 1.02 | 1.12 | 1.50 | 1.61 |

Two processes each on one thread run at full speed (0.93 to 0.94 s,
against 0.92 to 0.93 alone), so the loss is inside one process. A
profile (`xctrace`, Time Profiler) of one thread against two shows the
checker's time per round grow from 945 to 1,267 ms. The allocator's
small path (`_xzm_xzone_malloc_tiny`) goes from 39 to 114 ms and its
free from 43 to 85 ms: 118 ms of the 322. The rest is spread over the
checker's own code, as where memory written by one thread sits beside
memory written by the other; the allocator is the one thing the two
threads share that would place it so. What inside the allocator does
this is not looked at: replacing the allocator removes all of it. No
lock is waited on (0.8 ms a round in `__ulock`), no stack is handed to
another thread, and the reference counts of blocks are touched under
0.3 ms a round (`World::source`). With a cache for each thread (a
prototype of about 70 lines over the system allocator), two threads run
as fast as one, and two processes of 4 threads run each block 1.49 to
1.65 times slower, as one process of 8 does (1.50): what is left is the
slow cores and the other sessions. The same allocator makes one thread
11% faster (0.83 against 0.93 s), and today's `luminus check` of this
program 15% faster in its wall time (0.90 against 1.06 s), as the
kernel's threads contend the same way.

Taken in order, each block once those it imports are done, the longest
chain first (`luminus_cli`, `in_order`), under the load of other
sessions:

| Threads | 2 | 4 | 8 | 10 |
|---|---|---|---|---|
| Speedup, the system allocator | 1.58 | 2.44 | 3.54 | 3.85 to 4.11 |
| Speedup, a cache for each thread | 1.86 | 3.25 | 4.58 | 4.76 to 4.94 |

## What to expect on many cores

*Simulated* on the program above, on P equal workers, work first, with
child stealing, the ready block of the longest chain taken when no deque
has work, and an ask with no record run again where its record's run is
still going:

| Workers | 4 | 8 | 16 | 64 |
|---|---|---|---|---|
| Blocks alone | 4.00 | 8.00 | 13.4 | 13.4 |
| With `Asks` where the probe shows independence | 3.97 | 7.89 | 15.7 | 31.7 |
| Asks that find no record, of 162,467 | 1.4% | 2.4% | 3.2% | 6.7% |
| Work done twice: runs already stepping | 0.05% | 0.14% | 0.24% | |

- **Up to 8 cores, blocks alone use every core**, once each worker
  allocates from its own cache. Nothing inside a block is needed.
- **At 16 cores, the chain of blocks limits blocks alone** (85 ms of
  1.15 s, a work/span of 13.4). `Asks` inside blocks lifts it to 15.7, a
  gain of 17%.
- **Beyond that, the span inside blocks limits it** (31 ms), and in the
  net the largest blocks are single computations of 450 to 629 ms: a
  program that holds one is bounded by it, threads or not.
- **On this Mac**, measured with the allocator fixed: 3.25 times on 4
  threads and 4.8 to 4.9 on 10. The gap to the simulation is the 6 slow
  cores, each about 2.7 times slower on this work (from each block's
  1.61 at 10 threads), and the other sessions.
- **One large block on its own** (re-checked after an edit, say) is what
  `Asks` speeds up most: 3.2 times for the program's largest (66 ms),
  3 to 4 for the net's blocks of 287 to 448 ms, nothing for its five
  largest.

So parallelism inside blocks does not pay on this workload for 8 cores
or fewer. It pays 17% on 16, and pays the latency of one large block
re-checked alone. Its cost is section 5: stores shared by workers,
interned 6.2 times a task step.

## Risks

- **A rule writes `Asks` where the questions are not independent.** The
  block is then checked against a type that may not stand, with work
  thrown away, or a budget spent on a term that cannot type. The verdict
  does not change (the first refusal in the list wins), but the cost
  does. Each use of `Asks` is a claim of the language's rules. The
  probe above finds 16% of asks in a row dependent, nearly all at the
  batches of a property's walk: a rule's author must split there.
- **Interning shared by the workers of one block.** 6.2 interns a task
  step. A table whose lookups take a lock, or move a cache line between
  cores, costs more than the parallelism inside a block gains. It is
  paid only by step 7.
- **The allocator's cache for each thread.** Memory freed on another
  thread than the one that took it goes to the freeing thread's lists. A
  block frozen on one worker and dropped on another moves memory from
  one cache to another; a real allocator must give back or bound what a
  thread holds.
- **The primitive and the derived form drift.** L1 is not proved. The
  corpus compares them on the search's programs.
- **The protocols' searches are small.** Two threads and one settler,
  two spaces, two facts, programs of two steps. A fault that needs three
  threads, or a deeper nesting, is not excluded.

## What stays open

- Whether a large block's tasks should share workers with other blocks
  or keep one worker until they steal (locality against balance).
- How the elaborator, which makes blocks one after another in a file,
  feeds blocks to the pool as they are made.
- Whether rounds, which are spaces, should settle under a lock of their
  own rather than the machine's. The measure says one lock is free 96% of
  the time in the largest blocks.
- Whether the allocator is a module of our own or an outside library.
- What the slow cores of a machine like this one change in the order of
  the blocks: the simulation's cores are equal.

## Order of the work

Each step lands passing and needs no later one to be correct.

1. **The measure.** Add to the line `LUMINUS_MEASURE` writes: asks run,
   asks taken, rounds, stops, steps taken again, and each block's time.
   Today's numbers above are its baseline.
2. **An allocator with a cache for each thread,** as the global
   allocator of the binaries. Today's check of files on threads gains
   from it (15% on one program), and every later step on threads needs
   it. Measured by the re-check above: each block as fast on 2 threads
   as on one.
3. **Blocks on a pool,** each block's machine on one worker at a time,
   its stores as they are. Test 2 on blocks. This is all a run on up to
   8 cores needs, and it needs none of the steps after it.
4. **The computation that waits in place,** on one thread: the stop and
   the driver, the resume points that exist today, then more until the
   steps taken again measure zero, then the token for holes. As the
   earlier proposal ordered it. The combinator that gathers several
   questions at a stop is not part of it.
5. **`Asks`** in `luminus_rules` and the engine, its questions as tasks
   of the one queue there is, newest first. The four programs of the
   search join the engine's corpus. Rules start using it where they ask
   independent questions (members, arguments, branches, elements; a
   property's parts batch by batch). Drawn orders now differ for real:
   add them to the nets (test 1).
6. **The checks against order:** scrambled numbers and the structure
   test against global state (tests 3 and 4).
7. **A machine on several workers,** only when runs on more than about
   12 cores, or one large block re-checked alone, are what is wanted:
   the stores made shareable (section 5) with interning that looks up
   with no lock, each tested alone under threads; then deques, frames by
   copy, facts under locks, counts as atomic words, the settle lock,
   conflicts that cancel. The Rust protocols tested against the two
   searches (test 5), and test 2 on everything. The wait for a stepping
   run (rule 3 of "One question asked by many") last, if a measure
   shows it saving more than its fraction of a percent.

## How it was measured

- Asks and spans of the earlier part of this round: counters in
  `luminus_machine` (`enter_rule`, `back_to`, `take`) and in
  `luminus_checker::admit_stating`, with a clock at each frame pushed and
  popped. The net: `cargo test -p luminus_cli --test programs --
  net=programs`. One program: `luminus check --root std=library` on
  `tests/traits/errors.lus`, `tests/levels/stated_reads.lus`,
  `tests/termination/structural.lus` and `tests/tokens/meetings.lus`.
- The cost of a question as a task: an example in `luminus_machine` that
  timed each operation 20 million times.
- The re-check on threads: an example of `luminus_cli` checked the
  library and one program with a `Base`, then checked every block it
  admitted again with the checker, in any order or with `in_order`, on 1
  to 10 threads, with the system allocator or with a global allocator of
  the example's own. The profile: `xctrace record --template 'Time
  Profiler'` of 8 rounds on 2 threads against 6 on 1, the samples under
  `admit_stating` summed by function.
- The trace: the machine numbered each run (a frame pushed, a round, a
  requirement), and gave each a list in order of its own time between
  steps, the runs it asked, the records it took (with the run that made
  each), the checks it spawned and the facts it read (with the run that
  last told each). The probe resumed a copy of the frame (`Rules::copy`)
  with another answer seen of the same question type, under
  `catch_unwind`, and its time was left out of the work. Spans were
  computed from the lists, at the end of each block; the simulation
  replayed them in Python. The net ran with the probe for the spans,
  and without it for the counts of stores and stops.
- The stops: `settled` noted each step that stopped, with every
  question it wanted, and the questions the last step read.
- The scratch branch, its examples and its scripts are deleted. The
  searches stay in this round's directory: `threads/quiescence.py`
  (about two minutes) and `threads/once.py` (about ten seconds), each
  with the variants that show it can fail.

## Sources

Read this round (by a research agent, from the primary sources):
- Frigo, Leiserson and Randall, "The implementation of the Cilk-5
  multithreaded language", PLDI 1998. Taken: the work-first principle;
  T_P ≤ T_1/P + c∞·T∞; O(P·T∞) steal attempts; a spawn costs 2 to 6
  times a call (c1 = 3.63 for `fib`).
- Chase and Lev, "Dynamic circular work-stealing deque", SPAA 2005.
  Taken: the owner pops with no compare-and-swap but on the last element.
  The fence the owner's pop needs is recalled (Lê, Pop, Cohen and Zappa
  Nardelli, PPoPP 2013), not read; the prototype puts one there.
- Rayon, `rayon-core/src/join/mod.rs` and `registry.rs`. Taken: `join`
  steals children, and a waiting owner runs any job it finds on its own
  stack (`wait_until`).
- rustc, `compiler/rustc_query_impl/src/execution.rs` and `job.rs`,
  `rustc_middle/src/query/job.rs`, `rustc_thread_pool`. Taken: a thread
  that asks a running query blocks on a latch; cycles across threads are
  found by a handler once no thread is active, and which cycle is broken
  does not follow a fixed order (compiler-team issue 1005).
- Salsa, `src/function/sync.rs`, `src/runtime.rs`,
  `src/runtime/dependency_graph.rs`, `src/cycle.rs`. Taken: a second
  asker blocks; a cycle is found before blocking by following the one
  edge each blocked thread has; cycles iterate to a fixed point.
- Bazel, the `StateMachine` guide and `AbstractParallelEvaluator.java`,
  `AbstractQueueVisitor.java`. Taken: a function with a missing value is
  run again from its start once its values are in; `StateMachine` keeps a
  continuation instead; quiescence is one atomic count of tasks.
- Lean 4, `Init/Core.lean`, `Lean/Elab/Term/TermElabM.lean`,
  `Lean/CoreM.lean`. Taken: `Task.get` grows the pool by one while it
  waits; an asynchronous elaboration runs on a copy of the metavariable
  context, and its result comes back through the environment.
- LVish, `SchedIdempotent.hs`. Taken: a pool counts its outstanding
  tasks, counting before a fork; a waiter enrols before it reads the
  count; the fork is work first.
- Ellen, Lev, Luchangco and Moir, "SNZI: scalable nonzero indicators",
  PODC 2007. Taken: a tree of counters scales a "nonzero" query under
  contention, and costs more than one counter without it. One counter for
  each space is the choice here, as LVish and Bazel make.

From the earlier round, read then: the Skyframe `StateMachine` guide,
`snowleopard/build` (restarting against suspending schedulers), Lean's
`SyntheticMVars.lean` and `Meta/Basic.lean`.

Recalled only: Pettyjohn et al., "Continuations from generalized stack
inspection", ICFP 2005; Mokhov, Mitchell and Peyton Jones, "Build
systems à la carte", JFP 2020; Dijkstra and Scholten's termination
detection; Brent's bound.
