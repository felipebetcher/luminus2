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

Computations, on the programs net (420 programs, 29,011 blocks),
measured:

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

Asks, on the net (29,012 blocks), measured with counters on a scratch
branch:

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

The intuition that they are one was tested link by link. It holds in part.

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
- `Asks [q1, …, qn]` is new in `luminus_rules`. Its meaning is a program
  of Machine.v, its derived form: for each question in turn, a hole is
  made and put in a new slot of the scope, and a wrapper question is
  checked on that slot and the question's view; the wrapper's rule asks
  the question and tells the hole a code of the answer. Then the asker
  reads each hole final, in order, and goes on outside the slots. It is
  a program, so `ends_alike` covers it with no new proof.
- The engine runs `Asks` as a primitive. Question i is a task beside the
  asker, in its group, at the place the i-th of n asks in turn would be
  asked at. The asker is parked at the place after the n-th, and the task
  that fills the last slot puts it back. A place is advanced past an ask
  whatever the ask did (Machine.v, `back_to`), so every place is fixed
  before anything runs. L1 (section 7) is that the primitive ends as the
  derived form does. *Searched*: `../proof/search/asks.ml` runs both in
  every order over the extracted Machine.v, on the sweeps and programs
  given in section 7.
- The derived form checks every question, the first too, in the order
  of the list. A form that asks the first question itself after checking
  the others runs it at a place after theirs, while the primitive runs it
  first, and Machine.v chooses items and refuses stuck groups by place.
  *Searched* (`VARIANT=first_asked`): see section 7.
- The answers come back **in the order of the questions**, whatever order
  they were found in. A rule that stops at the first refusal stops at the
  first in its list. So the fault a block reports does not follow the
  schedule. *Argued* by construction; the search above compares the
  derived form, whose reads are in order.
- The names a question of `Asks` makes are the same in every schedule:
  *searched* above (the primitive ends alike in every order). Two runs
  of one question at once never make one hole, and none makes a hole
  made already: *proved*, `holes_made_once`
  (`../proof/rules/HolesMadeOnce.v`), from the place discipline of every
  reached machine (`places_fresh`, `reached_full` in
  `../proof/rules/Preserved.v`, which rests on seven step lemmas
  admitted there; `ends_alike` rests on the invariants of a reached
  machine, which `../proof/rules/Invariants.v` states and admits). Both
  are checked by the searches on every state they reach.
- `Asks` means "asked whatever the others answer". It may answer a
  program that asking in turn leaves stuck: one question reads a fact the
  other tells. *Searched*: "Asks: two questions in flight, the first
  reads what the second tells" answers in every order, in `asks.ml` and
  in `wide.ml`; "the same two asked in turn" is refused as stuck
  (`wide.ml`).
- A rule may use `Asks` only where it would ask every question whatever
  the others answer. Asking the argument of a call before the function
  is known to have that type is not that: it checks a term against a
  type that may not stand. Where `Asks` fits is the rule's author's
  claim; `language/` decides it.

What the Rust primitive must keep of the derived form, and what would
prove it, is under "The proofs".

### 2. The computation that waits in place

This is candidate B of the proposal this document replaces. The
measurements above argue for it. The two others: each level a coroutine
(A) puts a cost on 22 million computations that never stop, and
computations as questions (C) costs more in asks than it saves.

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
  worker that fills the last slot pushes the asker on its own deque,
  counting the asker before it uncounts the task it ran (as a tell
  counts what it wakes, below).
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
3. else, where another task runs the question and **can step now** (it
   is ready or running: not blocked on a fact or waiting on a run, nor
   waiting for its attempt, to open a trial, on its `Asks` or to answer
   its group, nor in a failed attempt), the asker waits for that run;
4. else the asker runs the question itself, beside any other run of it.

A task lets the tasks waiting on its runs go whenever it can no longer
step, for whatever reason, when it leaves a failed attempt, and when the
run ends; each asks again. A task waiting on a run is counted as a task
that can step, in every space around it. So a wait always points at a
task that can step, and such a task ends its run, stops being able to
step or leaves in finitely many steps (each run ends: the budget refuses
where one would not). So no wait lasts for ever: L3, section 7,
*searched*, not proved. When a run ends, its
waiters take its record only where it holds for them: each fact it read,
each question it asked (and what the questions open said of it) and each
tell it made, checked where the waiter asks. Otherwise the waiter runs
the question itself. This is the memory's rule today, and Memory.v's
`replays` proves a record taken where it holds gives the run's answer.

Two runs of one question at once are two runs of Machine.v, where every
ask runs its rule: each makes its own holes, named by its place, and
fills only them (`holes_made_once`, section 1). A run that made a hole
leaves no record, so no waiter takes another run's holes.

This is the rustc and Salsa question with one difference: their
fall-back on a cycle is an error, ours is "run it yourself", which is
always correct. So we need neither rustc's deadlock handler nor Salsa's
graph of who waits on whom: a waiter is let go as soon as the task it
waits on cannot step.

Why "can step now", and not "not waiting on a fact or on a run": under
the second, an asker may wait on a run whose task waits to open a trial,
while the asker is counted in the space that must settle for the trial
to open. Neither ever moves (`VARIANT=text_stepping` below deadlocks).
*Searched* with the rest of the scheduler, below.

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
for each space, the tasks active in it (`choosing.rs`, `active_in`):
- a task that can step, or that waits on a run, in every space around
  it;
- a task blocked on a fact, in the spaces from its own out to the first
  whose frame made the fact (a trial and a round are seen through, so a
  task inside a trial waiting on a fact of the trial's frame counts in
  no space);
- a task waiting for its attempt, to open a trial, on its `Asks` or to
  answer its group, in none.

A space with a count of 0 is stable. On many threads:
- a tell takes the fact's lock, joins, and wakes under it each task
  whose threshold now holds, counting the woken task before it lets go;
- a read takes no lock where the value already meets its threshold;
  otherwise it takes the lock, reads again, and registers as a waiter;
- every other write takes the lock of each fact it writes and wakes as a
  tell does: a record told again where it is taken, and the join of a
  kept space's layer into the space around. A round kept as its rule
  answers is a step of its rule's task, taken while its frame runs on
  other workers, and its join wakes tasks of the frame that wait on what
  the round told;
- a task that opens an attempt or a round counts the body in the new
  space before any other thread can see the space;
- a task that puts another back (a woken reader, the asker of `Asks`, a
  waiter) counts it before it uncounts itself;
- a count is an atomic word, changed in place;
- a step of a space takes the machine's settle lock: one at a time, the
  innermost first, as today, and only of a space whose count is 0.

Nothing inside a space whose count is 0 can step, and no task outside it
can tell a fact its tasks wait on, since a tell stands on a fact made in
its frame (Machine.v, C1). So its inside moves only by the settler. What
a step of it writes outside it, the layer joined into the space around
and the waiter put back, it writes as a task step does: under the facts'
locks, counting each task it puts back before it lets go. A teller
stands inside the space that made the fact it tells, so it is counted
wherever the task it wakes is to be counted, until its step ends: no
count reaches 0 while a woken task is on its way to a deque.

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

*Searched*: `threads/protocol.ml` runs a small Machine.v (a block's frame,
attempts, trials, rounds, checks, `Asks`, facts read whole, conflicts,
stuck spaces refused, and the memory) under two schedulers: every order
of atomic steps with every ask running its rule (the reference), and
three worker threads with a settler, each count change, push and unlock
a step of its own. It checks that every space the settler steps is
settled by a scan; that no ending leaves a task that can step, waits on
a run or has lost a wake; that every count is what a scan finds; that no
cycle of steps exists; and that every ending of the threads is an ending
of the reference. Nothing failed. Every interleaving of each system was
explored, but for the 23 cut at 2 million states (`threads/run.sh`):

| Systems drawn | Workers | Systems | States | Cut at 2M states |
|---|---|---|---|---|
| seed 3 | 3 | 2,990 | 17.5M | 7 |
| seed 13, each with an attempt inside a trial inside the block | 3 | 4,986 | 42.1M | 13 |
| seed 7 | 4 | 597 | 8.3M | 3 |

Of the 7,976 systems on three workers, each kind of step was met in this
many: a trial opened 4,819, kept 1,444; an attempt opened
inside a trial 3,215; an attempt kept 771; a round kept as its rule
answers 1,136, run again 1,136; a fact read whole frozen 1,812; a
conflict failing an attempt 453, a trial 339; a stuck attempt or block
refused 3,717, a stuck trial 3,220; a record taken 1,109; a task
waiting on another's run 974; a fault 175; three threads busy at once
4,906. Nine variants of the protocol fail, so the search can see a fault:
a reader that registers without the lock, a teller that uncounts itself
before it counts the task it woke, waiting on a run whose task cannot
step, taking a record without checking what it read, "stepping" as not
waiting on a fact or a run, a task waiting on a run counted nowhere, a
failed attempt's waiting tasks left counted, a join of a kept space that
wakes nothing, and a new space's count set after it can be seen. Eight
fail on the systems written by hand. Seven fail on the first 500 systems
drawn from seed 3: all but `leave_blocked` and `keep_no_wake`, which
fail only on the systems by hand; `runwait_uncounted` fails only on a
drawn system.

**Conflicts, refusals and faults.**
- A conflict fails its attempt at once: an atomic mark on the attempt,
  the first one wins. The thread that wins counts the attempt's waiter,
  pushes it with the fixed refusal, and then drops every task of the
  attempt that cannot step (blocked, waiting for its attempt, to open a
  trial, on its `Asks` or to answer), each under its fact's lock,
  uncounting it. A trial given back gives its frame fresh copies of what
  it took, counted before anything else sees them. Tasks of the attempt
  running on other workers see the mark at their next step and leave,
  uncounting themselves. Until then they can write only inside the
  attempt (C1) and into the memory, whose records are checked where they
  are taken. *Searched* by `protocol.ml`, above.
- Why the failing thread drops what cannot step: a blocked task is
  counted in the spaces between it and the frame that made its fact,
  which may include the space around the failed attempt. Left there
  until it steps, which it never does, it keeps that space from
  settling, and the settler steps the space around that one first, out
  of order (`VARIANT=leave_blocked` fails).
- The log (`said`) is written in whatever order things were met.
  Machine.v already says which conflict comes first follows the order.
  On many threads it differs from run to run, so it is read sorted by
  place. The verdict and its data do not depend on it.
- A fault (a fact read whole moved after its freeze) ends the run. It is
  a defect of the rules, not of the program, and whether it happens may
  follow the order (rules/Closing.v says so): a conflict that drops the
  writer first hides it. On many threads it may appear in one run and
  not the next. Test 6 below finds it in every run.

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

Until a block's machine runs on several workers (step 7), it runs on one
at a time and its world is that worker's alone: the stores below stay as
they are today, and only the frozen blocks cross, as they do now.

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
   prototype below already compared the verdicts of 1,162 blocks on 1 to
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
5. **The protocols.** `threads/protocol.ml` is the reference for the
   protocols of section 3. The Rust is tested against it by running the
   engine's own atomic sections in every order on small programs, a
   scheduler that test builds put in place of the threads.
6. **Faults, by conflicts last.** Tests 1 and 2 sample orders, so a
   fault that only some orders reach is found by chance. A fault follows
   the order only where a conflict may drop the writer first (Machine.v);
   so test builds run each block once more with a schedule that takes a
   step that fails an attempt only where nothing else can step. *Searched*
   (`threads/protocol.ml`, `faults`, seed 1): of 20,000 systems aimed at
   the race (tasks of an attempt that read a fact whole, write it and
   fail, beside each other, alone, nested or in a trial), 896 fault in
   some order and 68 of those only in some orders; every order that takes
   conflicts last faults in all 896, and taking conflicts first misses
   61. Every thread schedule is a Machine.v order (L2), so, as far as
   the search reaches, this one schedule finds every fault threads can
   reach. A conflict met by a join that refuses is left out of the
   search (its model has none): for it, this is *argued*.

### 7. The proofs

Machine.v does not change, so `ends_alike` and Memory.v's `replays`
stand as they are. Of the four lemmas the design adds:

- **L1, `asks_simulates`**: the engine's primitive `Asks` ends as its
  derived form does. *Searched*, not proved: `../proof/search/asks.ml`
  writes the primitive as one more step over the extracted Machine.v and
  runs it and the derived form in every order. On 36,928 systems (every
  block of up to three nodes asking at once, with two questions of up to
  two; two questions asked at once, the first every rule of up to three
  nodes over asks, holes, attempts, later stages and rounds; one question
  asked twice, a round beside a question, and asks inside an attempt)
  and seven programs by hand,
  the primitive ends alike in every order, its endings are the derived
  form's (verdicts, facts, what a stuck block waited on, what a refused
  one met, cells compared as cells), and no hole is made twice.
  The derived form that asks the first question itself after checking
  the others (`VARIANT=first_asked`) fails: in 5,312 systems its
  endings differ from the primitive's, in 20 of them in a verdict or the
  facts, the rest only in the log.
  To prove it, Machine.v would need the primitive: a verb and a frame
  for the slots, and a simulation over every step, its diamonds again.
  The corpus of the engine (`tests/corpus.rs`) compares the Rust with
  the model's endings, and the programs of `asks.ml` join it.
- **L2, `steps_linearize`**: on many threads, every run of the engine
  ends as a run of the machine in some order of its steps. *Searched*:
  `threads/protocol.ml` (section 3) compares every interleaving of three
  workers and a settler with every order of the reference, and checks
  that each space step is taken where Machine.v's `settled` holds.
  Not proved: the model of threads is in OCaml. Its steps under a lock
  are atomic, as the Rust's critical sections are; a lock-free read of
  several layers is one step in it, which a Rust reader of a value that
  only grows may split.
- **L3, `waits_end`**: no wait on a run lasts for ever, and a record
  taken after one is a record that holds. *Searched*: no ending of
  `protocol.ml` leaves a task waiting on a run, and no cycle of steps
  exists; a record is taken only where each read, question and tell it
  holds is checked, and `replays` gives its answer.
- **L4, `leavers_unseen`**: what a task of a failed attempt does between
  the failure and its leaving is seen by no other run. *Searched* by the
  same comparison of endings: the tasks of a failed attempt or trial go
  on to their next step, and records they leave are taken elsewhere only
  where they hold.
- **Holes run twice**: two runs of one question at once make holes
  apart, and neither makes a hole made already. *Proved*:
  `holes_made_once` (`../proof/rules/HolesMadeOnce.v`), over every
  reached machine, from `places_fresh`. The proof rests on seven step
  lemmas admitted in `Preserved.v` (a conflict, a round kept, a block
  leaving, and a settled group's trial opened, ended, kept or refused).
  `ends_alike` rests on the invariants of a reached machine, admitted in
  `Invariants.v`. The searches check both on every state.


What remains argued: that the Rust's atomic sections are those of
`protocol.ml` (test 5 checks it), the parts `protocol.ml` leaves out
(items chosen by place, other blocks, a join that refuses, names of
holes), and L1 for rules that join two codes by their order, which the
search leaves out.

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
store): about 7.5 a task step, 6.2 of them interning. At 4 ns each, with no
other thread, that is about 30 ns on a task step of 590 ns (one program)
to 1.2 µs (the net): 2.5 to 5%. A lock whose line another core wrote last
costs a move of that line between cores, several times a lock with none (*argued*,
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
- **The protocols' searches are small.** Three workers (four in one
  sweep) and one settler, a block of 2 to 4 steps, five spaces at most,
  four facts, three questions, and the 23 systems cut at 2 million
  states. A fault that needs more workers, a deeper nesting or a larger
  program is not excluded.

## What stays open

- Whether a large block's tasks should share workers with other blocks
  or keep one worker until they steal (locality against balance).
- How the elaborator, which makes blocks one after another in a file,
  feeds blocks to the pool as they are made.
- Whether rounds, which are spaces, should settle under a lock of their
  own rather than the machine's. The measure says one lock is free 96% of
  the time in every block over 50 ms.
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
   proposal this document replaces ordered it. The combinator that
   gathers several questions at a stop is not part of it.
5. **`Asks`** in `luminus_rules` and the engine, its questions as tasks
   of the one queue there is, newest first. The programs of `asks.ml`
   join the engine's corpus (L1). Rules start using it where they ask
   independent questions (members, arguments, branches, elements; a
   property's parts batch by batch). Drawn orders now differ for real: add them to the
   nets, with the schedule that takes conflicts last (tests 1 and 6).
6. **The checks against order:** scrambled numbers and the structure
   test against global state (tests 3 and 4).
7. **A machine on several workers,** only when runs on more than about
   12 cores, or one large block re-checked alone, are what is wanted:
   the stores made shareable (section 5) with interning that looks up
   with no lock, each tested alone under threads; then deques, frames by
   copy, facts under locks, counts as atomic words, the settle lock,
   conflicts that cancel. The Rust protocols tested against
   `protocol.ml` (test 5), and test 2 on everything. The wait for a
   stepping run (rule 3 of "One question asked by many") last, if a
   measure shows it saving more than its fraction of a percent.

## How it was measured

- Asks and spans: counters in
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
  search of the protocols is `threads/protocol.ml` (`threads/run.sh`),
  with the variants that show it can fail.

## Sources

Read for this design (by a research agent, from the primary sources):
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

Read for the proposal this document replaces: the Skyframe
`StateMachine` guide,
`snowleopard/build` (restarting against suspending schedulers), Lean's
`SyntheticMVars.lean` and `Meta/Basic.lean`.

Recalled only: Pettyjohn et al., "Continuations from generalized stack
inspection", ICFP 2005; Mokhov, Mitchell and Peyton Jones, "Build
systems à la carte", JFP 2020; Dijkstra and Scholten's termination
detection; Brent's bound.
