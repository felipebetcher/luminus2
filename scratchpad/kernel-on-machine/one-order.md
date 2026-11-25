# The engine in one order

This is the design of the rule engine without the promise that every
order of a block's rules gives the same verdict and the same frozen
terms. A block's rules run in one order on one thread. Blocks run in
parallel with each other, each over the frozen blocks it imports. It replaces the opening
promise of `engine.md` and the parts of it that served only that
promise; the rest of `engine.md` stands.

Nothing here is built on `explore/engine-rust`. The prototype that
measured it is on the branch `design/engine-one-order`, behind switches
read from the environment (section 11), and is not to land.

## Why the promise goes

The promise was kept so that a block's rules could run on several
threads. `waiting-and-threads.md` measured what that would give: nothing
up to 8 cores, 17% at 16, about 3 times for one large block re-checked
alone. Blocks re-checked in parallel used every core up to 8 there; the
CLI today runs files in parallel and a file's blocks in turn, which
section 5 measures.

What it costs, and what goes with it:
- **Two heads are refused at the tell.** The engine refuses two values
  of two heads before the language sees them, so equal values of two
  heads (`3` and `Successor(2)`, two proofs of one proposition) fail;
  in one order they go to the language's equation (section 3).
- **A barrier answers a read by head**: it freezes a hole whose class
  has a value with no head while a rule could still give it one. That freeze is `FedBack(Hole)`, the largest row of
  the base (section 11): in a sample, nearly all are holes that stand
  for a node of the source, which their own form's rule had not told
  yet when the barrier read them. A barrier waits for the equations'
  runs (`settling`), not for the rules still waiting that would tell the
  hole.
- **The proof grows with each mechanism**: about 19,000 lines prove that
  two orders meet again.

What stays is the reading by head: measured, a read of what a hole
holds, written at its teller's scope, made a definition in eight that
stands today fall (section 2).

Every system read for this design (section 13) runs one fixed order
inside its unit of work and takes its decisions only once that order
stalls. None of them promises that two orders agree.

## 1. The order

**One queue per block.** A block's machine holds the tasks that can step
in one list. It takes the task made ready last (a stack: the run that
just stepped goes on, depth first), steps it, and puts back at the top
whatever the step made ready: the task itself where it can go on, then
the tasks the step woke, in the order they started waiting. Where no task
of the block can step, the queue is empty, and the block takes one
decision (section 4). This is the engine's order today
(`engine.rs`, `engine_move`); what goes is every other order.

**Why it is the same on every run and every machine.** A step is a
function of the state; the state is a function of the program, the rules
and the frozen blocks the block imports. Nothing a step reads can differ
between runs:
- a datum's word has equality and no order (`luminus_rules`, `ValueId`),
  so no step can sort or branch by a number of creation;
- every map of the engine and of the rules is `luminus_structures::Map`,
  which iterates in the order of insertion, never of a hash;
- the index of readers wakes the tasks waiting on a target in the order
  they began to wait;
- a block runs on one thread and reads only frozen blocks, which no
  thread changes.

What the types do not rule out is a read of a word's number through a
side door (a cast, a `Hash` read into a decision). A net checks that
instead of drawn orders: **each block is checked twice, the second time
in a world whose interned words are moved** (a few hundred values
interned before the block starts), and the verdict and the frozen terms
must be the same. It catches exactly the defect that would make the
order differ between machines, at the cost of one run more of each
block in the measure, and replaces `draw_order`.

## 2. Reading, waiting and waking

**A rule reads a hole by its head, as today.** `head(hole)` waits until
the hole's class holds a value with a head, and gives the imitation: the
head over a hole for each part, at the class's scope. A rule of typing
writes nothing of it; the checker's reader reads a hole through it where
evaluation meets one (`waiting.rs`, `answer_of`), so a rule has one text
in the kernel and in the elaborator.

**A read by head is never answered at a barrier.** It waits until a head
comes, from a tell or from a decision. Where none comes, its group is
stuck, and refused at the end with the hole (LUS2002). There is no
`settling` and no freeze of a hole read by head: the freeze is what
`FedBack(Hole)` is, a barrier answering a read before the rule that
would tell the hole (most often the hole's own node's form) had run.

**Why the read is not "the value the hole holds".** The values of one
class are written at the scopes of the holes they were told: scopes of
one depth that differ in their refinements and the definitions beside
their variables (every pair met by the equation in a sample, 24 of 24).
A value read as written carries its teller's scope; read at another
hole of the class it means something else. The prototype measured
this: given the value, 18 of 138 standing definitions fell; given the
imitation, which names no scope, none. A head is what a value is
whatever the scope, and its parts are holes read each at its own scope.

**The unifier reads through told holes before it solves.** Before it
tells `?a`, it reads the pair through every hole of it that holds a
value (`?a` and the holes of the solution), so its occurs check meets
what those holes were told. One thread tells at a time, so two holes
that name each other cannot both pass: the second solution reads the
first and meets its own hole. Without it, the prototype wrote holes told
mentions of each other (`?2 := ?4[x]`, `?4 := ?2[x]`), whose frozen terms
never end. The engine keeps its net, the depth of a value told
(`Unmeasured`).

**It waits on the first hole its reading lacks, as today.** Waiting on
either of two holes and reading through whichever is told first was
measured: it took 2 to 8 times the steps on definitions with cycles of
calls and casts, and refused one (`equality/casts_decided.lus`,
`through_a_call`), since reading a told hole first commits the pair
before the hole its comparison turns on is told. So a pair that only a
wait on either hole would move, `?f(?g[x]) = x`, stays stuck and is
refused at the end (LUS2002), as at the base: the two unit tests
`what_is_no_pattern_…` keep failing, a rule of the unifier and no part
of the engine.

**Waking** is as today: a read by head waits on the class of its hole,
and a tell that gives it a head wakes it. Facts are read by threshold.

## 3. Two values at one hole

**Two values of one head are taken apart, as today**: their parts are
equated in the same tell. The imitation needs it: a read's parts are
holes, and only the take-apart tells them what the class's values hold
there (an imitation met by the language's equation alone was refused
there as `Malformed`, 37 of 40 in a sample).

**Two heads that differ go to the language's equation**, in place of
the refusal at the tell (`unmatched`, `TwoHeads`, `Unequal`). The
equation converts: `3` and `Successor(2)` meet, two proofs of one
proposition meet, and two heads conversion cannot make one are refused
by the language with its error. Two definitions of the standing sample
fell while the tell still refused them (`arithmetic/views.lus` `signed`,
`elaboration/leaving_a_scope.lus` `nested`); with the equation they
stand.

**The equation meets two values at scopes of one depth** at one of them.
Today it refuses two values written at two scopes (`same_solutions`,
`scope != other`), which the take-apart hid while values of one head
never reached it; scopes of one depth hold the same variables, and the
equation compares them there.

**What a class keeps first.** A freeze at a barrier (a hole read by
`SettledValue`, a fact read whole) keeps the class's first value told,
which a second value never changes: the second meets it. So a decision
that read a value is wrong only where the first value changes, which it
cannot; `ReadThenMoved` (section 4) is left with a hole read open by a
decision and a fact read whole that grew.

What leaves of the engine's equality: the refusal of two heads at the
tell and `settling`. What stays: `shape`, the head of a value, the
imitation and its part holes, the take-apart, the union-find.

## 4. Decisions

**When.** A decision is taken where the block's queue is empty. Where a
trial, a try, a frame or a round holds tasks of its own, its decision is
taken where none of its tasks can step, as today; one queue serves them
all, so "none can step" is a walk of the groups that hold the tasks
waiting, not a census of what could still wake from outside the block.

**Which first.** One at a time, the next only once the queue is empty
again:
1. a group's own step (a body that answered, a round to run again);
2. the least choice: the lowest stage, then the earliest place, then
   the choice posted first. The order by structure that broke ties
   (`ContentOrder` on a choice, `Fault::Alike`) goes: posting order is
   a function of the program in one order;
3. the reads at a barrier: a fact read whole is given its value; a hole
   read by `SettledValue` is given its class's first value, or none. A
   read by head is no read at a barrier (section 2);
4. the stuck groups at the least place are refused: a group whose read
   by head no decision left can answer.

**A decision that read too early.** A read at a barrier (a fact read
whole, a hole read open by `SettledValue`) that a later step changes is
a fault of the rules, as `FedBack` is today, renamed `ReadThenMoved`:
its hole or fact, and the decision that read it. A hole read by head
is never frozen, and a frozen hole keeps its first value, which never
moves, so `ReadThenMoved` has only a hole read open and a fact read
whole that grew left.

## 5. Parallelism

**Not this design's gain.** Blocks as the unit of the pool can be taken
by any engine whose blocks read only frozen blocks, the base's included;
it is measured here because the round asked how to have parallelism, not
as a reason to drop the promise.

**Blocks are the unit.** A block is a task of one pool, ready once every
block it imports is frozen; the ready blocks wait in one queue, the
longest chain behind each first (`waiting-and-threads.md`, section 4). A
block's machine runs on one thread and reads only frozen blocks, so its
answer is the same whatever the schedule. Today the CLI runs files in
parallel and a file's blocks in turn (`luminus_cli`, `in_order`); the
pool takes blocks across files.

**Finer cuts, where nothing reads across.** Each is a block split in
two units, the second ready once the first is frozen:
- **a body apart from its written signature.** A member whose type is
  written has its signature frozen first; whoever mentions the member
  reads its signature. Whoever must unfold it (conversion meets a call
  of it) reads its body, a fact of the body's unit, and waits in place
  until that unit is frozen. This is rustc's `typeck` of a body against
  the signatures of others, and Lean's asynchronous body behind a
  published signature.
- **a proof's body once its statement is fixed.** A member whose type is
  a proposition is never unfolded: any two proofs of one proposition
  convert. Its body waits on nothing that waits on it. Lean, Rocq
  (`Qed`) and Isabelle cut proofs so.

A cycle of members is one unit for its bodies; their signatures are
written, so each is frozen before the cycle's bodies.

**What each gives**, simulated on the graph of 1,336 blocks of the
library (11 of its 26 files and part of a twelfth: the run that recorded
it passed the cap of 4 GB in `rounding.lus`, through today's
elaborator). The cost of a block is the instructions today's elaborator
and kernel spent on it, on one thread; its waits are its imports. The
schedule takes, on P workers, the ready unit with the longest chain
behind it. "Cut" splits every block into a signature of no cost and its
body, and lets a dependent wait for the signature alone: the bound where
no dependent unfolds a body.

| Workers | 4 | 8 | 16 | 64 |
|---|---|---|---|---|
| files in parallel, a file's blocks in turn (the CLI today) | 1.49 | 1.49 | 1.49 | 1.49 |
| blocks | 4.00 | 4.92 | 4.92 | 4.92 |
| blocks, bodies cut | 4.00 | 5.40 | 5.40 | 5.40 |
| blocks, the largest block as costly as the next | 4.00 | 8.00 | 13.7 | 13.7 |
| the same, bodies cut | 4.00 | 8.00 | 16.0 | 19.3 |

The work is 30.0 G instructions. Three things follow:
- **Blocks in place of files is the gain**: 1.49 to 4.92 at 8 workers.
  The chain of files is 20.1 G, most of the work, because `prelude.lus`
  and the files after it are one long file chain while their blocks are
  not.
- **One block bounds the rest**: `rational_product_by_nonnegative_keeps_
  less_or_equal` in `rationals.lus` is 5.55 G, 18% of the work, a proof
  whose cost is its own search. No cut shortens a block's own work; only
  work inside it run on several threads would (about 3 times for one
  large block, `waiting-and-threads.md`), or a cheaper search, which is
  the right structure to look for first.
- **The cut adds 10%** with that block, **41%** at 16 workers and more
  beyond without it: the chain of signatures is short, so cutting bodies
  off it pays once the largest bodies are not themselves the chain.

## 6. The barrier alternative

The user's proposal: wait at a barrier, take every head a hole was given,
see that they are complete and agree, and from there go on in one fixed
order. It keeps the promise: what a rule tells is only added, and the
values at a hole are met at the barrier, in an order the text fixes, so
no scheduler changes the result. Two readings of it:
- **Generate everything, then solve.** Not possible for dependent types:
  what a call must be checked against is read off the type of its
  callee, a hole that only a solution fills. Generation stops at the
  first hole it must read, so this reading becomes the next one.
- **Rounds.** Propagate tells only; at the barrier, meet each hole's
  values in a fixed order; the reads that waited go on; repeat. Every
  read of a hole waits for the next barrier after the hole's last tell,
  so a block takes as many barriers as its longest chain of "told, then
  read, then told".

Measured in a first sample of 119 definitions that stand today, before
`one-order-samples/` was kept:
each read of a hole was given the round one after the last tell of its
class, each decision a round of its own.

| Per block | Median | 90% | Most |
|---|---|---|---|
| barriers today (decisions) | 2 | 21 | 894 |
| barriers of the rounds | 19 | 116 | 1,732 |
| rounds over today | 3.5 | 12.0 | 44.5 |

In all, 3.6 times as many barriers. A barrier reads every task and
group of the block once (`stability.rs`, the census), so the rounds add
that walk 3.6 times as often, and a rule that reads a hole stops and is
taken up again at each. It buys parallel steps between barriers, which
`waiting-and-threads.md` measured to pay nothing up to 8 cores. It keeps
what this design removes: the meeting at the barrier still needs an
order of values (by structure, since the order of tells is gone), and a
read still cannot see what a hole holds until the barrier.

The queue takes the user's part that matters: **decisions only where
nothing else can move, one at a time, in an order the text fixes**
(section 4). It drops the barrier before every read.

## 7. What leaves

**The engine** (`luminus_machine`, `luminus_rules`):
- every order but one: `draw_order`, `splitmix`, the drawn step,
  `every_order` and `orders.rs` (487 lines), the model's search of every
  order as the reference's check (`tests/reference.rs` keeps the
  programs, run once each in the model's one order);
- the refusal of two heads at the tell (`unmatched` in `equation_task`):
  the pair goes to the language's equation;
- `settling` and the freeze of a read by head at a barrier
  (`reads_whole`'s case of `Head`);
- the order by structure where it served only to make two orders agree:
  `compare_choices` and `Fault::Alike` (two choices at one place go by
  posting order), the verb `InOrder` (a set of the world read in the
  order by structure: the set's own order of insertion is one order);
  `compare_values` and `DescriptionOrder` stay where a least member of a
  class is still read (`Summary`), and go where the first value told is;
- stability as "nothing outside can still wake it" (`stability.rs`,
  `steady`, a home): a block's machine has no outside but frozen blocks,
  so a group is settled where none of its tasks is in the queue;
- `Fault::FedBack(Frozen::Hole)` from a read by head.

What stays: `shape`, the head of a value, the imitation and its part
holes, the take-apart of two values of one head, the union-find, the
store of facts with their lattices, the groups and their layers, waiting
in place on the index of readers, `#[waits]` and the flat stack, trials
as copies, rounds, the explanation run, the faults `OneHoleTwoUnknowns`,
`Unmeasured` and `ReadThenMoved`. What is new: the first value told of
each class, which a freeze keeps (`Store::told_at`), and `told`, a read
of what a hole holds that never waits, for the unifier.

**The checker** (`luminus_checker`): `same_solutions` meets two values
written at scopes of one depth in place of refusing them. Nothing of
`shape` leaves.

**The elaborator** (`luminus_elaboration`): the unifier reads a pair
through every hole of it that holds a value before it solves, with
`told`; a member's frozen terms read a hole by its head, waiting for one,
then by its settled value at its own scope (`settled_through`). The
measure's comparison of orders (`measure.rs`, `against_engine`) becomes
the comparison with moved words.

**The measure** (`measure.py`): the seeds give way to the run with moved
words; a difference there still ends the run with status 1.
## 8. The proof

`scratchpad/proof` holds 77,435 lines of Rocq. Of them, 24,883 prove
only that orders meet again, or that a mechanism which only served that
is sound; they go. The rest prove that a result is right, and stay; some
shrink where a statement about every order becomes one about the run.

**Goes** (24,883 lines):

| File | Lines | What it proves |
|---|---|---|
| `rules/DiamondGroups.v`, `DiamondRounds.v`, `DiamondTasks.v`, `Diamond.v` | 19,049 | two steps meet again (local confluence) |
| `rules/Closing.v`, `Tiling.v` | 283 | local confluence gives one end |
| `rules/Independence.v`, `Alike.v`, `Respect.v` | 2,159 | the relation "alike" and that steps respect it |
| `rules/Stages.v`, `rules/Settled.v`, `Wakes.v`, `Joins.v` | 595 | labeling, settling and joins end alike in every order |
| `necessary/AlikeAssembly.v`, `AlikeHeadSteps.v`, `AlikeSteps.v`, `AlikeTaskSteps.v` | 1,301 | `alike_steps_alike` |
| `necessary/Barrier.v`, `BarrierStays.v`, `DecisionReads.v` | 531 | a ready barrier stays ready whatever steps beside it: nothing steps beside a decision in one queue |
| `necessary/ExplainingSteps.v` | 24 | the explanation takes one order: every run does |
| `Necessity.v` | 330 | what breaks where a part of the order-free engine is taken out |
| `fixpoint/lemmas/AlikeEdits.v` | 517 | the alike edits |
| `catalogue/Orders.v` | 94 | five programs whose verdict followed an order |

**Shrinks:**
- `Engine.v` (2,454): `steps s`, every step enabled, becomes `step s`,
  the queue's one step; `settling`, the freeze of a read by head and
  the refusal of two heads at the tell go; two heads post the equation;
  a class keeps its first value told. It stays the model the
  Rust follows definition by definition.
- `EngineStatements.v` (463): layer 2's statements of every order
  (`every_order_ends_alike`, `alike_steps_alike`, `barrier_stays`) go;
  layer 1 (what a read sees), 3 (trials), 4 (the explanation) and 5 (what
  an end answers) stay.
- `fixpoint/` (8,783): each verb's file holds four parts: what the step
  reads, that it keeps what the state held, that a state at rest is
  closed under it, and that it rises with the information. The last two
  serve the end of propagation as a least fixed point, the same in every
  order (`Information.v`); they go. The first two stay: a step reads only
  the state, and propagation only adds. `Meeting.v` is written again for
  a meeting that posts the equation.
- `search/`: the search of every order becomes one run of each program
  in the model's one order, with the checks of layer 1 on every state of
  that run; `PAIRS`, the alike pairs and `Reflection.v`'s rows for the
  checks that go, go.

**Stated anew.** Three statements, each smaller than what it replaces:
- **No wake is lost** (about 150 lines): where the queue is empty, every
  task that waits waits on a target that has not changed since it began
  to wait; so every class a read by head waits on still has no head,
  and a decision taken there reads what propagation left. It is
  `waits_on_is_enough` (`necessary/Waits.v`, `TakesTell.v`, 471 lines over
  every order) stated of one run.
- **A class's first value never changes** (about 80 lines): a tell
  stamps a value the first time it is told, a union keeps both stamps,
  and the least stamp of a class's values is its first value. A freeze
  keeps it, so a decision that read a class never reads another value
  of it; and it is what `DMemory.v`, `DReuse.v` and `DCutoff.v` take of a
  hole: in `Design.v` a hole "is filled once", and a second value is a
  conflict there and an equation or a take-apart here, which leave the
  first value as it was.
- **A block is a function of the frozen blocks it imports** (about 100
  lines): the step is a function of the state (`conduct/Determinism.v`
  proves this of `Design.v`), the start of a block reads only its
  imports, frozen; so by induction over the graph of blocks, every
  schedule of blocks on threads gives each block the same result. This
  takes the place of `conduct/Threads.v`'s join of stores (182 lines) and
  of the monotone store `conduct/Ends.v` needs where a block waits on a
  fact of a block not finished: in the pool a block starts only once its
  imports are frozen.

**How much of the model can be `Design.v`'s.** `Design.v` is already one
order: `run` is a relation that `conduct/Determinism.v` proves a
function, and "waking runs a list in its order". It already reads a
hole as `value` does (`Final` of a hole's filling waits until it is
filled), fills a hole once, takes a choice only where nothing else moves
(the least stage, then the earliest place), and makes a default a trial.
What the new model adds to it, from `Engine.v`: a hole told a hole (the
union-find), the read by head and the take-apart, the second value as
the language's equation in place of a conflict, `told` for the unifier
(`Design.v` has no read of absence: "is the fact told yet? is no
reading"), and the groups `Engine.v` has beyond attempts: rounds,
trials kept to the end, the explanation's run. So the model is
`Design.v` with those five, and the `D*.v` proofs over it keep
their statements; each needs its cases for the new verbs, not a new
argument.

**Stays**, as it is:
- `necessary/Classes.v`, `Closure.v` (one head, parts one, which the
  take-apart keeps; a read sees a class as a set of heads), and
  `fixpoint/HeadOf.v`, `fixpoint/lemmas/Heads.v` (the read by head), with
  `rules/StoreOutcomes.v` (the store's classes depend on the equations
  as a set; only the stamp of the first value follows their order);
- `necessary/Waits.v`, `TakesTell.v` (`waits_on_is_enough`: a task that
  could step was woken, which one order needs as much as any);
  `necessary/Answers.v`, `Explanation.v`, `Trials.v` (what an end
  answers, that the explanation refuses exactly what the run refused,
  that a trial's step moves nothing outside its frame);
- `conduct/` (3,598): any order of **blocks** ends alike, a block's run
  given more of other blocks' facts does the same (`Ends.v`,
  `Locality.v`, `Places.v`, `Threads.v`, `Frozen.v`). Blocks still run in
  any order across threads; this is the argument that they may;
- `Design.v`, `Model.v`, `Machine.v` and the `D*.v` files over them
  (memory, cutoff, reuse, keys, fresh holes, bounds, coverage): about
  what an answer kept or taken again is, in any one order;
- `rules/` but the files above (features, listing, guards, restriction,
  relaxation, readers, handing, form, fragment, memory, invariants,
  preserved, grows, holes made once, rounds, trials, trying): about what
  a rule or a feature may do, step by step;
- `terms/`, `cost/`, `disk/`, `boundary/`, `catalogue/` but `Orders.v`.

## 9. The unlanded branches

- **`refactor/engine-language-equality`** (5 commits). `HeadOfEither`,
  a wait on either of two holes, was measured in the prototype and does
  not stay (section 2). `Solution::by_equation` and "a sort meets by the
  equation" are this design for some heads; here two heads that differ
  all go to the equation and two of one head are taken apart, so the
  switch goes. Its change of `Engine.v` and the search's programs of
  sorts serve the rewrite of the meeting.
- **`feat/heads-comparison-kinds`** (2 commits). Its conversion part
  serves, and is needed: two sorts of one class are made one where the
  block's levels can be made so, the comparison telling the levels
  (`GrowingTerms::level_site`, `levels_told_to`). Three definitions of
  the `FedBack(Hole)` sample end at `Mismatch` on a written
  `Pointer(Pair)`, a head met at two numbers of parts, `X()` against
  `X(hole)`, which the equation of today does not make one
  (`memory/fields.lus`, `summed`). A level as a part of a head in
  `shape` and kinds in `shape` are the branch's own question, apart from
  this design.
- **`refactor/canonical-equality`** (1 commit). One head per class is
  what the read by head reads; its three search programs serve as
  programs of the reference. The equation telling a hole the value read
  at its weak head (`Reader::canonical`) goes.
- **`feat/wait-any-hole`** (1 commit, `Necessity.v`): it proves the wait
  on any hole ends where a reading of the whole store does. It is right,
  and the wait costs more than the wait on the first (section 2); it
  goes with `Necessity.v`.

## 10. What catches what drawn orders caught

The drawn orders and the search of every order found defects of two
kinds (`../proof/NECESSARY.md`, `fixpoint/FINDINGS.md`).

**A result that followed the order** (`told_first`, `any_filled`, two
values at one hole, a hand order): in one order these are the design,
not defects. What is left to catch is a result that follows something
outside the program: a word's number, a hash, a thread. The net of
moved words (section 1) catches it, in the measure, on every block.

**A defect of the engine that an order showed**:

| Defect | What catches it in one order |
|---|---|
| two decisions of one hole | the store: a decided hole is decided once, a second decision is a conflict (`Decision::Disagree`), and `Store::well_formed` after every step (debug builds, today) |
| groups named alike | `Store::well_formed` after every step (today) |
| a block's store read by another (`blocks/head_not_taken_apart_beside_block`, `action_runs_in_each_block`) | the type: a block's machine holds its own store and only frozen blocks; no machine holds another's store, so the read cannot be written |
| a copy of sources taken where a thing is read (`sources/fact_from_two_places`) | the explanation runs in the same order as the run, so it must refuse exactly the blocks the run refused: an assertion at its end (`refused_where_the_run_is`, from a statement about every order to a check of every run) |
| a task able to step that no change woke | the assertion in `step` (`waits_on_is_enough`, today) |
| a decision taken before what it read had settled | the fault `ReadThenMoved` |

The reference (`tests/reference/`) keeps its programs; each runs once,
in the model's one order, and the engine must end it as the model does.

## 11. Measurements

**The prototype** (`design/engine-one-order`, not to land) holds each
point behind a switch. The configuration measured as the design is
`LUMINUS_ONE_ORDER=5` with `LUMINUS_IMITATION=reader`,
`LUMINUS_NO_HEAD_WAITS=1`, `LUMINUS_HEAD_NOT_FROZEN=1`,
`LUMINUS_SCOPES=depth` and `LUMINUS_NO_EITHER=1`: one order; a read by
head as today and never frozen; two values of one head taken apart, two
heads met by the equation, two scopes of one depth met there; the
unifier reading through told holes before it solves; the first value
kept by a freeze. "Level 2" is the prototype of the first measure: a
read gives the value, no take-apart, a wait on either hole.

**The samples** are in `one-order-samples/`: 129 definitions that end
at `FedBack(Hole)` at the base (130 lines, one block holds two), and 119
that stand at the base (138 lines with the other definitions of their
blocks); each run one definition to a process, under 60 s and 4 GB.
The base is `40bcc17d`'s behaviour, run on the same definitions.

| | Base | Level 2 | The design |
|---|---|---|---|
| `luminus_elaboration` unit tests passing | 23 of 26 | 26 | 24 |
| `FedBack(Hole)` sample: stand | 0 of 130 | 71 | 127 |
| … end at `Malformed` | 0 | 18 | 0 |
| … end at `Mismatch` | 0 | 11 | 3 |
| standing sample: still stand | 138 of 138 | 119 | 138 |
| … base `Malformed` that now stand | | 3 | 3 |
| `equality/deep_rows`, block `differ` | refused `Bound`, 2.2 GB | refused, 1.4 GB | stands, 0.42 GB |
| `arithmetic/in_a_loop` | stands | past 4 GB | stands |
| lines that differ between the two orders | | 0 of 272 | 0 of 272 |

**The unit tests.** The design passes
`a_function_written_for_the_body_hole_is_the_whole_body` and leaves
both `what_is_no_pattern_…` failing, as at the base: they need the wait
on either hole, which section 2 measured and does not take.

**What does not stand.** On the `FedBack(Hole)` sample, three
definitions of `memory/fields.lus` (`summed`, `unlocked`, `by_path`)
end at `Mismatch` at a written `Pointer(Pair)`: found `X()`, expected
`X(hole)`, one head at two numbers of parts, which today's equation does
not convert. Today's elaborator stands them. The likely cause is two
sorts whose levels the equation cannot yet make one; the conversion of
`feat/heads-comparison-kinds` is that fix (section 9). Not proved on
them. On the standing sample nothing falls. Seven of its definitions
stand at the base and in the design where today's elaborator refuses
them (the files of errors, as `equality/rows_errors.lus` `another`):
the base's core accepts a program today's refuses, a defect of the base
the design does not change.

**What each point was found by**, each a sample run:
- the occurs check through told holes: without it, 24 of 129 end at
  `Malformed`, holes told mentions of each other;
- the read by head: given the value, 18 of 138 standing lines fall
  (counted apart, `Mismatch`, `FedBack(Hole)`); given the imitation, the
  values of a class being written at scopes of one depth with other
  refinements, none do;
- no freeze of a read by head: frozen at the class's first value, 37 of
  130 `FedBack(Hole)` lines do not stand (`Mismatch` where a reader read
  a value with no head before the head came); never frozen, 3 do not;
- two heads to the equation: refused at the tell, two standing
  definitions fall;
- the first value read where there is no head, in place of the least
  value with a head: no difference on the samples;
- the wait on either hole: 2 to 8 times the steps on cycles of calls and
  casts, and one standing definition falls; dropped.

**Cost**, on the 128 standing definitions that stand in both:

| Design over base | 10% | Median | 90% | Most | All |
|---|---|---|---|---|---|
| engine steps | 0.57 | 1.00 | 1.21 | 2.04 | 0.44 |
| bytes held | 0.71 | 1.00 | 1.02 | 1.11 | 0.68 |

34 take more steps, 42 fewer; 5 hold over 5% more. The ones near twice
(`literals/numbers.lus` `given`, `externals/c_crossing.lus` `Wrapped`
and `by_value`, `inductive/positivity.lus` `Counted`,
`elaboration/entries_in_order.lus` `pick`, `memory/array_count.lus`
`used`) take every decision twice. Their run takes the base's steps
(221, 307, 516, 549 and 474, against 217, 307, 516, 554 and 481); the
other half is the explanation's second run (`Machine::run`), which the
engine starts where a block was refused `TakenBack`. A group stuck on a
read by head is refused at a barrier, where the base froze the read, and
the run is explained again although the block stands in the end. The
explanation is for a refused block (section 10); why the prototype's
run starts it for a block that stands is not traced. The run's own cost
is the base's.

**The parallel chain** of section 5 is not this design's gain.

**A whole run** would give the totals behind these samples over the
4,263 definitions and the cost per folder in instructions. It was not
started.

## 12. The cost of building it

In sessions of the length of this one, each closed by `check.sh`:
1. **The engine**, 1: the queue as the only order; out go the drawn
   orders, `orders.rs`, `settling`, the freeze of a read by head, the
   refusal of two heads at the tell, `Fault::Alike`; in come the first
   value of a class, `told`, and a stuck group refused only where no
   decision is left that could unstick it. `Engine.v` follows (`step` for
   `steps`), and the reference runs its programs in one order.
2. **The checker and the elaborator**, 1: `same_solutions` meets scopes
   of one depth; the unifier reads through told holes before it solves;
   `settled_through` reads by head, then the settled value.
3. **The nets**, 0.5: moved words in `measure.py` and `measure.rs`; the
   explanation's assertion; the proof files of section 8 deleted and
   `search/` reduced to one order.
4. **Two sorts made one with their levels** (the conversion part of
   `feat/heads-comparison-kinds`), 0.5.
5. **Blocks as the unit of the pool**, 1, and **the cut of a body from
   its written signature**, 1.5, apart from this design.

About 3 sessions for the engine in one order, before the library is
measured again on it.

## 13. Sources

Read for this design, from the primary sources, by a research agent;
each says what was taken:
- **Lean 4**, `src/Lean/Elab/SyntheticMVars.lean`: postponed problems in
  a list retried oldest first until none progresses; default instances
  only once plain steps stall, by priority, then oldest first, with a
  comment that the order changes answers (`toString 0`).
  `Elab/MutualDef.lean`, `Environment.lean`: a theorem whose statement
  has no hole is elaborated in a task behind its published signature
  (`addConstAsync`, `findAsync?`). Taken: decisions after stalling; the
  body behind its signature.
- **Agda**, `Syntax/Internal/Blockers.hs`, `TypeChecking/Constraints.hs`:
  a constraint blocked on `UnblockOnAny`/`UnblockOnAll` of metas, woken at
  the assignment, FIFO; instance and size constraints solved once per
  declaration, then metas frozen. Measured and not taken: the wait on
  any hole found open (section 2).
- **GHC**, `GHC/Tc/Solver/InertSet.hs`, `Solver/Default.hs`: a work list
  with equalities first; a unification kicks out of the inert set every
  constraint that mentions the variable; defaulting only at the top,
  after solving, each default followed by solving again. Note [Top-level
  Defaulting Plan] says why defaulting inside the solver was taken out.
  Taken: decisions where the queue is empty, one at a time, the queue run
  again after each.
- **rustc**, `rustc_hir_typeck/src/lib.rs`, `fallback.rs`,
  `rustc_trait_selection/src/solve/fulfill.rs`: obligations retried in
  insertion order to a fixed point; fallback (integers to `i32`) after;
  `typeck` a query per body that reads other items' signatures. Taken: a
  body apart from its signature.
- **Rocq**, `pretyping/evarconv.ml`, `pretyping.ml`: postponed problems
  retried where an evar they mention changed; type classes and
  heuristics at the end of a term. `-vos` skips opaque proofs. Recalled,
  not read: Barras, Tankink and Tassi, "Asynchronous processing of Coq
  documents", ITP 2015.
- **Isabelle**, Wenzel, "READ-EVAL-PRINT in parallel and asynchronous
  proof-checking" (arXiv 1307.1944): proofs forked as futures, joined at
  the end, since "proofs are not relevant for other proofs to proceed".
  Taken: the proof's body cut.
- **Idris 2**, `TTImp/Elab.idr`, `Core/Unify.idr`: at the end of a term,
  Normal, delayed, MatchArgs, Defaults, LastChance, in that order.
- **Kovács**, elaboration-zoo `06-first-class-poly`: a check blocked on
  one meta, retried when it is solved.
- **CHR**, Duck, Stuckey, García de la Banda and Holzbaur, "The refined
  operational semantics of Constraint Handling Rules", ICLP 2004 (the
  abstract read; the rest recalled): programs rely on one fixed order,
  not on confluence.
- The simulation of section 5 extends `waiting-and-threads.md`, section
  "What to expect on many cores", with the graph recorded in this round.
