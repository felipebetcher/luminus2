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
- **A rule cannot read what a hole holds.** It reads the hole's
  imitation once the hole's class has a head, the same in every order.
- **The engine keeps an equality of its own**: `shape`, the head of a
  value, the take-apart of two values of one head, comparison kinds.
  It fails where equal values have different heads (`3` and
  `Successor(2)`, two proofs of one proposition).
- **A stuck read cannot wait on either of two holes**, and a barrier
  freezes a hole whose class has a value with no head while a rule could
  still give it one. That freeze is `FedBack(Hole)`, the largest row of
  the base (section 11): in a sample, nearly all are holes that stand
  for a node of the source, which their own form's rule had not told
  yet when the barrier read them. A barrier waits for the equations'
  runs (`settling`), not for the rules still waiting that would tell the
  hole.
- **The proof grows with each mechanism**: about 19,000 lines prove that
  two orders meet again.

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

**A rule reads the value a hole holds.** The verbs a rule awaits on a
hole are two, and the engine keeps what each read:

```rust
/// What `hole` holds now: its class's value, none where it is open.
/// The engine notes the hole as read by the run.
fn told<S: Solution>(hole: Hole) -> Option<S>;

/// The run cannot go on: it waits until any hole it found open since it
/// last went on is told.
fn stuck();

/// What `hole` holds, waiting until it holds a value: `told`, then
/// `stuck` while it is open.
fn value<S: Solution>(hole: Hole) -> S;
```

A rule of typing writes none of them. It reads values through the
checker's reader, which reads a hole through `value` where evaluation
meets one, so the rule is the same text in the kernel and in the
elaborator:

```rust
// features/tuples.rs: unchanged
let type_ = reader.weak_head(expected).await?;
```

The reader's one line that meets a hole (`waiting.rs`, `answer_of`):

```rust
Wanted::Hole(hole) => Erased::of(value::<Solved>(hole).await),
```

The unifier is the one rule that reads a hole without waiting. It reads
a pair through the holes that are told, solves a hole at a head that is
open, and where nothing fits, waits on every hole it found open:

```rust
// unify.rs: in place of `read_told` and `HolesRead`
match unification((question, filled), world).await {
    Unification::Waits => stuck().await,
    ...
}
```

`?f(?g[x]) = x` then waits on both holes, and goes on through whichever
is told first. No list of holes is carried by the rule.

**Waking.** A task that is stuck waits on the holes it read open since
it last went on; the index of readers keys it by the class of each. A
tell that gives one of those classes a value wakes it. Facts are read
as today: `AtLeast` and `FinalValue` wait on a threshold of the fact's
lattice, which is no order question.

**What a read gives.** The class's value is the first value told it.
The prototype gave the least value with a head where there was one,
else the least value; the difference is one of the things the whole run
of section 11 would show.
A second value does not replace it: it meets it (section 3). So a value
read is never taken back, and a rule woken has nothing to read again
but what it had found open.

**What a read gives is at the class's scope.** A class holds holes of
several scopes, and its value is written at the scope of the hole it
was told. A reader that evaluates the value reads it under the values
of its own scope, as a mention is read today. What freezes a member's
terms reads each hole by `value`, then writes the value at that hole's
own scope (`settled_through`, `written_through`), and a hole that never
holds a value leaves its group stuck, refused at the end.

**The occurs check reads through told holes.** It is the unifier's, as
it writes a solution: before it tells `?a`, it reads the solution
through every hole that holds a value, and meets `?a` there or not. One
thread tells at a time, so two holes that name each other cannot both
pass it: the second solution, written after the first, reads the first
and meets its own hole. Today's check reads the pair as it stands, which
was right only while no hole was read through; the prototype kept it,
and section 11 shows what follows: holes that name each other, written
without end. The engine keeps its own net, the depth of a value told
(`Unmeasured`), shallow; in debug builds, a tell also checks that the
value read through does not reach its own class, which costs the walk of
what it reads and finds a fault of the unifier at the step that made it.

## 3. Two values at one hole

**The first value stays; the second goes to the language's equation.**
The engine keeps, for each class of holes, the first value told. A
second value is the equation of the two, a task of the language's
equation (`Solution` for `Solved`, `luminus_checker::same_solutions`):
the two must convert, and conversion meets their holes through `Unify`.
`3` and `Successor(2)` convert; two proofs of one proposition convert;
two heads that differ refuse, through the language, with its error.

The engine has no equality of its own. What is left of the present
machinery:

| Today | In one order |
|---|---|
| `Shape` (hole, head, other, waits), `Solution::shape` | gone |
| `Solution::Head`, `with_parts`, `part`, `SolvedHead`, `HeadOfSolution` | gone |
| the imitation, its part holes, `Kept::Read`, `read_head` | gone: a read gives the value |
| the take-apart of two values of one head (`meet_one`) | gone: the equation |
| two heads unequal at the tell (`unmatched`, `TwoHeads`, `Unequal`) | gone: the equation refuses |
| comparison kinds (`feat/heads-comparison-kinds`) | gone: conversion knows how each type compares |
| `Summary` of a class: heads, least headed, least waits, least hole | one value, the first told |
| union-find of the classes, a hole told a hole | stays |
| `settling`, a read of a head answered at a barrier | gone |
| `SolutionNode::Rebuilt`, `Bound`, `Binding` (the values written by `with_parts` and parts under binders) | gone with the imitation |
| the order by structure of values (`compare_values`, `DescriptionOrder`) | gone: the first value needs no least |

A hole told a hole joins the two classes; where both hold a value, the
older class's value stays and the other's is its equation.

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
   read by `SettledValue` is given what it holds or none;
4. the stuck groups at the least place are refused.

**A decision that read too early.** A read at a barrier (a fact read
whole, a hole read open by `SettledValue`) that a later step changes is
a fault of the rules, as `FedBack` is today, renamed `ReadThenMoved`:
its hole or fact, and the decision that read it. A hole read by `value`
can no longer be frozen, so `FedBack(Hole)` has only this source left.

## 5. Parallelism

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

Measured on the sample of definitions that stand today (section 11):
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
- the heads: `Shape`, `Solution::shape`, `Solution::Head`, `with_parts`,
  `part`, the imitation and its part holes (`Reading::imitation`,
  `read_head`, `Kept::Read`, `Counts::part_holes`), the take-apart
  (`meet_one`, the `equated` pairs of one head), `unmatched`, the two
  heads and the least headed member of `Summary`, `the_head`,
  `class_head`;
- `settling` and the freeze of a read by head at a barrier
  (`reads_whole`'s case of `Head`);
- the order by structure where it served only to make two orders agree:
  `compare_values`, `compare_heads`, `compare_choices`,
  `DescriptionOrder` and `compare_described` (the least of a class, two
  choices at one place), `Fault::Alike`, the verb `InOrder` (a set of the
  world read in the order by structure: the set's own order of
  insertion is one order);
- stability as "nothing outside can still wake it" (`stability.rs`,
  `steady`, a home): a block's machine has no outside but frozen blocks,
  so a group is settled where none of its tasks is in the queue;
- `Fault::FedBack(Frozen::Hole)` from a read by head.

What stays: the store of facts with their lattices, the groups (block,
try, frame, trial, round) and their layers, the union-find of holes,
waiting in place on the index of readers, `#[waits]` and the flat stack,
trials as copies, rounds, the explanation run, the faults
`OneHoleTwoUnknowns`, `Unmeasured` and `ReadThenMoved`.

**The checker** (`luminus_checker`): `solution_shape`, `SolvedHead`,
`HeadOfSolution`, `with_parts`, `part_scope`, `SolutionNode::Rebuilt`,
`Bound` and `Binding`, `Proof`'s special place ("no rule reads one by its
head": a proof is a value the equation compares by its type, as any).
`waiting.rs` reads a hole with `value`. What stays: `same_solutions`,
the language's equation, now the one meeting; conversion with holes
(`Need::Unify`); the reader and its waits.

**The elaborator** (`luminus_elaboration`): `read_told` and the reading
of a pair through the holes it was told (`HolesRead`, `heads_as_met`,
`Unification::Waits(holes)` carrying its holes): the pair is read through
every hole that holds a value, and `stuck` waits on those it found open.
The measure's comparison of orders (`measure.rs`, `against_engine`)
becomes the comparison with moved words. `ContentOrder` stays where a
place is not enough to report an error at one place; it goes from
choices and holes.

**The measure** (`measure.py`): the seeds give way to the run with moved
words; a difference there still ends the run with status 1.

## 8. The proof

`scratchpad/proof` holds 77,435 lines of Rocq. Of them, 29,327 prove
only that orders meet again, or that a mechanism which only served that
is sound; they go. The rest prove that a result is right, and stay; some
shrink where a statement about every order becomes one about the run.

**Goes** (29,327 lines):

| File | Lines | What it proves |
|---|---|---|
| `rules/DiamondGroups.v`, `DiamondRounds.v`, `DiamondTasks.v`, `Diamond.v` | 19,049 | two steps meet again (local confluence) |
| `rules/Closing.v`, `Tiling.v` | 283 | local confluence gives one end |
| `rules/Independence.v`, `Alike.v`, `Respect.v` | 2,159 | the relation "alike" and that steps respect it |
| `rules/StoreOutcomes.v` | 1,609 | the store depends on the equations as a set: with the first value kept, it depends on their order, by design |
| `rules/Stages.v`, `rules/Settled.v`, `Wakes.v`, `Joins.v` | 595 | labeling, settling and joins end alike in every order |
| `necessary/AlikeAssembly.v`, `AlikeHeadSteps.v`, `AlikeSteps.v`, `AlikeTaskSteps.v` | 1,301 | `alike_steps_alike` |
| `necessary/Barrier.v`, `BarrierStays.v`, `DecisionReads.v` | 531 | a ready barrier stays ready whatever steps beside it: nothing steps beside a decision in one queue |
| `necessary/Classes.v`, `Closure.v` | 1,807 | one head, parts one (the take-apart), and reads see a class as a set |
| `necessary/ExplainingSteps.v` | 24 | the explanation takes one order: every run does |
| `Necessity.v` | 330 | what breaks where a part of the order-free engine is taken out |
| `fixpoint/HeadOf.v`, `fixpoint/lemmas/Heads.v`, `fixpoint/lemmas/AlikeEdits.v` | 1,545 | the read by head and the alike edits |
| `catalogue/Orders.v` | 94 | five programs whose verdict followed an order |

**Shrinks:**
- `Engine.v` (2,454): `steps s`, every step enabled, becomes `step s`,
  the queue's one step; the imitation, `shape`, the take-apart and
  `settling` go; the meeting posts the equation. It stays the model the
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
  to wait; so every hole a stuck task found open is still open, and a
  decision taken there reads what propagation left. It is
  `waits_on_is_enough` (`necessary/Waits.v`, `TakesTell.v`, 471 lines over
  every order) stated of one run, whose targets are now the holes read
  open and the facts read by threshold.
- **A class's value never changes once it has one** (about 80 lines): a
  tell gives a value to a class that has none, or posts the equation of
  the two and leaves the value; a union keeps the older class's value.
  This is what lets a rule read a value and never read it again, and it
  is what `DMemory.v`, `DReuse.v` and `DCutoff.v` take of a hole: in
  `Design.v` a hole "is filled once", and a second value is a conflict
  there and an equation here, which tells nothing of the hole itself.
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
union-find), the second value as the language's equation in place of a
conflict, `told` and `stuck` (`Design.v` has no read of absence: "is the
fact told yet? is no reading"), and the groups `Engine.v` has beyond
attempts: rounds, trials kept to the end, the explanation's run. So the
model is `Design.v` with those four, and the `D*.v` proofs over it keep
their statements; each needs its cases for the new verbs, not a new
argument.

**Stays**, as it is:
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

- **`refactor/engine-language-equality`** (5 commits). `HeadOfEither`
  (a wait on either of two holes) is what the prototype took, under its
  switch, and what `stuck` generalizes to every hole found open.
  `Solution::by_equation` (a head whose values meet by the equation)
  and "a sort meets by the equation" are this design for some heads; in
  one order it holds of all, so the switch goes. Its change of
  `Engine.v` (the tell takes apart no value of a head that meets by the
  equation) and the search's programs of sorts (head 9) serve the
  rewrite of `Engine.v`'s meeting. "A value taken apart only where its
  type compares by head" and the counts of reads by head go.
- **`feat/heads-comparison-kinds`** (2 commits). The part about
  conversion serves: two sorts of one class, and two mentions of one
  member, are one where the block's levels can be made so, and the
  comparison tells the levels (`GrowingTerms::level_site`,
  `levels_told_to`). That is the language's equation of two sorts, which
  now meets every pair of sorts. A level as a part of a head
  (`SolutionNode::Level` in `shape`) and kinds in `shape` go. "Held calls
  by their type" and "records that hold themselves" are about the
  checker's values and serve where conversion needs them.
- **`refactor/canonical-equality`** (1 commit). One head per class is a
  step to one value per class, which this design takes. Its three search
  programs (a value that waits, told in the frame) serve as programs of
  the reference. The language's equation telling a hole the value read
  at its weak head (`Reader::canonical`) goes: the first value stays.
- **`feat/wait-any-hole`** (1 commit, `Necessity.v`). It proves, over
  small models, that waiting on the first hole misses answers and that
  waking on any hole ends where a reading of the whole store does. The
  conclusion is `stuck`; the proof is about the order-free engine and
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

**The prototype** (`design/engine-one-order`), behind
`LUMINUS_ONE_ORDER`, measures the design without building all of it:
- level 2: a read by head gives the class's value as it is (the least
  value with a head, else the least value), never an imitation; two
  values of a class meet by the language's equation alone (no take-apart,
  no two heads refused at the tell); the unifier waits on either of the
  first two holes its reading lacks (`HeadOfEither`, from
  `refactor/engine-language-equality`); a member's frozen terms read
  each hole by its value, waiting until it has one;
- a drawn order is the queue taken first in, first out, decisions only
  where no task can step: the second fixed order, for the measure only;
- level 1: only the read of a value with no head, at once.

It does not build the unifier reading through told holes, nor its
occurs check through them (section 2). That gap is the cause of most of
what it breaks, below.

The base is the run of every test folder at `40bcc17d` (`syntax/`
aside): 4,263 definitions, 2,366 stand, 769 end at `FedBack(Hole)`, 479
at `Malformed`, 88 at `FedBack(Fact)`. Each sample below ran one
definition to a process, under 60 s and 4 GB.

**The three failing elaboration tests** (`luminus_elaboration`, unit
tests): at the base 23 of 26 pass; level 1 the same 23; level 2 all 26,
`a_function_written_for_the_body_hole_is_the_whole_body` and both
`what_is_no_pattern_…` included, with no test changed.

**`FedBack(Hole)`**: one definition in six, 129 (130 lines: one block
holds two of them), across 21 folders. What
the frozen hole stood for at the base: a node read as a value (`Node
Value`, 56), a node read as a result (`Node Result(0)`, 65), the rest a
type of one of these, a binder left out, a type not written, a part.

| At level 2 | Count | Today stands / refuses |
|---|---|---|
| stands | 66 | 62 / 4 |
| `Malformed` | 24 | 19 / 5 |
| `Mismatch` | 11 | 7 / 4 |
| counted apart | 14 | 10 / 4 |
| `FedBack(Hole)` | 5 | 4 / 1 |
| other refusals | 10 | 2 / 8 |

Half stand. Every `Malformed` traced (9 of 9) is a cycle: the holes told,
read through, name each other, and writing the frozen term never ends
(`WriteError::TooDeep`). The unifier writes a solution reading the pair
as it stands, so a hole told `f(?b)` and `?b` told a value that mentions
the first hole both pass its occurs check. Reading through told holes is
section 2's rule; the prototype lacks it. The `Mismatch` were not traced
to a cause.

**Definitions that stand today**: one in twenty, 119 (with the other
definitions of their blocks, 129 at the base standing).

| At level 2 | Count |
|---|---|
| stands | 108 |
| `Malformed` | 6 |
| `Mismatch` | 4 |
| `Recursion` | 4 |
| counted apart | 3 |
| `FedBack(Hole)` | 2 |
| `NoNumber`, `FedBack(Fact)` | 2 |

84% still stand. Of the 52 that stand at both and were run for their
steps: the median takes as many engine steps and holds as many bytes;
the 90th percentile 2.2 times the steps and 1.8 times the bytes; the
most 6.0 times the steps; in all 1.77 times the steps. Meeting by the
equation runs conversion where the take-apart was a step of the store.

**The programs past 4 GB at the base**:
- `equality/deep_rows`: ends in both; its block `differ` holds 2.2 GB at
  the base and 1.4 GB at level 2, refused `Bound` in both.
- `literals/float_keyed_precision` and `literals/floats`: past 4 GB at
  the same definition in both, `rounded_once` and `half_single_bits`, a
  proof by `.Reflexivity` that computes the bits of a float. The order
  is not their cause. Three `FedBack(Hole)` in the first now stand.
- `arithmetic/in_a_loop`, which ends at the base, passes 4 GB at level 2
  and at level 1, in its first block: a hole in a `loop` whose proof
  would be a call of the loop inside its own body. Reading a value with
  no head at once lets a reader evaluate it; the likely cause is the
  same cycle through a told hole, not shown.

**How often the verdict depends on the order**: the two fixed orders,
the queue last in first out and first in first out, gave the same
verdict and the same frozen terms on every line sampled: 130 of the
`FedBack(Hole)` sample, 45 of its re-run, 133 of the standing sample.
None differed. The base promises this; one order shows it is rarely
something to pay for.

**A whole run** at the end would show the totals behind these samples:
the rows of the table over 4,263 definitions under the full design, the
cost per folder in instructions, and the differences between the two
fixed orders. It is worth starting once the unifier reads through told
holes (step 2 of section 12), not before: today it would mostly count
the cycles above.

## 12. The cost of building it

In sessions of the length of this one, each closed by `check.sh`:
1. **The engine**, 1.5: the queue as the only order; `value`, `told`,
   `stuck`; one value per class; the meeting as the equation; decisions
   where the queue is empty; `ReadThenMoved`; out go the heads, the
   imitation, `settling`, the drawn orders, `orders.rs`, the order by
   structure of values and choices. `Engine.v` follows (`step` for
   `steps`), and the reference runs its programs in one order.
2. **The checker and the elaborator**, 1.5: `waiting.rs` reads by
   `value`; `solution_shape`, `SolvedHead`, `Rebuilt`, `Bound`, `Binding`
   go; the unifier reads through what is told, with its occurs check,
   and waits by `stuck`;
   `read_told`, `HolesRead` and `heads_as_met` go. The cost of meeting
   every pair by the equation is worked here (section 11).
3. **The nets**, 0.5: moved words in `measure.py` and `measure.rs`; the
   explanation's assertion; the proof files of section 8 deleted and
   `search/` reduced to one order.
4. **Blocks as the unit of the pool**, 1: `luminus_cli` checks blocks,
   not files, across one pool, the longest chain first.
5. **The cut of a body from its written signature**, 1.5, once the
   rest stands: a member's body as a unit of its own, its unfolding a
   read of a fact that waits.

About 6 sessions; 3.5 before the library is measured again on it.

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
  declaration, then metas frozen. Taken: `stuck` as a wait on any hole
  found open.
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
