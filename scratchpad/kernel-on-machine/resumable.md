# Computations that wait in place

A proposal for a decision. Nothing here is built yet.

## The question

Evaluation, conversion, layout and properties are plain Rust functions
that run inside a step of a rule. When one of them reads an answer its
rule holds no reply to, the step gives up. The rule asks the first
question that was wanted, adds the reply, and takes the whole step again
from its start (`luminus_checker/src/waiting.rs`, `settled`). The
principle "wait in place of doing again" says the computation should stop
where it stands and go on from there. The question is whether one general
mechanism can do this for every computation, and what it costs.

## What is there today, counted again

The earlier audit is right on the whole, and misses one mechanism. Each
of these is a way for a computation to wait, built for one case:

1. **The retaken step** (`settled`). Every computation runs in it. A
   step that wanted a question gives nothing back; it is run again with
   the reply.
2. **Values that wait** (`Head::Unanswered`, `Waiting`, `Resume` in
   `values.rs`). Evaluation does not stop at a missing answer. It makes a
   value that waits on the question, interns it in the store, and goes
   on. Six places open such a value: `evaluate.rs`, `describe.rs`,
   `propositions.rs`, `world.rs`, `cells.rs` and
   `features/properties/canonical.rs`.
3. **Comparison's continuation** (`convert.rs`: `Same::Waits`,
   `Residual`, `Stopped`, `Rest`, `Part`, `Under`, the count `captured`;
   `features/conversion.rs`: `Comparing`). A way of comparing that waits
   is kept as data and taken up later. Five kinds of steps are not kept
   this way and are taken again from the start of their way: two join
   points, two casts, the binders of two types, two sequences taken
   apart, two linear forms. `Comparing` itself sits inside a retaken
   step. It is cloned out of a `Boxed` at every retake.
4. **Layout as a chain of steps** (`layout.rs`). One level is 14 calls
   of `settled` or `head_answered`. Each call is a point where the level
   can be taken up.
5. **Properties as a chain of steps** (`features/properties/mod.rs`,
   `Next`, `Then`, `Kept`). The walk of a property returns the questions
   it needs and a `Then` to go on with. This one the audit did not
   count. Its questions are the engine's "a question per part", which is
   right. But each step between them is a retaken `settled`.
6. **Words with no reply** (`waiting.rs`, `for_words`). The words of a
   fault are written with no replies at all. A value that waits is
   written as it stands.

And the memos: the store keeps the value of a closure and the weak head of
a value (`values.rs`, `evaluations` and `heads`, both
`luminus_structures::Filled`). Each entry is kept with the answers it read
(`Kept`, `Reads`). A reader reads those answers again from its own
replies (`Reader::read_again`). This is the engine's memory over again: an
answer kept with what its run read, and taken again where each read still
holds (`luminus_machine/src/memory.rs`). So the audit is right that it is
a second memory. The measurements below show it is a cheap one.

One more thing the audit did not note: **the budget counts retaken
work.** Steps spent in a run that is thrown away come off the rule's
budget (`Work::step`). A limit still only refuses. But how near a rule
comes to its bound depends on how often it was retaken.

## The numbers

These are from one run of the programs net (420 programs, 29,011 blocks,
all agreeing with the kernel), with counters added for the run and then
removed. "Computation" means one call of `settled`. A "step" is one
`Work::step`, the unit of the budget. A "level" is one `Work::nested`.

| What | Count |
|---|---|
| Computations run | 22,334,274 |
| Runs, retakes included | 22,456,350 |
| Computations retaken | 122,076 (0.55%) |
| Runs per computation: 1 / 2 / 3 / 4 / 5 / 6 / 7 / 8 / 9 or more | 22,260,368 / 53,239 / 9,567 / 4,074 / 2,940 / 2,604 / 503 / 200 / 779 |
| Question wanted at a retake: property / layout | 95,109 / 26,967 |
| Steps, all runs | 80,447,226 |
| Steps in runs thrown away | 15,353,767 (19%) |
| … before the first missing answer | 6,091,557 (50 a thrown run) |
| … after it, evaluation going on past it | 9,262,210 (76 a thrown run) |
| Missing answers met in thrown runs | 762,438 (6.2 a thrown run) |
| Levels deep at the first missing answer: mean / most | 1.3 / 21 |
| Levels deep in any computation, most | 137 |
| Values that wait, interned | 69,903 |
| Head memo: reads / computed | 8,838,469 / 2,176,179 |
| Closure memo: reads / computed | 2,046,096 / 933,132 |
| Kept values read again / answers they read in all | 10,768,303 / 242,208 |
| Engine steps of the checker | 25,375,226 |

Time, from a second run with clocks around each run of a computation
(processor time summed over the test's threads):

| What | Seconds |
|---|---|
| The checker's runs of the machine | 34.6 |
| Computations inside them | 19.5 |
| Runs thrown away | 3.4 |

The engine costs about 107 ns a step in the test profile
(`cargo run -p luminus_machine --example speed`, on a shared machine).

What the numbers say:

- **The waste is real but bounded.** Retakes throw away 19% of the
  steps of computation and about 10% of the checker's time.
- **Most of the waste is after the first miss.** 60% of the thrown steps
  come after the first missing answer, while evaluation goes on with
  values that wait. That work is always thrown away. The step asks only
  the first question it wanted.
- **A stop is shallow.** At the first missing answer, a computation is
  1.3 levels deep on average and 21 at most. Keeping where it stands
  costs a few frames.
- **Almost every computation is tiny and never stops.** 99.45% run
  once. A computation takes 3.6 steps on average. Any mechanism that
  adds cost to the path that does not stop pays it 22 million times.
- **The memos' record of reads is nearly empty.** 10.8 million kept
  values were read again, and together they had read 242,208 answers.
  The second memory is mostly a plain cache of pure results.

## The candidates

### A. Each computation as a coroutine, its stack in `Kept`

Evaluation, conversion and layout become sub-rules. Each level is a
`Copy` coroutine that yields "call this level" or "I need this question".
A driver keeps the stack of levels.

- **Time.** Every call of every level goes through the driver: a yield,
  a push, a resume. That is paid on 22 million computations of 3.6 steps
  each, nearly all of which never stop. A stack kept in `Kept` is worse.
  An `Array` of `Kept` is copied whole when a value is added to any
  array but the latest one (`luminus_structures/src/shareable/kept.rs`,
  `with`). A stack that pops and then pushes is that case. So each push
  after a pop costs O(depth).
- **Space.** `Kept` frees nothing until the check of the block ends. A
  stack in it keeps every frame ever pushed: O(all steps), not O(depth).
  A running stack belongs in a `Vec`. It goes into `Kept` only when the
  computation stops.
- **Writing it.** 459 functions in 53 files take a `Work`. Each would be
  rewritten as levels with nothing but `Copy` values across a yield. The
  compiler enforces that, which is good for safety but means every local
  `Vec` must change. Bazel's guide calls its version of this "boilerplate
  intensive".
- **Determinism.** As today. The driver is the only thing that makes a
  `Work`, and a level reads only replies.
- **Proofs.** Rule-local. Machine.v does not change.
- **What it alone gives.** Depth on an array, not on the thread's stack
  ("a sequence is a loop over an array"). Today depth is on
  `GrowingStack` segments, so it is already not limited by the thread.
  The deepest computation measured is 137 levels.
- **Holes and the elaborator.** Fits: a level yields a read of a hole
  as it yields a question.

### B. A continuation as data, generalized

What comparison does, done by one mechanism for every computation. The
measurements argue for building the continuation only when a computation
stops, and not on the path that does not stop:

- A computation stays a plain function returning `Result<_, Wrong>`.
- A missing answer **stops** it. `Reader::answered` returns a stop that
  unwinds by `?`, as `Missing::Asked` already does for a comparison that
  decides by a part that waits.
- Each **resume point** the stop crosses on its way out adds one frame:
  what the level needs to go on (its handles, its place). Frames are
  `Copy` and hold store handles only.
- At the top, the frames are frozen into one `Array` in `Kept`, innermost
  first. The rule holds it by a `Copy` handle, asks the question, and
  adds the reply.
- **One driver** in `waiting.rs` takes the frames up in a loop over the
  array. It runs the innermost with the reply, hands what it gives to the
  next, and so on. If a frame stops again, its new frames go in front of
  the frames still left.
- A level that is not a resume point is taken again, from the nearest
  resume point inside the rule, with its finished parts found in the
  memos. Today's design is the case where the rule's step is the only
  resume point. Coverage is chosen by measurement, and the mechanism does
  not change as coverage grows.

This is the technique of continuations captured by unwinding: Pettyjohn
et al. (ICFP 2005) rebuild a stack from frames that exception handlers
save on the way out. It costs nothing until something captures. Bazel's
`StateMachine` is the hand-written form: each step returns the next
state, and the state is kept across restarts.

- **Time.** Nothing on the path that does not stop. At a stop:
  O(frames crossed) to build and to take up again, 1.3 levels on average
  as measured. The thrown steps go to zero where coverage is full. The
  first part alone, stopping at the first miss, removes the 9.26 million
  steps after it (60% of the waste).
- **Space.** One frozen array per stop, in `Kept` until the block's
  check ends: about 157,000 frames over the whole net. Values that wait
  are no longer interned.
- **Writing it.** One frame variant and one re-entry for each resume
  point, not a rewrite of every function. The resume points that exist
  today become frames of the one mechanism: the stages and parts of a
  comparison, a closure evaluated and a head opened (today's
  `Resume::Closure` and `Resume::Value`), each step of a layout and of a
  property.
- **Determinism.** It holds by construction, as today and by the same
  types. Only `waiting.rs` makes a `Work` and the stop type. A frozen
  continuation holds a `Kept` handle, which has no equality. So it cannot
  be a question, an answer or a key, and a stop cannot leak into what a
  rule gives. A trial copies the rule's frame as bytes. Both copies share
  one frozen array that never changes, and each takes it up on its own.
- **Proofs.** Rule-local. The assumption "a rule is a deterministic
  function of its question and its replies" stays as it is. Machine.v
  does not change.
- **Holes.** A value may mention a hole as data, a head with a spine as
  `holes.md` takes from the zoo (`VFlex`). A step that decides by a hole
  not filled stops on it, as on a question: the wanted thing gains a
  `Hole` case. The elaborator's postponed comparisons and postponed walks
  become rules stopped on a hole, taken up in place. This matters more
  than speed. A retaken step that filled a hole fills it again. A retaken
  step that made a fresh hole makes another, because the engine does not
  name a hole by its question (`memory.rs`). So **every level that fills
  or makes a hole must be a resume point.** Retaking is only safe for
  levels with no effect.
- **"Same answer" by conversion.** When the engine compares two answers
  by conversion, it asks a question, `Same(a, b)`, whose rule runs a
  comparison. That comparison may wait. With B, it waits in place like
  any other.

### C. Computations as questions of the engine

A closure evaluated or a head opened is asked as a question. The engine's
waiting and memory cover it, and `Filled` goes.

- **Time.** The memos are read 10.9 million times. Each read would be an
  ask, and an ask with an answer taken again is several engine steps at
  about 107 ns each. That is an estimate of 3 to 5 seconds of extra time
  per run of the net, before the 3.1 million runs the memory would
  record. That is as much as or more than all the waste of retaking
  (3.4 s).
- **It does not resume on its own.** The asker must stop at the ask and
  go on after it. So C needs A or B underneath. It is a choice about
  memos, not about waiting.
- **Determinism.** It improves the argument. The memo's reuse across
  rules is today argued by purity (`Filled`'s contract). Under C it comes
  under Memory.v's `replays`.
- **Proofs.** The model does not change. There are more questions of
  kinds it already has.
- **Holes.** The engine keeps no run that made a hole (`memory.rs`).
  Lean keeps its caches of `inferType` and `isDefEq` permanent only for
  terms with no metavariables (`Meta/Basic.lean`). A value that mentions
  a hole would not be kept by either.
- **Where it fits.** At coarse grain, where the engine has to see the
  computation: `Same(a, b)` for "same answer". Layout and properties of
  types are already questions.

## Recommendation

**Build B.** Stop at the first missing answer. Build the continuation
from resume points as the stop unwinds. Take it up with one driver in
`waiting.rs`. Grow coverage until the thrown steps measure zero, and
always cover every level that fills or makes a hole.

Why B and not A: A puts the cost on the path that does not stop, which
runs 22 million times. B puts it only on the stops, which happen 122,000
times at a depth of about one level. A's extra gain is depth on an array.
`GrowingStack` already keeps depth off the thread's stack, and the
deepest computation measured is 137 levels. If depth ever needs to be an
array, A can come later, with B's frames as its levels.

Why not C: it costs more than it saves, and it does not resume anything
by itself. Use it where the engine must see a computation, as for "same
answer".

**`Filled` stays**, as a cache of pure computations. Its record of reads
is the one part that copies the engine's memory, and it is nearly empty
(242,208 answers behind 10.8 million reads). Under B, a kept value whose
reads are not all answered is one more place where a computation stops.
It is no longer a value that waits. Moving the memos to the engine (C)
is worth it only if the proof of reuse matters more than about 10% of
the checker's time.

### What it removes

- The retake loop of `settled`. The loop becomes "ask, add the reply,
  take up".
- `Head::Unanswered`, `Waiting`, `Resume`, `store.waitings`, and the six
  places that open a value that waits. Answers to questions never enter
  values again; holes will, as data.
- From `convert.rs`: `Same::Waits`, `Residual`, `Stopped`, `Rest`,
  `Under`, the count `captured`, and the exception for five kinds of
  steps. From `features/conversion.rs`: `Comparing` and `resolve`. The
  comparison's stages and parts become frames.
- The 14 separate retaken steps of a layout level, and the retaken steps
  between a property's questions. `Next`/`Then` stays, because asking
  parts as questions is the engine's channel.
- `Work`'s counts `first`, `last`, `waited` and `stopped_since`.
- `for_words` as a separate path. It becomes the driver with no replies,
  which writes a stopped computation as it stands at its innermost frame.
- Retaken work counted against the budget.

### What it costs

- **Building it:** the stop type and the driver in `waiting.rs`, then
  one frame and one re-entry for each resume point. The first resume
  points are those that exist today, so the first stage is mostly moving
  code.
- **Running it:** nothing where nothing stops. At a stop, O(frames) to
  freeze and to take up, plus taking up again any levels between resume
  points.
- **Space:** frozen arrays in `Kept` for the life of a block's check, one
  per stop.

### Risks

- **A frame that leaves out something its level reads** goes on wrongly.
  Mitigation: while coverage grows, a test-only check takes each stop up
  both ways, in place and by retaking, and compares the results. The
  nets, the oracle's mutants in particular, compare the whole.
- **Holes made fresh in a level that is not a resume point** are made
  again on a retake. The rule above (every level with an effect is a
  resume point) has to be held by types, not by care. For example,
  `fill` and `hole` would be reachable only from a frame's re-entry. The
  design of that waits for the elaborator.
- **The gain is about 10% of the checker's time.** The reasons to build
  it now are the elaborator's holes and the principle, not speed alone.
- **The comparison's order of ways.** Today a comparison tries later
  ways past one that waits, then decides by the first that holds once
  answered. Stopping at the first miss asks the same first question and
  gives the same answer. The argument is in "Notes" below. The
  test-only check above guards it.
- **The measure itself.** The counts come from instrumentation added for
  one run. The work should add the stops and thrown steps to the line
  `LUMINUS_MEASURE` writes, so they are tracked, not measured once.

### Order of the work

1. Add to the measure line the stops, the frames frozen, and the steps
   taken again. These are today's baseline: 122,076 stops and 15,353,767
   steps taken again.
2. Add the stop type and the driver. Stop at the first missing answer.
   Remove values that wait. The comparison's existing resume points
   become frames. Check with the nets and the test-only comparison.
   Expected: the 9.26 million steps after the first miss are gone, and
   comparison is retaken nowhere.
3. Make the closure evaluated, the head opened, each layout step and each
   property step into resume points. Measure.
4. Add resume points where the measure still shows steps taken again,
   until it shows none. Fold `for_words` into the driver.
5. With the elaborator: `Hole` as a thing wanted, and every level that
   fills or makes a hole a resume point. `Same(a, b)` as a question for
   "same answer".

## Notes

**Why stopping at the first miss changes no answer.** `settled` already
asks only the first question a step wanted, and gives nothing until it
holds a reply. A comparison whose way waits on Q1, followed by a way that
holds, gives `Any[Stopped(Q1), Needs]`. `Comparing::resolve` takes up Q1
first and falls to the later way only if the first fails. A comparison
that stops at Q1, asks it, goes on, and tries the later way only if the
first fails asks the same questions in the same order and gives the same
answer.

**What was measured, and how.** Counters were added to `waiting.rs`,
`evaluate.rs`, `values.rs` and `lib.rs` for two runs of
`LUMINUS_MEASURE=… cargo test -p luminus_cli --test programs --
net=programs`, then removed. Each counter was summed over the test's
threads, and the last line written gives the totals. The second run added
clocks around each run of a computation. "Levels" count
`Work::nested`, not Rust calls.

## Sources

Read:

- Bazel, "A guide to Skyframe `StateMachine`s"
  (https://bazel.build/contribute/statemachine-guide). Taken: restarting
  a function from its start "has quadratic complexity"; state kept across
  restarts (`SkyKeyComputeState`) removes "virtually all recomputation";
  a `StateMachine` step returns the next step, which is a continuation as
  data; the cost is boilerplate; moving to virtual threads made analysis
  nearly 3 times slower.
- The code of `snowleopard/build`, `src/Build/Scheduler.hs` (the
  executable form of Mokhov, Mitchell and Peyton Jones, "Build systems à
  la carte"), read as summarized by a fetch. Taken: the restarting
  scheduler (Excel, Bazel) drops a task at a missing dependency and runs
  it again later from its start; the suspending scheduler (Shake) builds
  the dependency and goes on in place. Today's checker is the first;
  this proposal moves it to the second.
- Lean 4, `src/Lean/Elab/SyntheticMVars.lean`. Taken: a postponed term
  is elaborated again from its syntax (`resumePostponed` calls
  `elabTerm` on the saved syntax). Lean retakes. `src/Lean/Meta/Basic.lean`.
  Taken: `isDefEqStuck` is an exception that unwinds a stuck comparison;
  the caches of `isDefEq` are permanent only for terms with no
  metavariables, and `inferType` caches only those.
- Koppel, Scherer and Solar-Lezama, "Capturing the future by replaying
  the past" (ICFP 2018, arXiv 1710.10385), abstract only. Taken:
  continuations can be built by running again from the start, guided by
  a recording. That is today's design. The abstract states no cost.
- `holes.md` and `elaborator.md` in this directory (Agda, Idris 2,
  elaboration-zoo, smalltt, Gundry–McBride). Taken: a hole is a head of
  a value; Agda, Idris 2 and Gundry–McBride find what a solution wakes
  by a scan or a poll of what waits.

Recalled only, not read in this round:

- Pettyjohn, Clements, Marshall, Krishnamurthi and Felleisen,
  "Continuations from generalized stack inspection", ICFP 2005
  (doi:10.1145/1090189.1086393). Frames are saved by handlers as an
  exception unwinds, and the stack is rebuilt from them, at no cost until
  something captures. Only the abstract was seen; the PDF was not
  reached.
- Mokhov, Mitchell and Peyton Jones, "Build systems à la carte: theory
  and practice", JFP 2020, on the cost of restarting and of suspending.
  The PDF could not be turned into text here.
- Reynolds (1972) and Danvy and Nielsen (2001) on defunctionalization;
  Ager, Biernacki, Danvy and Midtgaard (2003) on turning an evaluator
  into a machine with an explicit stack. This is candidate A's form.
- rust-analyzer: type inference is one query for each body, with
  unification local to it.
