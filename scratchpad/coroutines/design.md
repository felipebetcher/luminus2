# Computations as coroutines: the design

Kept true as the conversion is built, on `explore/run-region-all`.
Steps 1 to 8 of the order below are built; 9 and 10 are not. What a
frame keeps across a wait is frozen in the run's region (The region of
a run, below); the lists and owned values of the run that steps 2 to 8
built on are gone.

This is the design of the conversion of the checker's computations
into coroutines that wait in place. It is written for the user, who
decides. Every claim says what it rests on:

- **measured**: on the programs net, 6 threads, by the checker's
  measure (`LUMINUS_MEASURE`), which counts each check's instructions
  per thread (`luminus_structures::thread_counts`);
- **prototyped**: code on `explore/pausable-measure`, converted by
  script on a hand-written executor, with its `results/`;
- **built**: code on this branch, with its tests;
- **argued**: reasoning, not yet run.

What a writer of a rule or a computation touches is marked as one of:

- **invisible**: the macro or the executor does it;
- **forced by the types**: the wrong way does not compile, and the
  error names the right way;
- **a choice**: the writer decides. The design leaves none of these
  without a reason.

The aim, in the user's words: "A ideia é ter só o jeito certo de
escrever e ele ser o melhor." There is one way to write, and it is the
best.

## What is decided, and why

- **Every waiting function is one coroutine.** The macro gives rustc
  the body the writer wrote, as one coroutine, with each `.await` a start
  of the callee that yields where it waits. So the borrow checker is
  rustc's alone: the macro decides nothing about borrows, and refuses no
  body rustc accepts. Where that costs speed, the answer is a faster
  executor, and parallelism repays the rest.
- **A call begins in place.** The executor reserves the callee's frame
  on the frame stack and runs it at once on the native stack; the frame
  is written only where it yields.
- **Frames are `Copy` and `Shareable`.** They live on a frame stack.
  Between two `.await`s a body is ordinary Rust; across one it keeps
  only frozen data (`&'run [T]`, `&'run T`) in the region of its run,
  reached through `self`, whose lifetime `'run` is fresh for each run.
- **A question waits in place.** Nothing is taken again.
- **A run carries one `Copy` state of its driver's.** For the checker
  that is the rule's budget, its replies, where a refusal is placed and
  the question the run waits on. It is saved with the run where it
  waits.
- **Levels are not merged.**

## The two kinds of function

A writer keeps one distinction. A function either answers a question
the engine asks, or it may wait for answers.

- **`#[answers]`** marks the function that answers a question. It is
  registered as that question's rule (`language.rule(...)`). Its first
  parameter is the question, and it gives the question's answer or a
  refusal. Today this is `#[rule]` on functions such as
  `layout::laid_out`.
- **`#[waits]`** marks every other function that may wait. These are
  computations (`evaluate.rs`, and in later steps `convert.rs`, ...) and
  the helpers rules share (`Reader::reply`, `Reader::reread`).

The two names say what the function is for. **Built:** both are in
`luminus_rule`, on one base (`syn`). `#[answers]` makes today's rule
coroutine, whose `.await` runs a request inline, and `#[rule]` is its
alias while rules use it. A rule's body becomes a `#[waits]` body run on
the frame stack in step 10; until then a rule awaits a computation
through the rule that drives its run (`driven`, `waited`). `.await` outside either
marker is refused by rustc. A call to a waiting function whose value is
not awaited is refused: its type is `#[must_use]`, with the text "a
waiting call runs only where it is awaited", and the project's lints
make warnings errors (**built**).

## The macro

One function in, one function out, read and written as a syntax tree
(`syn`, `quote`). **Built** in `luminus_rule/src/call.rs` (the call) and
`waits.rs` (the body).

### What a waiting function becomes

`#[waits] fn f(RECEIVER, PARAMETERS, LISTS) -> R { BODY }` becomes two
functions:

```rust
fn f<'run, ..>(RECEIVER, PARAMETERS, LISTS)
    -> Call<for<'call, 'given..> fn(S, Entry<'run, 'call, L>, A, Mark) -> Start<R>, S, A, L>
{
    Call::new(plain_f, RECEIVER, (PARAMETERS,), (LISTS,))
}

fn plain_f<'run, 'call, 'given.., ..>(RECEIVER, entry: Entry<'run, 'call, L>, arguments: A, mark: Mark)
    -> Start<R>
{
    let (run, (LISTS,)) = entry.open();
    let (PARAMETERS,) = arguments;
    begin(run, mark, move || #[coroutine] move |run: Run<'run, '_>| -> R { BODY })
}
```

and each `EXPRESSION.await` in BODY becomes

```rust
'awaited: {
    let waiting = match Waitable::start(EXPRESSION, run) {
        Start::Done(value) => break 'awaited value,
        Start::Waits(waiting) => waiting,
    };
    yield Pushed;
    taken(run, waiting)
}
```

- **A call is a value.** `f(args)` keeps the arguments and runs nothing.
  `.await` runs it.
- **The statements are the writer's**, in the writer's order, in one
  coroutine. rustc checks every borrow of the body as it checks any
  coroutine. The start of the callee is gone before the yield, so a
  callee's value that is not `Copy` is not kept across it.
- **The plain function is a function, not a closure.** A closure would
  make the call an opaque type, and a recursive call inside its own
  defining scope that hands down a list of another lifetime is refused
  by rustc ("concrete type differs from previous defining opaque type
  use", tried). A function pointer names every type, so a recursive call
  is a call like any other. The plain function is a sibling of `f` where
  `f` has a receiver or names `Self`, and an item inside `f` otherwise.
  An optimizing build sees the pointer's target where the call is made.
- **`Call` implements `Waitable`.** Its methods are `start(self, run)`
  and `start_at(self, run, mark)`. A request of the engine (`ask` and
  every other verb) is `Waitable` too.
- **One meaning of `.await`.** Inside a coroutine, `EXPRESSION.await`
  starts the expression, goes on with its value where it ended, and
  where it waits yields, then reads its value (`taken`). It means the
  same for a call and for a request.
- **`Run<'run, 'call>`** holds the address of its thread's stacks and
  state, and two lifetimes. `'run` is the
  run's, the same for every call of it. `'call` is the call's own: the
  plain function is a function for every `'call`, and rustc infers
  `'run: 'call` from `Run`'s fields. The macro binds it as `run`, an
  identifier only its own code can name (hygienic): a body that writes
  `run` does not compile (`tests/refused/run_named.rs`), and reaches the
  run's state through its region.
- **The parameters' lifetimes.**
  - Each named lifetime and type parameter of `f` outlives `'run`: a
    frame may keep it. So does `Self` where the receiver is taken by
    value, with the lifetimes of its `impl`.
  - A lifetime elided in a parameter is named `'lent_` and the
    parameter's name, with no bound: a frame cannot keep it, and the
    error says so by that name. Since the frame keeps every parameter
    the body names, a borrow of a caller's local is not a parameter of a
    waiting function: a slice is frozen, or of the world, and of a named
    lifetime.
  - `elided_lifetimes_in_paths` is denied on `f`: a lifetime hidden in a
    path cannot be named in the type of the call.
- **Loops.** A `for` whose body awaits goes over `loop_over(E)`: a range
  goes over its `Indices`, a slice over a `Slice`, an array over its
  items, all `Copy`. Any other iterator is refused by the trait
  `LoopOver`, whose message names the remedy.
- **`begin`** reserves the coroutine's frame at the top of the frame
  stack, and runs it at once, in place, in a native frame of its own
  (`inline(never)`). It writes the frame only where it yields. Past 48
  frames nested in place, or below the thread's native floor, the frame
  waits for the driver, so native stack use is bounded whatever the
  recursion (**built**, tested to a depth of 500).

### What the types force

Each is **built** and tested by a program of
`luminus_rules/tests/refused/` that must be refused with the text quoted.

- **No borrow of a local crosses a wait.** `begin` takes coroutines
  `C: 'call`, the call's own lifetime, which outlives no local.
  - A frame that keeps a parameter with an elided lifetime: "lifetime may
    not live long enough", "lifetime `'lent_item` defined here" at the
    parameter, and at the writer's `.await` that makes the frame:
    "function was supposed to return data with lifetime `'call` but it is
    returning data with lifetime `'lent_item`".
  - A borrow of a local lent to a call whose frame keeps it:
    "error[E0597]: `local` does not live long enough", "argument
    requires that `local` is borrowed for `'run`", at the borrow.
  - References into the world (a named lifetime, which outlives `'run`)
    pass.
- **No owner crosses an `.await`.** `begin` requires `C: Frame`, a trait
  implemented for every `Copy` type. A `Vec` across a wait: "error[E0277]:
  the trait bound `Vec<u32>: Copy` is not satisfied in `{coroutine@..}`",
  at the writer's `.await`, with "has type `Vec<u32>` which does not
  implement `Copy`" at the variable and "required by a bound in `begin`"
  at `Frame`. The doc of `Frame` names the remedy, the region.
- **A call is awaited.** Used as its value: "error[E0308]: mismatched
  types … expected `u32`, found `Call<_>`". Dropped: "error: unused
  `Call` that must be used … a waiting call runs only where it is
  awaited" (the project's lints make it an error).
- **A loop whose body waits keeps a `Copy` iterator.** Over `iter()`:
  "error[E0277]: a loop whose body waits goes over a range, a slice, an
  array or `indices`: `std::slice::Iter<'_, u32>` is none of them", with "go over
  the indices of the items, or over a slice of them".
- **A closure cannot wait.** "error: a closure cannot wait: it runs as
  plain code. Write a loop, or a `#[waits]` function", at the `.await`.
- **A borrow of a frame's own local across a wait** is refused by rustc
  (E0626, "borrow may still be in use when coroutine yields"): a frame
  moves, so it cannot point into itself.
- **What a frame keeps across an `.await` is frozen** (The region of a
  run, below), and each misuse is a rustc error, tested by a program of
  `luminus_rules/tests/refused/`: frozen data returned from the run,
  stored where it outlives it, named with a lifetime of the writer's,
  frozen with a cell in it, owned with a borrow in it, written through a
  `&mut` a caller lent, kept in the run's state, a region handed to a
  nested run (`HoldsNoRegion`), and a type claimed to hold no borrow.
- **Iterators across an `.await`.** A loop whose body waits goes over
  `loop_over(E)`: a range, a slice, an array or `indices` (**built**).
  Other iterators are refused, with the remedy named.


## Conversion, as the prototype measured it

Conversion (`convert.rs`) is the part that stops most. 90,805 of the
122,586 stops on the net are its read of a one-value property; layout
holds 15,461. The prototype converted it too (`49e7ad17` on
`explore/pausable-measure`, its `results/convert.txt`), in its own
executor and its start form, so its numbers are not this design's:

- verdicts and counts unchanged on all 29,012 blocks; evaluation and
  conversion converted cost +0.7% (test) and −1.0% (release) against
  plain code without records;
- waiting in place reached 12,549 of the one-value stops. 81,823 others
  were in comparisons called from plain code: `unify.rs` 51% and
  `reading.rs` 43% (a sample of their native stacks), then
  `taking_apart.rs` and `memory/cut.rs`. They wait in place once those
  callers are converted (step 5);
- trials: 12,549 pauses, each taken up twice from its copy, all ended
  alike. A paused stack held 1,307 bytes on average; saving cost about
  1,105 instructions, and taking up about 355;
- **the `Copy` context fixed a defect.** `Converting` shared one
  `&mut self` reader. When a fault was caught after `binders_same`,
  `eta` or `heads` had changed it, the stages after ran under the inner
  reader's context. A `Copy` context, changed by copying for a call and
  never restored by hand, cannot leak. No verdict on the net moved;
- where the comparison's state went: its reader and its levels are one
  `Copy` value that each frame holds, its rows a frozen slice, and its
  needs a persistent array handed down and given back;
  callers outside keep `Converting::new(..).compare(..)` as their plain
  entry.

## What goes, and what takes its place

| Was | Gone | What keeps its guarantee |
|---|---|---|
| Replay (`waiting.rs`): `settled`'s loop of frames, `Frame`, `Call`, `ComparisonCall`, `Recorded`, `Given`, `Handed`, `Record`, `Mark` | All, in step 8 | A question waits in place. Nothing is taken again, so nothing needs records. Evaluation's resume points went in step 3. |
| The records of each resume point (`resume_point`, `handed_back`, `ended`, `stopped_in`) | All | **Measured** by the prototype to cost 15.3G (test) and 11.6G (release) on plain code. |
| `settled`'s retakes from the start of a step | All | The same. |
| `Work` as the carrier of replies | In step 8; replaced by the run's state (`Computing`) | It holds the budget, the replies, where a refusal is placed and the question waited on, and is passed by the executor, not by the writer. |
| `GrowingStack` and `deeper` in computations | Gone from evaluation; the rest in step 9 | Recursion lives in the frame stack. The native stack is bounded by the depth bound and the native floor of `begin`. The rules' and the kernel's own `deeper` stay. |
| The test-only replay check (`taken_again_whole`) | Goes with replay | Replaced by the trial check: test builds take each pause up twice from copies and compare the endings (**built**, `driven`), for every pause of every run. |
| The budget (`Budget.steps`, `Wrong::Bound`) | Stays | Steps count as before, in the run's state. A limit only refuses. |

**Determinism.** A computation is a pure function of its arguments and
the replies its run holds. That is what made replay correct, and it is
what makes waiting in place, trials and the memos correct.

- **Argued:** nothing in the design depends on it more than replay did.
- The trial check tests it directly in every test build.
- **Memos** (`store.evaluations`, `store.heads`) keep a value with the
  answers it read. A run that reads it reads those answers again, and
  waits where it has no reply to one (**built**). A key may now be filled
  by another rule while a run that looked it up waits; it is filled with
  the same value, which `Filled::fill` asserts in test builds.

## The executor

**Built** in `luminus_rules/src/runs.rs`, with its safety argument at the
top of the module.

- **The frame stack.**
  - A growable array of bytes, one for each thread. Each frame is a
    coroutine's bytes, then a header: how to resume it, its size, where
    the lists of its call start, and its serial number.
  - A call reserves its frame's room on top where it begins, and writes
    its bytes and header only where it yields (`seal`): a frame that ends
    in place is never written and takes no serial.
  - The driver resumes the frame on top by reading it out to the native
    stack, resuming it there, and writing it back where it yields. So no
    address into the stack is held across a resume, and the stack may
    grow.
  - A frame holds no address of the stacks or of another frame. Offsets
    count from the run's floor, so a paused run is taken up at any height
    of any thread's stacks (tested at another height).
  - A frame that ends leaves its result in the result slot, marked with
    its serial; the frame under it reads it there, and a read of the
    wrong serial panics. Serials are never reused on a thread's stacks,
    and a run taken up moves the counter past every serial it holds.
- **`Run` carries the address of the thread's stacks.** Each thread's
  stacks and state are one thread-local (`THREAD`). The driver reads its
  address once, and hands it to every call in its `Run<'run, 'call>`, so
  no operation of a call looks the thread-local up. rustc keeps a
  coroutine's local at every yield once it has been borrowed, so the
  `Run` is in every frame, with the address of the stacks it began on.
  That address is right wherever the frame resumes, because a run is
  taken up on the thread that paused it: `Run` and `Paused` are neither
  `Send` nor `Sync`, and the `Kept` that holds a paused run's bytes is
  neither. Taking a run up on another thread would need every `Run` a
  frame keeps to be handed anew at each resume: the coroutine's `run`
  could be, as the value of each `yield`, but a copy the writer makes,
  or a loop's `Items`, could not, and rustc cannot refuse a `Run` kept
  across a yield while it keeps `run` there once borrowed.
- **The region.** Each run has one (`runs/region.rs`); its marks are in
  the frames' headers (The region of a run, below).
- **The state.** A run carries one `Copy` value of its driver's, its
  state: `drive(kept, state, call)` hands it in, `Run::state` lends it to
  a closure in place, a pause saves it in `Paused` and `take_up` restores
  it, and a nested run has its own. It is beside the stacks in the
  thread's `THREAD`, in a cell of its own, so the `&mut` lent to the closure is not reached
  by a borrow of the stacks; a flag refuses a second loan, and driving a
  run while it is lent. Each read checks the state's type, by `TypeId`.
  At most 128 bytes.
- **Waiting on a request.** A request awaited in a run (`ask` and the
  other verbs, and any rule coroutine) is resumed once; where it hands the
  engine a verb, it is pushed as a frame, the verb is set, and every frame
  under it yields up to the driver. `drive` gives `Driven::Waits(verb,
  paused)`, the run's frames, lists and state saved in the `Kept`.
  `take_up(kept, paused, reply)` writes them back and resumes the request
  with the reply. So a run yields verbs and takes replies as a rule does,
  and nothing in it is the checker's: the checker's `Wanted` goes to the
  engine as its question (`answer_of`).
- **Trials.** A paused run is a handle into a frozen array and its
  state; copying it is O(1), and each copy is taken up on its own
  (tested: one pause taken up three times with two replies, each ending
  as its reply says).
- **Another thread.** Nothing in a paused run is bound to its thread. A
  `Kept` is not `Send` today, so the tests take a pause up at another
  height of the stacks, and not on another thread.

**The cost of a call** (**measured** before the changes of "The cost
of a call, part by part", release, a recursion of 2^21 calls that end
at once, by `thread_counts`): a plain call 10
instructions, a waiting call 116, a read of the state 33 more, a waiting
call run as a nested run from plain code 388.

## Evaluation as waiting functions (step 3)

**Built.** Every function of `evaluate.rs` that takes the work is a
`#[waits]` method of `Reader`.

- **Reading an answer** (`Reader::reply`): the reply the run's state
  holds, or, where it holds none, the question asked (`answer_of`, the
  request the rule awaited before) and waited for in place; the answer is
  added to the state's replies. A refusal of it is the rule's
  (`Wrong::Refused`), which `caught` passes on like a stop.
- **The rules whose step is evaluation alone** (`features::evaluated`,
  `features::weak_head`, `head_answered`) drive their run (`waited`):
  they hand the engine the verb the run waits on (`handed`) and take the
  run up with the reply. Test builds take each pause up twice more from
  copies, to their end or their next wait, and the two must end alike.
- **What a value kept for every rule records it read** (`store.evaluations`,
  `store.heads`): the answers a run reads are a thread's stack, `READS`,
  each run's counted from a floor its state holds, so a mark survives a
  pause. A rule that drives a run keeps the run's reads beside it in its
  frame while it waits. They are not frozen in the run's region: the
  run's root call is the driver's, and the state, which is checked by
  `TypeId`, is `'static`.
- **Plain code calls evaluation** as a nested run (`Work::driven`, by
  `.driven(work)`): where the run would wait, it is dropped and the work
  stops for that answer, so plain code stays on replay. A list cannot
  be handed to a nested run, so the plain callers of `apply` and
  `eliminate` hand a slice (`apply_slice`, `eliminate_slice`).
- **Evaluation calls plain code** through `Reader::plain`: the plain
  level runs on a `Work` made from the run's state; where it stops, the
  run waits for the answer in place and takes the plain level again from
  its start.
- Evaluation's resume points and their records go (`Call::Evaluated`,
  `Opened`, `Stepped`). `evaluate` and `evaluated`, `weak_head` and
  `opened`, `open` and `stepped` are one function each: a level is a
  frame.

**Measured**, checker instructions, two runs each:

| | Test | Release |
|---|---|---|
| `explore/one-store` | 271.80G | 191.95G |
| Step 3 | 331.33G (+21.9%), of which trials 1.11G | 228.41G (+19.0%) |

Verdicts and counts unchanged on the three nets. On the programs net
the engine's counts are the same to the unit (rules run, taken from
memory, rounds, rounds again, answered at once, steps, computations,
computations stopped); 5,312 pauses wait in place, and each is taken up
twice from copies with the same ending. Steps run again rise from 375k
to 2.1M, and steps of a rule taken again from 86.8k to 92.5k: a stop
under a nested run drops the run, so its plain caller is taken again
from a resume point further out than evaluation's own were.

What the +19% (release) is made of, from the counts and the cost of a
call (release):

- **Every call a coroutine:** 155M calls of evaluation begin a
  coroutine (mean 168 bytes reserved), about 106 instructions over a
  plain call each: about 16G, less what the old calls paid for their
  records and their native stack guard.
- **The two boundaries, which last while the conversion does:** 45M
  nested runs from plain code into evaluation, about 300 instructions
  each over a call: about 14G; 8.5M calls from evaluation into plain code,
  each making a `Work`.
- **The rest:** reads of the state (each step, each reply), the lists of
  arguments, and `READS`.

**Against the prototype** (+0.4% release, +0.5% test, against plain code
without records; −2.8% and −2.4% against the checker with records): it
kept a call plain until its first wait (the start form), passed its
`Work` by pointer to every frame, so plain code and coroutines shared one
`Work` and crossed for nothing, and turned replay's records off for the
plain code. This design begins every call as a coroutine, keeps the
records for the plain code, and crosses the boundary by a nested run and
a new `Work`.

**What the executor's own path cost, change by change** (release,
programs net): the frame stack grown by `Vec::resize`, which writes each
byte of each frame reserved, 599G in the test profile, 357G once the
room is reserved without writing; then in release 249.5G → 234.2G with
the stacks' thread-local initialized as a constant, its lookup inline,
one lookup per call handed to `begin` in the `Mark`, and frames sealed
only where they yield; → 229.5G with the state's accessors inline; →
228.4G without the counters of the probe. Inlining `begin` saved
nothing in the bench.

## Conversion as waiting functions (step 4)

**Built.** Every function of `convert.rs` that took the work is a
`#[waits]` method of `Comparing`, and `linear_same` of `arithmetic.rs`
with them.

- **The comparison is a `Copy` value** (`Comparing`): its reader and
  what it does with the facts about levels. A call that reads under
  another reader (under binders, under fields) calls on a copy, so no
  reader is restored by hand.
- **Its needs are a persistent array of the world's `Kept`**
  (`Array<Need>`), handed to every call and given back, extended, by a
  way that holds (`Option<Array<Need>>`); a way that fails is dropped,
  and its pushes with it. The array holds no borrow, so a comparison
  still gives its region back. Its rows are a frozen slice, one longer
  for the comparison under `equalities`.
- **Its resume points go**: `ComparisonCall`, `Under`, the needs a
  record kept (`Handed`, `Record`), `Given::Same`.
- **The rule of conversion waits in place** (`features/conversion.rs`,
  `held`, driven by `waited`). Plain callers compare through
  `Reader::compare`, a nested run, every fact about levels aside.
- **A frame keeps only `Copy` values**, so what is not `Copy` and is
  kept across an `.await` takes another form: the coefficients of
  `linear_same`, `Rational`, are interned in the store (`Coefficient`),
  and its atoms taken by others are a list of pairs that grows, read
  where a sum is made.
- `apply`, `binder_type`, `result` and `eliminate` take slices.
- The macro allows clippy's `type_complexity` on the type of the call
  it writes, which no writer reads.

**Measured.** Verdicts unchanged on the three nets. The engine's counts
are those of step 3, block by block: the counts of each block (rules
run, taken from memory, rounds, rounds again, answered at once, steps,
computations, stopped) compared as multisets over the blocks of two
runs, the only difference a few blocks checked once more in one run
(which programs check a module of the library first varies between
runs, threads or not).

| | Test | Release | Nested runs | Plain levels | Steps run again | Waits in place |
|---|---|---|---|---|---|---|
| Step 3 | 332.86G | 228.41G | 42.4M | 8.15M | 2.08M | 5,312 |
| Step 4 | 360.77G | 245.03G | 42.4M | 10.3M | 5.39M | 18,267 |

Nested runs do not shrink: the callers of the comparison are plain.
Steps run again grow, and the cost with them: a comparison that stops
under a nested run is dropped whole, and its plain caller is taken
again from its own resume point, where before the comparison's own
resume points kept what its parts gave. Plain levels grow by the reads
the comparison makes of plain code (`type_of`, `is_proof`, `row`, a
class, the cells of an array). Both shrink as the callers and the plain
code are converted (step 5). Trials, which test builds run at each wait
in place, cost 4.5G of the test count.

## The large cycle as waiting functions (step 5)

**Built.** `unify.rs`, `reading.rs` and `reading/fractions.rs`,
`equality.rs`, `propositions.rs`, `number_values.rs`, `declared.rs`,
`computation.rs`, `arithmetic.rs` and the level of a sort
(`universes.rs`) are waiting functions, and `World::named` with them.
What each of them called of the others through `Reader::plain` is
awaited; what they call of step 6's files (layouts, properties, cells,
`rep`) still goes through it.

- **What a walk changes across waits is persistent** (The region of a
  run, below): the reading of a hole keeps its state in `FrozenArray`s
  and `FrozenMap`s threaded through its functions, which give it back
  with their results; a polynomial read before an `.await` and used
  after it is owned by the region (`own`).
- **A function that counts steps and waits on nothing takes the run**
  (`sort_level(run, ..)`, `step(run)?`) and stays a plain function: no
  coroutine, no bridge. One with plain callers left is a waiting
  function until they are converted (`World::named`).
- **What a step splits into, or drops, keeps its order without
  removal.** The equations of a unification are a list that only grows:
  a step that splits one pushes the new ones after the others, and one
  dropped is marked (`unify.rs`). A rule's parameters a match binds are
  a list of pairs, the first for a binder its value (`computation.rs`).
- **The last resume point goes** (`Call::Typed`, the type of a value
  found). With it go `Frame`, `Call`, `Handed`, `Record`, `Mark`,
  `Given`, `Recorded` and the frames of `settled`: a plain step that
  stops is taken again from its start, with the reply.
- **A loop whose body waits goes over an array of `Copy` items** too
  (`indices.rs`, `Array`), as `for side in [left, right]` is written.

**Measured.**

| | Test | Release | Nested runs | Plain levels | Steps run again | Waits in place |
|---|---|---|---|---|---|---|
| Step 4 | 360.77G | 245.03G | 42.4M | 10.3M | 5.39M | 18,267 |
| Step 5 | 364.87G | 243.98G | 29.0M | 0.78M | 5.42M | 18,267 |

Verdicts unchanged on the three nets; the engine's counts those of step
3, block by block. Nested runs shrink by a third and plain levels to a
tenth: what the cycle called of itself waits in place. The callers of
the cycle are the features' steps, which are plain until step 7, so the
nested runs left are theirs and those of step 6's files, and a stop
under them is still taken again from the step's start: steps run again
stay where they were.

## Layouts, properties, cells and the features' computations (step 6)

**Built.** `layout.rs`, `features/properties/`, `cells.rs`, `rep.rs`,
`compile_time.rs` and every function of the features that took the
work are waiting functions. What still takes the work is the rules'
steps: the closures a rule hands `settled`, `computed` and `stepped`,
which run its waiting functions as nested runs (`.driven(work)`).
Nothing waiting calls plain code any more, so `Reader::plain` goes, and
with it the plain read of an answer (`Reader::answered`): every answer
is read by a waiting function (`Reader::reply`).

- **A walk's visitor is one `Copy` enum threaded through the walk**
  (`features/properties/canonical.rs`, `Visitor`): what was a trait
  object lent as `&mut dyn Visitor` to a walk that now waits.
- **A recursion's stack of what it is inside** (the `type`s met on the
  way to a field, `layout.rs`, `held_among`) is a list each level copies
  with one more, as the rows of a comparison are: no pop.
- **A walk's stack of readers** keeps each reader as what it reads under
  (`ReadUnder<()>`, which is `'static`), in a `Chain`
  (`holds_inside`).
- **A step that refuses** (`stepped`) runs a waiting function that
  returns a `Refusal` through `driven_refusing`, which says what a stop
  is refused as; `driven` is the same nested run for a `Wrong`.
- **`caught` passes a refusal on** (`Wrong::Refused`), as it passes the
  budget spent and a stop: a refusal of an answer is the rule's, never a
  fault a comparison reads as "no".
- **The work's growing stack goes** (`Work::nested`): no plain code
  recurses any more. A function that only counts steps and has a step
  for its one caller stays plain (`record_laid`).

**Measured.**

| | Test | Release | Nested runs | Steps run again | Waits in place |
|---|---|---|---|---|---|
| Step 5 | 364.87G | 243.98G | 29.0M | 5.42M | 18,267 |
| Step 6 | 375.47G | 249.74G | 16.7M | 5.36M | 18,267 |

Verdicts unchanged on the three nets; the engine's counts those of step
3, block by block. The nested runs left are the rules' steps, one each
time a step runs a computation (step 7). The cost grows by what was a
plain call and is now a coroutine (the walks of properties visit each
part of a type through a waiting call) more than the bridges saved.

## Each rule's steps as waiting calls (step 7)

**Built.** Every step a rule hands a computation is a waiting call,
driven in place by one driver (`waiting.rs`, `driven`); `computed`,
`stepped` and `waited` are it with the faults read three ways. A step
of one call is a closure that makes the call (`move || reader.f(x)`); a
step of more is a `#[waits]` function beside its rule. Nothing runs a
step from its start again, and no computation runs as a nested run:
the rules' retakes (`settled`) and the bridges from plain code into a
run (`driven_refusing`) go.

- **A step is `Fn() -> W + Copy`.** The driver begins the run from it,
  and a step borrows nothing of the rule's frame: what it reads is
  `Copy`, or held by the world. So `TakenApart` and the like are passed
  by value, not by reference.
- **The rows of `known.rs`'s table** are kept in the world
  (`World::known_rows`, interned by their name), where a waiting walk
  can borrow one across its waits. A row is still made where a
  statement of its name is checked, as before.
- **Two steps written several times are one each:**
  `Here::type_written` (a type's sort level, then its value) and
  `Here::formed` (a value is of a form a value takes).
- **Test builds try every pause**: the trial check, which took up
  twice the pauses of the rules that waited in place (`waited`), now
  takes up twice each pause of every run.
- What still takes the work is the words of a fault (`describe.rs`,
  `for_words`), which runs after the rules (step 8).

**Measured.**

| | Test | Release | Nested runs | Steps run again | Waits in place |
|---|---|---|---|---|---|
| Step 6 | 375.47G | 249.74G | 16.7M | 5.36M | 18,267 |
| Step 7 | 379.66G | 241.14G | 0 | 0 | 122,586 |

Verdicts unchanged on the three nets; the engine's counts those of step
3, block by block. The test figure holds 37.38G of trials, against far
fewer at step 6, when only 18,267 pauses were tried: without them it is
342.28G. Release is 8.6G under step 6 and 12.7G over the base
(228.41G): the nested runs are gone, and what is left over the base is
the cost of a call made a coroutine (step 6).

## Replay goes, and `Work` with it (step 8)

**Built.** No plain computation is left. The words of a fault
(`describe.rs`), written once the rules ended, run each type they
compute as a run no rule drives (`waiting.rs`, `for_words`): where it
would wait for an answer, the run is dropped, and the part is written
`?`. So `Work`, its bridge into a run (`Work::driven`, `RunFromPlain`)
and the stop it unwound by (`Wrong::Stopped`) go: a computation that
reads an answer it holds no reply to waits, and nothing else happens
there. The counts of what was taken again (`taken_again`,
`steps_again`, `nested_runs`) go from the measure, with the field of
the run's state that counted them. `waiting.rs` is 400 lines, from
1,044 at the base.

**Measured.**

| | Test | Release | Nested runs | Steps run again | Waits in place |
|---|---|---|---|---|---|
| Base | 332.86G | 228.41G | 42.4M | 2.08M | |
| Step 4 | 360.77G | 245.03G | 42.4M | 5.39M | |
| Step 5 | 364.87G | 243.98G | 29.0M | 5.42M | 18,267 |
| Step 6 | 375.47G | 249.74G | 16.7M | 5.36M | 18,267 |
| Step 7 | 379.66G | 241.14G | 0 | 0 | 122,586 |
| Step 8 | 378.75G | 240.78G | 0 | 0 | 122,586 |

Verdicts unchanged on the three nets; the engine's counts those of
step 3, block by block. The test figure holds 37.35G of trials (every
pause taken up twice more); without them it is 341.40G. Release is
12.4G (5.4%) over the base: the cost of every waiting function made a
coroutine, against replay's records and retakes, which are gone.

## The cost of a call, part by part

**Measured** where the cost of the coroutines goes, release, programs
net, 6 threads: 223M waiting calls, 99.36% of them ending at once; the
call's own path about 148 instructions in place (92 on entry, 56 on
exit), about 33G; lists and owned values about 20G; the thread-local
lookup about 540M times at about 15 instructions, about 8G, because a
`Run` carried no address and every call, list, owned value and read of
the state looked the stacks up again.

Each change below removes one of those costs at its cause. Checker
instructions, release, programs net, one run each; verdicts and the
engine's counts unchanged at each.

| Change | Release |
|---|---|
| Base (step 8) | 240.76G |
| `Run` carries the address of the thread's stacks | 231.50G |
| One stack for lists and owned values, one mark | 225.00G |
| `Owned<T>` written typed on the stack | 223.39G |
| `here` reads the stack pointer | 222.22G |

- **`Run` carries the address.** The thread's stacks and its state are
  one thread-local, looked up once by the driver (`drive`, `take_up`)
  and handed to every call in its `Run`. A list's `len` and `get` take
  the run, as its other operations did, and a loop over a list keeps
  the address in its `Items`. −9.3G, about the 8G the lookups were
  measured at.
- **One stack, one mark; `Owned<T>` typed on the stack.** Those two
  changes made the lists and the owned values of a run one stack with
  one mark. Both are gone with the conversion to the region (The region
  of a run, below), whose mark is one word.
- **`here` reads the stack pointer** from its register
  (`luminus_structures::here`, one for the executor and the growing
  stacks), where it took the address of a local through `black_box`,
  which wrote it to the stack and read it back. Under Miri, which runs
  no assembly, it is still the address of a local. −1.2G.

In all, 18.5G less, about 83 instructions for each of the 223M calls.

**The state's type, not built.** `Run::state::<S>` checks at run time
that the run's state is an `S` (`TypeId`), and that it is not lent.
Checking the type when the program is compiled needs the state's type
in the type of the run, `Run<'run, 'frame, S>`, and that changes what a
writer writes:

- Every `#[waits]` function's plain function takes `Entry<'run, 'call,
  S, L>`, and its coroutine resumes with `Run<'run, '_, S>`. The macro
  cannot make the function generic over `S`: a body that calls a plain
  helper taking the checker's `Run` fixes `S`, and a generic parameter
  cannot be fixed. So the macro must be told `S`: by a path every crate
  defines (`crate::RunState`), or by the attribute (`#[waits(state =
  S)]`), which the executor's tests need, as they drive runs of several
  states.
- The 11 plain helpers of the checker that name `Run<'_, '_>` (`step`,
  `charge`, `read_mark`, ...) name it through an alias of the crate,
  `type Run<'run, 'frame> = luminus_rules::Run<'run, 'frame,
  Computing>`, so their text stays and their imports change.
- `Waitable<'run>` becomes `Waitable<'run, S>`; a request of the engine
  is `Waitable` for every `S`. `drive` takes a call of its `S`.
- A run nested in another, of another state, must not be reached by a
  `Run` of the outer one: `Run` is then `!HoldsNoRegion`, so no call
  handed to `drive` holds one.
- The loan flag stays: a closure lent the state holds `run`, and could
  ask for the state again.

What it would save is the comparison of the type, a few instructions of
each read of the state; the lookup of the state's thread-local, which
was most of the read, went with the first change.

## The region of a run

**Built** on `explore/run-region-all`. Between two `.await`s a waiting
function is ordinary Rust; across one its frame keeps only `Copy` and
`Shareable` data, and what it keeps that is not `Copy` is frozen in the
region of its run, reached through `self` (`InRun`, which the
checker's `Reader`, `Here`, `Walk`, `Unifying` and `Comparing`
implement). No writer names `run`, a list of the run or an owned value:
those types are gone.

- **What a writer writes.** `self.freeze(&items) -> &'run [T]`,
  `keep(value) -> &'run T`, `own(value) -> &'run T` for a value that is
  not `Copy` (moved in whole, dropped with its room; `'static`, so its
  drop reads nothing of the region), `with(slice, item)` and
  `freeze_each(items)`. What a walk changes across many waits is a
  persistent structure in the region (`runs/frozen.rs`): `FrozenArray`
  (pushed; O(1) amortized whatever else is frozen between, as the
  `Kept`'s `Array`: each array has room of its own and a count of what
  is written in it, so a push writes in place where the array is the
  longest of its line, and copies otherwise), `FrozenList` and
  `FrozenMap` (the hash array mapped trie of `luminus_structures::Trie`,
  which the world's `Dictionary` is too, generic over where its nodes
  live; O(log32 n) a read or a change), and `Chain` (a persistent stack, O(1) a push or a pop). The
  run's state is read through the region, which holds the thread's
  address: no thread-local is looked up.
- **The lifetime.** `'run` is fresh for each run (`for<'run>` in
  `drive`), so nothing frozen leaves the run, is stored past it, or is
  named with a lifetime of the writer's.
- **The give-back.** Where a waiting call ends, in place or as a frame,
  and its result holds no borrow, the region goes back to where it stood
  when the call began: its chunks kept for what is frozen next, the
  values it owned since dropped. The types decide it
  (`runs/gives_back.rs`): `HoldsNoBorrow` is an auto trait, private to
  the executor and `unsafe`, whose only impls refuse `&T` and `&mut T`,
  read by `min_specialization` (`rustc_specialization_trait`). Whether a
  type holds a borrow follows its parts and never its lifetimes, so the
  specialization cannot change after lifetimes are erased. A result of
  `'static` data (a `Value`, a `Vec<Value>`, a `Result` of them) gives
  back; one with a reference (a `Reader`, a frozen slice, a persistent
  structure) keeps what was frozen until the call around it that gives
  back ends.
  - **Why it is sound.** A frame holds only `Copy` and `Shareable` data,
    so no `&mut` of its caller and no cell; the run's state is
    `'static`; what rules share is typed outside the run; a nested run
    freezes in its own region (`HoldsNoRegion`). So a callee's result is
    the one way out of what it froze. What its caller holds was frozen
    before the mark. An append in place to a caller's slice (`with`)
    writes above the mark, into room given back with the callee; the
    caller's slice does not reach it. A `FrozenArray`'s count, below
    the mark, only grows, so a version given back makes its line copy
    on the next push. The values owned are given back by the mark each
    was frozen at.
  - **Pauses and trials.** A paused run's chunks and owned values move
    into the `Kept`; each copy taken up freezes into a region of its own,
    and every frame it holds gives back to the start of that region
    (`give_back_to_start`): only that frame and those above it froze
    there since the copy was taken up. Two copies that push to one
    `FrozenArray` in the `Kept`: the second copies.
  - **The mark** is one word, the chunks above 32 bits and the top of
    the last below, so giving back where nothing was owned past it is
    one comparison and a store. Chunks given back are reused only at
    the size wanted, so a small run never holds, nor moves into a
    `Kept`, a chunk a large one grew.
- **Checked by.** The executor's tests (`tests/waits.rs`: a call gives
  back in place and across pauses, every owned value dropped once, the
  copies of a paused run each pushing to their array); Miri, Stacked
  Borrows and Tree Borrows, on them; the refused programs (What the
  types force); the three nets with the trial check and the oracle's
  second numbering.

**Measured**, release, programs net, one run each:

| | Checker instructions | Peak per block (max / p99 / median) | Into `Kept` at pauses (used) |
|---|---|---|---|
| `2decafba` (lists and owned values) | 222.16G | | |
| Prototype (`e1b63cc5`, bridges) | 222.46G | 16.8 MB / 32 KB / 256 B | 38.4 MB (13.5 MB) |
| Region, give-back off | 220.69G | 33.6 MB / 128 KB / 1 KB | |
| Region, give-back | 220.22G | 4.19 MB / 32 KB / 896 B | 37.2 MB (22.3 MB) |

- The peak per block is the most bytes of chunks the regions of the
  block's runs and the `Kept`s of their pauses held at once. The
  prototype's figures leave out its lists and owned values, which were
  on a stack of their own; here everything is in the region.
- Per part of a run (opened or taken up, to its end or pause): the most
  bytes of chunks one held is 4.19 MB, p99 896 B, p99.9 3.5 KB, median
  none (most parts freeze nothing). The largest is
  `tests/literals/lists.lus`'s `length([0; 100000])`, where 100,000
  calls are in progress at once, about 32 bytes frozen each: what the
  calls in progress hold, which the frame stack holds as much of.
- The bytes frozen in all are 1.16 GB over the net (0.22 GB in the
  prototype), since what lists held is frozen now; the give-back frees
  them as the calls end. The most one part froze in all is 15.6 MB.
- The give-back costs no instructions: with it the region stays in the
  chunks the cache holds, and its fast path is a comparison of words.
- One trie, two places for its nodes. The walk of `Dictionary` and of
  `FrozenMap` is `luminus_structures::Trie`; each declares its node
  (`KeptNode`, `FrozenNode`) and says how its slices are made. Release,
  instructions of 50,000 inserts, 1,000,000 reads, and 20,000 maps of 8
  keys built and read, before and after:

  | | inserts | reads | small maps |
  |---|---|---|---|
  | `Dictionary` | 322.5M, 323.2M | 150.4M, 150.4M | 108.2M, 110.9M |
  | `FrozenMap` | 149.6M, 149.2M | 107.8M, 107.8M | 59.0M, 49.5M |

  A node read by value cost `Dictionary` two instructions at each level
  (7% of a read); read by reference it costs none. The programs net is
  220.11G after, against 220.18G before, with the engine counts equal.
- What the world holds until the block ends that a run could hold,
  measured on the programs net in release, per block (max / p99 /
  median), with the region's peak beside:

  | | max | p99 | median |
  |---|---|---|---|
  | Region peak (`most_region_held`) | 4.19 MB | 32 KB | 896 B |
  | Coefficients interned in the store, as it was | 100,002 distinct, about 7.5 MB | 4 distinct, about 300 B | none |
  | Needs of comparisons, arrays of the world's `Kept` | 68 KB | 9.8 KB | 160 B |
  | All arrays of the world's `Kept`, for scale | 16.7 MB | 721 KB | 7.8 KB |

  The coefficients were one block's: `length([0; 100000])` makes a
  distinct constant for each step. A coefficient is now a `Copy` value in
  the form while its numerator and denominator fit 32 bits, and the
  rational frozen in the region past them, so the store keeps none.
  Instructions are 220.27G (220.11G before), the engine counts as they
  were, and that block's region peak is 8.39 MB where it was 4.19 MB and
  7.5 MB of the store: the form's atoms are 24 bytes each where they were
  8, and a chunk of the region doubles. The needs are not changed: a
  block holds 160 B of them at the median and 10 KB at p99, a
  fiftieth of what its arrays of the `Kept` hold at p99.

**The budget.** The most waiting calls one rule's computations began is
6,700,100 on the net (6,900,103 in the prototype), past 2^22
(4,194,304): the bound stays 2^23.

## How it fits the engine

What the engine is today (read from `luminus_machine`, `luminus_rules`):

- **A rule's frame.** A rule is one coroutine.
  - Its awaited helpers are locals inline in it.
  - Its frame sits in a table of its own coroutine type: `listing.rs`,
    `Frames = (Slots<R>, ...)`. That frame is `Copy` and `Unpin`.
- **A task.** A task is a `Vec<Frame>`, one per question it asked.
- **A trial.** A trial copies frames as bytes (`rules.copy`), lazily
  per task (`trail.rs`). No rule of the checker opens a trial today.

The design changes none of this in its first steps (**built**):

- **A run is part of its rule's task.** It is driven inside one step of
  the rule (`waiting::waited`, a `#[rule]` today), on the thread's stacks.
- **While it waits, it is a few handles in the rule's frame**: the
  `Kept` arrays of its frames and lists, its state, and the array of
  the answers it read. The frame stays `Copy` and `Unpin`, and the
  engine's tables, tasks and trials see an ordinary rule.
- **A verb from deep in a computation** goes up through the frames to
  the driver, which yields it from the rule. Today that is an ask; a
  tell is the same.
- **One meaning of `.await`.** `.await` means the same in a rule and in a
  computation (one mechanism).
  - Today a rule's own `.await` nests its helper inline. That stays
    correct.
  - A rule's body becomes a `#[waits]` body run on the frame stack. Each
    rule's slot then holds only the handles of its run, of one type for
    every rule.
  - That last step is optional. It simplifies the listing's tables to
    one, and is not needed for anything else (**argued**).

**Threads** (`waiting-and-threads.md`, on `explore/resumable-proofs`):

- **Frames move by copy.** A stolen task's frames move by copy, and
  computation frames are `Copy` handles. That is what this design gives.
  A thief restores the saved bytes on its own stacks.
  - **Argued:** that needs offsets counted from the run's floor (above).
  - The saved arrays never grow, so they need no copy before growth
    under the per-worker `Kept`.
- **Stealing takes whole tasks.** A thief takes a whole question task or
  a whole block, never a frame of a running computation. A running
  computation owns the top of one thread's stacks until it ends or waits.
- **This design replaces the doc's §2 choice.** That section chose
  candidate B: a plain function that stops and keeps resume-point
  frames, taken up innermost first. The measurements here answer it:
  - **The trampoline.** The doc rejected coroutines for the cost of a
    call through a trampoline. That cost is measured above (+10.4% when
    every call goes through the driver). The design does not pay it: a
    call is resumed at once, in place, and a call that ends in its plain
    part pushes nothing.
  - **Replay's cost.** B keeps replay's records and its retakes of a
    level. Those are measured above at 5–6% of the checker. The design
    removes them.
  - The doc should be brought in line when this lands.

## Holes

A hole is a cell the engine names by the outermost question and a place
(`names.rs`). The place advances at each hole made (`task.rs`).

- **Replay made holes unsafe.** A level taken again makes a second hole
  at a new place and orphans the first. The scratchpad planned a token
  so that a retried level could not make or fill a hole
  (`kernel-on-machine/README.md`). The checker makes no hole today; the
  elaborator will.
- **Waiting in place makes them safe.** Nothing is taken again: a
  computation's statements run once, and a hole made inside one is made
  once, at one place. A fill is a tell, equal fills are no-ops, and a
  fill runs once too. The token is not needed. **Argued**, from the
  engine's rules for holes, and from the prototype, where no run is
  taken again once it waits.
- **Trials stay safe too.** Both copies of a paused run go on in their
  own trial spaces, and holes made in a trial are dropped with the
  space (`trail.rs`).

## Several questions in flight

The writer writes sequential `.await`s. `join!(a, b, ...)` over waiting
calls is the one explicit way to have several calls in flight. It is
normal Rust, and nothing in it is implicit.

- **Its arguments are calls built before any of them runs.** A
  waiting call is a value until it is run (the macro section), and
  Rust evaluates the arguments first. So no argument can use another's
  result: Rust forbids it, and the macro need not check.
- **It answers in the order of its arguments.** So does its first
  refusal: the refusal of the earliest refused argument, whatever
  ended first.
- **It is the surface of `Asks`** (`waiting-and-threads.md` §1, on
  `explore/resumable-proofs`). Writing `join!` is the writer's claim that
  every call runs whatever the others answer.
  - Its effects are intended: every call's asks are made, and the asked
    rules' tells with them.
  - Machine.v's derived form for `Asks` covers it. Each question is a
    check on a fresh hole, read in order. The search in
    `proof/search/asks.ml` ran the primitive and the derived form in
    every order, and they end alike.
  - A call in `join!` that runs a computation, not a single ask, is a
    longer wrapper program in that derived form. A rule in Machine.v is
    any `prog` (**argued**).
  - Asking at once can answer a program that asking in turn leaves
    stuck (Machine.v). So `join!` is not a faster spelling of the
    sequential `.await`s. It is a different program, chosen by name.
- **How it runs.**
  - The macro turns `join!(a, b)` into one waiting call. Its executor
    runs each argument as a run of its own: its own segment of frames
    and lists, saved to `Kept` when it waits, as a rule's run is.
  - **On one thread**, the arguments run in turn. Each runs until it
    ends or waits. The questions of those that wait go to the engine
    together, and each run is taken up when its answer comes. The
    segments are apart, so taking up one does not depend on where the
    others stopped.
  - **With threads**, each argument is a task beside the asker, as
    `Asks` places them, and can be stolen.
  - **Argued; not built.**
- **No `select!`, ever.** An answer must not depend on which call ended
  first.
- **No inference of independence by the macro.** A macro sees only
  tokens, so it would guess:
  - it cannot see a dependence through `&mut`, through `self`, or
    through a fact one rule tells and another reads;
  - an inference would change what a program means;
  - a refactor could change it silently.

**When to build it: after blocks run on a pool, and only on a measured
gain.** That is my recommendation.

- **On one thread, `join!` gains nothing.** Every asked rule runs
  anyway, on the same thread.
- **With threads, little.** The threads round measured that
  parallelism inside a block gains nothing up to 8 cores. Parallelism
  between blocks needs nothing from the writer.
- **No rule of the checker needs a program answered that asking in
  turn leaves stuck.**
- **Building it with the conversion** would add sub-runs to the
  executor, with no user and no measured gain. The conversion does not
  need them.
- **Once blocks run on a pool,** a probe can count what `join!` would
  overlap on the nets, and the decision rests on that number.

## The model

`scratchpad/proof/Machine.v` (the same on this branch,
`explore/resumable-proofs` and `explore/asks`):

- A rule is a `prog` of verbs (`Ret`, `Ask`, `Tell`, `Check`, `Put`,
  `Attempt`), with its continuations as opaque functions. A trial saves
  whole tasks.
- A computation that waits in place is part of its rule's continuation.
  Every wait and every effect in it is a verb that its rule yields.
- **So Machine.v does not change (argued).** A longer computation is a
  larger continuation. The theorems on runs ending alike (`Closing.v`)
  and on the memory (`Memory.v`) stand as they are.
- **What the Rust side must keep.** The engine's crate lists one
  assumption the model does not prove: a rule is a deterministic
  function of its question and its replies. It now covers the
  computations a rule runs, since they are part of it. The trial check
  tests it in every test build (**built**).
- **What the model does not cover.**
  - The cost of copying frames, and a frame's size.


## What the writer touches

| What | Kind | How |
|---|---|---|
| Marking a function `#[answers]` or `#[waits]` | Forced by the types | A rule is registered with `language.rule(f)`, which takes only the engine-facing type `#[answers]` makes. A `.await` in an unmarked function is refused by rustc (E0728), whose text speaks of `async`: a gap, the one message that does not name the remedy. |
| `.await` on every call that may wait | Forced by the types | A waiting function gives a `Call<..>`, not its result: "expected `u32`, found `Call<_>`". Dropping it: "unused `Call` that must be used … a waiting call runs only where it is awaited" (**built**). |
| `ask(question).await`, the other verbs | Forced by the types | They are `Waitable` like a call; the same two errors (**built**). |
| The body of a waiting function | As written | One coroutine; rustc checks its borrows (**built**). |
| Where a frame lives, waiting in place, copying for trials | Invisible | The executor (**built**); stealing is the engine's. |
| A borrow of a caller's local across a call that may wait | Forced by the types | E0621 "lifetime `'run` required" at the frame's `.await`, or E0597 "borrowed for `'run`" at the borrow (**built**). |
| A list across an `.await` | Forced by the types | E0277 on `Copy`, naming the value and the `.await`, required by `Frame` in `begin` (**built**); the remedy is to freeze it, which the doc of `Frame` names. |
| Freeing what a call froze | Invisible | Given back where a call whose result holds no borrow ends, else with the call around it that does, or the run (**built**). |
| A loop whose body awaits | Invisible over a range, a slice or an array | `loop_over` (**built**). Other iterators: forced, "a loop whose body waits goes over a range, a slice or `indices`". |
| A closure that awaits | Forced | "a closure cannot wait: it runs as plain code" (**built**). |
| Counting steps for the budget (`step(run)?`) | A choice, kept | The writer places a step in each level, as before. **Argued**: the macro could count one at the start of each waiting function; no answer depends on the budget, so only where a run stops at the bound would move. |
| A memo of a computation's result (`store.evaluations`) | A choice, kept | What to keep is the algorithm's design, not a discipline. Its correctness is forced by its reads: a kept value is read with `reread`, which reads its answers again. |
| Several questions in flight | A choice, by name | Sequential `.await`s, or `join!`, which is a different program. Not built; nothing infers it. |
| Plain callers of waiting functions | Invisible, while the conversion lasts | `.driven(work)` runs a waiting call from plain code as a nested run (**built**); evaluation runs plain code with `Reader::plain`. None remains once everything is converted. |

## The order of the conversion

Each step lands whole and passing, with the verdicts of the three nets
unchanged and the trial check on. It needs no later step. While a path
was plain, a stop on it fell back to replay; after step 8 no path is.

1. **The executor** (frame stack, `begin`, the driver, saving and taking
   up) in `luminus_rules`, with run-relative offsets, and **the macros**
   `#[waits]` and `#[answers]` in `luminus_rule`, on `syn`; `#[rule]` is
   an alias of `#[answers]`. **Built.**
2. **The run's region** (first lists of the run, then the region), the
   call as a function pointer, the lifetime of the call. **Built.**
3. **`evaluate.rs`** in `#[waits]`, the run's state, and the rules whose
   step is evaluation alone waiting in place (`waited`). **Built.**
4. **`convert.rs`** (prototyped), and the rule of conversion waits in
   place.
5. **`unify.rs` and `reading.rs`.** Most stops of the comparison are in
   comparisons they call from plain code (51% and 43%). Converted, those
   stops wait in place.
   Then the rest of the large cycle of calls: `equality.rs`,
   `propositions.rs`, `number_values.rs`, `declared.rs`,
   `computation.rs`, `universes.rs`, `arithmetic.rs`. `linear_same` holds
   a `Vec` across its comparisons, which is frozen. Each one
   converted removes a plain re-entry from the cycle: of the 45M nested
   runs of step 3, `propositions.rs` makes 9M, `features/properties`
   11M, `computation.rs` and `equality.rs` 6M.
6. `layout.rs` and `features/properties/` (layouts: 15,461 of the
   stops), then the computations of the other features, and `cells.rs`,
   `rep.rs`, `compile_time.rs`.
7. **Each rule's steps** become `.await`s of their computations in a
   `#[waits]` or `#[answers]` body, in place of `settled`, `computed` and
   `stepped`. Once a rule's steps hold no plain computation, its stops
   never retake.
8. **Replay goes**: `settled`, the records, `Call`, `ComparisonCall`,
   `Recorded`, `Given`, `Mark`, `taken_again_whole`, and the records'
   switch. `Work` goes, and the run's state stays. **Built.**
9. **`GrowingStack` and `deeper`** go from the computations, which hold
   no plain recursion any more.
10. Optional: **rules' bodies on the frame stack.** Every rule's slot
    holds only its run's handles, and the listing's tables become one.
    Measured first, landed only if it is no slower.

## Risks, and what stays open

- **The cost of a call.** A waiting call that ends at once cost about
  106 instructions over a plain call (**measured** at step 3), and about
  83 fewer on average since (the cost of a call, part by part). Its
  parts now: the mark, read in a register, the reserve, the native stack
  check, the run in place, and one comparison to free what it made. Whether calls
  that end at once can be made cheaper with rustc still checking every
  borrow (by the executor, or by rustc inlining a coroutine begun and
  resumed at once) stays open.
- **Native stack.** Nothing plain re-enters a run, so native use is
  bounded by `begin`'s floor. The computations' `GrowingStack` and
  `deeper` stay until step 9.
- **Error messages.** Two errors name the cause but not the remedy: a
  `Vec` across an `.await`, and an `.await` in an unmarked function. A
  call storing its own list through a `&mut` its caller lent is refused
  for the `&mut`, not for the list.
- **The threads doc's §2** must be brought in line.
- **Not measured:**
  - rules' bodies on the frame stack;
  - copying with several workers.

## Decisions taken after the design

- **The macros are written with `syn`, `quote` and `proc-macro2`.** The
  body is a syntax tree to rewrite; done on raw tokens it would be
  fragile, and the macro is the base every rule and computation is
  written on. Errors point at the writer's code, with spans. The three
  run only at compile time. The root `CLAUDE.md` settles them for
  macros. `#[rule]` moved to the same base as `#[answers]`. `syn` 3 is
  the stable major.
- **Every waiting function is one coroutine** (decided by the user in
  step 3). A form that ran a call as plain code up to its first wait
  had to decide, from tokens, which borrows a split would cut, and could
  refuse a body rustc accepts or need a fallback that guessed. The macro
  gives rustc exactly the program the writer wrote. It lost 991 of its
  2,150 lines.
- **A run's state is the driver's, one `Copy` value**, since `Run` is
  `Copy` and the same for every call, and cannot carry the checker's
  replies, budget and reads.

## What is true now

- Every computation of the checker is a waiting function, one
  coroutine for each, on the frame stack of its thread. A rule runs one
  through its driver (`driven`), which hands the engine the verb a run
  waits on and takes the run up with the reply. Nothing is taken again
  and nothing runs as a nested run.
- What a frame keeps across a wait is `Copy`: a value, a reference
  that outlives the run, or data frozen in the run's region. The types
  refuse anything else, and rustc's borrow checker is the only one. A
  call whose result holds no borrow gives back what it froze.
- Test builds take every pause up twice from copies, which must end
  alike.
- The one computation no rule drives is the words of a fault
  (`for_words`), which writes `?` where its run would wait.
- Release is 220.22G on the programs net (The region of a run), under
  the 228.41G of the base with replay. Steps 9
  (`GrowingStack` and `deeper` out of the computations) and 10 (rules'
  bodies on the frame stack) are not built.
