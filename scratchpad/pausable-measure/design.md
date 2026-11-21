# Computations as coroutines: the design

This is the design of the conversion of the checker's computations
into coroutines that wait in place. It is written for the user, who
decides. Every claim says what it rests on:

- **measured**: on the programs net, the numbers are in `results/`;
- **prototyped**: code on this branch that runs the net with the
  verdicts unchanged;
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

- **Every computation is a coroutine.** Every `.await` pushes the
  callee's frame, and the caller resumes it at once.
- **The start form.** A call runs as plain code until it reaches a call
  that may wait.
- **Frames are `Copy`.** They live on a frame stack and a value stack.
- **A question waits in place.** Nothing is taken again.
- **Levels are not merged.**

The evidence, all **measured**: checker instructions on the programs
net, in the test profile and in release.

| | Test | Release |
|---|---|---|
| Today (plain, with replay's records) | 268.96G | 189.03G |
| Plain, no records | 261.18G | 182.99G |
| Evaluation in the final form | 262.51G | 183.72G |
| Evaluation and conversion in the final form (`results/convert.txt`) | 263.27G against 261.47G plain without records, re-measured | 181.16G against 182.98G |

- **Against plain code without records:** evaluation costs +0.5% (test)
  and +0.4% (release). Evaluation and conversion together, the two
  largest parts of the computations, cost +0.7% (test) and −1.0%
  (release). The cost of a computation that never waits is that of plain
  code within a percent.
- **Against today's checker:** −2.4% and −2.8%. Replay's records cost
  more than the coroutines do.
- **Every call through a driver (a trampoline):** costs 3 points more
  than resuming at once.
- **Merging levels:** saves nothing once records are off and the start
  form is in (−0.06%).
- **Copy frames:** cost less than holding `Vec`s (−1.3%).
- **Trials:** each of the 2,426 pauses on the net was taken up three
  times from one saved copy; all ended alike.

## The two kinds of function

A writer keeps one distinction. A function either answers a question
the engine asks, or it may wait for answers.

- **`#[answers]`** marks the function that answers a question. It is
  registered as that question's rule (`language.rule(...)`). Its first
  parameter is the question, and it gives the question's answer or a
  refusal. Today this is `#[rule]` on functions such as
  `layout::laid_out`.
- **`#[waits]`** marks every other function that may wait. These are
  computations (`evaluate.rs`, `convert.rs`, ...) and the helpers rules
  share (`settled`, `answer_of`, `tell`). Today some of these are plain
  functions that stop and are taken again, and some are `#[rule]`. The
  user found that confusing: `#[rule]` today also marks functions that
  answer nothing.

An `#[answers]` function is a `#[waits]` function that the language
registers. The macro is one macro. The two names say what the function
is for. **Forced by the types** (argued): `.await` outside either marker
is refused by rustc. A call to a waiting function whose value is not
awaited is a warning: its type is `#[must_use]`, with the text "a
waiting call runs only where it is awaited". The project's lints make
warnings errors.

## The macro

One function's tokens in, one function out, as `luminus_rule` does
today (`rule`, `awaits`, `receiver`). **Argued**, from the hand-written
expansions **prototyped** in `forms_start.py` (21 functions) and from
conversion (`convert.rs`, see its section).

### What a waiting function becomes

`#[waits] fn f(PARAMETERS) -> R { BODY }` becomes:

```rust
fn f(PARAMETERS) -> Call<impl FnOnce(Run<'run>) -> Start<R> + Copy> {
    Call(move |run| { START FORM OF BODY })
}
```

- **A call is a value.** `f(args)` captures the arguments and runs
  nothing. `.await` runs it.
- **`Call<F>` implements `Waitable`.** Its method is
  `fn start(self, run: Run) -> Start<R>`. `ask(question)`, the engine's
  other verbs, and a list operation that may wait are `Waitable` too.
- **One meaning of `.await`.** Inside a waiting function,
  `EXPRESSION.await` is `wait!(run, (EXPRESSION).start(run))`, whatever
  the expression is. It means: start it; where it is done, go on with
  its value; where it waits, yield, and read its value when resumed.
- **`Run<'run>`** is the run's context. It is a parameter the macro adds
  (**invisible**), as `#[rule]` adds `world` today.
  - It carries the replies, the step budget, the reads a kept value
    records, the frame stack and the value stack.
  - It replaces `work: &mut Work`, which every computation passes
    today.
  - Writers use it only for `run.step()?` and for `Values`.

### The start form

The rule is **prototyped** by hand in `forms_start.py`. The macro
applies it to the body's token trees.

1. **The plain part.** Statements are written as they are until the
   first statement that holds an `.await`, outside nested closures and
   items. In it:
   - `?` becomes `done_try!(..)`;
   - `return E` becomes `return Start::Done(E)`;
   - the tail `E` becomes `Start::Done(E)`.

   The operand of `?` is found as the operand of `.await` is found today
   (`receiver`). Closures and nested items are skipped: their `?` and
   `return` are theirs.
2. **Branches.** Where that statement is a `match`, an `if`, an
   `if let`, a `let .. else` or a block:
   - each branch with no `.await` stays plain;
   - each branch with one becomes
     `return begin(run, move || COROUTINE)`. COROUTINE is that branch,
     with its value bound as the statement binds it, then every
     statement after the branching one.

   The rest of the function is copied into each such coroutine: code
   size grows by one copy of the rest per waiting branch.
3. **Loops.**
   - A loop whose body awaits goes whole into the coroutine, with what
     follows it.
   - A `for` over an iterator first takes its first item in plain code.
     Where there is none, the plain part goes on.
   - **Prototyped:** `fields_and_proofs` and `eliminate` skip their
     coroutine where the list is empty.
4. **Tail awaits.**
   - `return E.await`, a tail `E.await`, and a tail `Ok(E.await?)`
     forward the callee's start with no frame.
   - A forward whose callee would keep a borrow of the caller's local
     does not compile: the callee's frame must live for `'run` (below).
     So forwarding is always safe, and the macro forwards every tail
     await.
   - **Measured:** forwarding is what makes merging levels useless.
5. **The fallback.** Any shape the macro does not take apart makes the
   whole body one coroutine, `begin(run, move || COROUTINE)`. That is
   always correct; it only costs the frame.
   - **The start form never refuses a shape.** It is an optimization,
     not a rule the writer obeys (**invisible**).
   - Labels that cross the split, `break` with a value out of a split
     loop, and macros whose output holds `.await` fall back. This list
     only shrinks.
   - Conversion added two (**prototyped**).
     - A call whose result is changed after it (`Ok(caught(x)?..)`,
       `.map(Some)`) cannot forward; it keeps a small frame.
     - A loop that awaits makes the coroutine from the loop on. That
       covers `compared` over its stages, `all_hold` over parts, and the
       arms of `takes_same`.
6. **Inside a coroutine,** `.await` is `wait!` on the callee's start. A
   callee that ends in its plain part costs a call and a match, with no
   frame.
7. **`begin`** reserves the coroutine's frame on the frame stack. It
   makes and runs the coroutine at once, in place, in a native frame of
   its own (`begin_made`). It writes the coroutine into its frame only
   where it yields.
   - **Prototyped and measured:** native frame of `evaluate_start` 0.7
     KB, against 2.9 KB when inlined.
   - A depth bound, and the thread's native stack floor, make a callee
     wait for the driver in place of running at once. So native stack
     use is bounded whatever the recursion.

### What the types force

- **No borrow of a caller's local crosses a push.** **Prototyped:** a
  small file with this signature, compiled with the branch's toolchain.
  - `Run<'run>` has the run's lifetime.
  - `begin` takes coroutines `C: 'run`.
  - A coroutine that holds a reference to a local of the plain part, or
    of the caller, is refused (E0597): "`local` does not live long
    enough … argument requires that `local` is borrowed for `'run`".
  - References into the world (`'w`, which outlives the run) pass.
  - The raw `Slice` of the prototype has no place: there are no raw
    pointers in frames.
- **No owner crosses an `.await`.** `begin` requires `C: Frame`, a trait
  implemented for every `Copy` type. **Prototyped:** a `Vec` held across
  a yield is refused (E0277). The message names:
  - the value's type (`Vec<u32>`);
  - the variable;
  - the yield, which the macro places on the writer's `.await` by
    giving the generated `yield` the `.await` token's span;
  - the bound `Frame` in `begin`.

  It does not name `Values`. rustc reports the underlying `Copy`, and a
  `#[diagnostic::on_unimplemented]` on a blanket trait is not shown. The
  doc of `Frame`, shown where the bound is, says it. This is the one
  error that names the cause but not the remedy.
- **A borrow used only in a call's plain part is allowed.** The
  comparison passes slices of its caller's locals on tail forwards
  (`spines_same` and `proofs_matched` into `eliminations_same`). The
  callee reads them before it begins a frame.
  - That is sound, and the types allow it: no frame keeps the borrow.
  - A callee whose frame would keep it is refused by `C: 'run`.
  - The prototype's raw slices did not check this; with `Run<'run>`,
    the compiler does.
- **A list returned to the caller.** `binders_same` gives back its
  variables. A list cannot outlive the frame that made it: `Values`
  carries that frame's lifetime, so returning one is refused (E0515), as
  returning a reference to a local is (**forced by the types**, argued).
  - The callee writes into a list its caller made and passes down. The
    prototype instead marks the value stack before the call and frees
    after.
- **Lists across an `.await` are `Values<T>`.** One type: a handle,
  `Copy`, of a list on the value stack.
  - Its API is a `Vec`'s for what computations do: `Values::new()`,
    `.push(run, v)`, `.get(run, i)`, `.len()`, `.read(run) -> &[T]`, and
    `Values::of(run, slice)`.
  - It is freed when the frame that made it ends. The executor does
    this from the frame's mark: **invisible**, not a call the writer
    makes. The prototype frees by hand (`pausable::free`); the design
    does not.
  - A `&[T]` read from it lives only between two `.await`s, which the
    borrow checker forces, since a borrow of the run is not `'run`.
  - **Measured:** with `Values` in place of `Vec`, evaluation got 1.3%
    cheaper.
- **Iterators across an `.await`.** `Range` and slice iterators are not
  `Copy`.
  - The macro rewrites `for P in E` whose body awaits into an index
    loop, where `E` is a `Range`, a `Values` or a `Terms` (the shapes
    with a length and an index). That is **invisible**.
  - Other iterators held across an `.await` are refused by `Frame`, with
    the iterator's type named.
  - **Prototyped:** the one holdout the `Copy` bound found in evaluation
    was such a loop.

## The other half: conversion, measured

Conversion (`convert.rs`) is the part that stops most. 90,805 of the
122,586 stops on the net are its read of a one-value property; layout
holds 15,461. It is also the largest share of the calls outside
evaluation. All of it was brought into the same form (**prototyped**,
`49e7ad17`):

- every function of its cycle of calls is in start form;
- every frame goes through `begin_made`, so the compiler proves it
  `Copy`;
- the conversion rule (`features/conversion.rs`) drives its frames and
  waits in place.

**Measured** (`results/convert.txt`; verdicts and counts unchanged on
all 29,012 blocks):

| | Test | Release |
|---|---|---|
| Plain, no records | 261.47G | 182.98G |
| Evaluation in the final form | 263.08G (+0.6%) | 183.77G (+0.4%) |
| Evaluation and conversion | 263.27G (+0.7%) | 181.16G (−1.0%) |

- **The comparison's own share** is +0.1% (test) and −1.4% (release)
  against evaluation alone. Release lands below plain code. A likely
  cause, not confirmed: the comparison no longer checks the native
  stack (`work.nested`) at every stage and part.
- **The estimate of the whole checker is corrected downward.** The last
  round estimated +1–1.5% over plain code without records. The two
  largest parts measure +0.7% and −1.0%. The rest (layout, properties,
  equality, unify, reading) is smaller in calls.
  - **Argued:** the whole checker lands between −1% and +1% of plain
    code without records.
  - That is 2–4% below today's checker, which keeps replay's records.
- **Waiting in place reaches 12,549 of the one-value stops.**
  - 81,823 of the one-value stops are in comparisons called from plain
    code: `unify.rs` 51% and `reading.rs` 43% (a sample of their native
    stacks), then `taking_apart.rs` and `memory/cut.rs`. They wait in
    place once those callers are in the form too.
  - Steps run again fall from 5.64M to 5.36M.
- **Trials:** 12,549 pauses, each taken up twice from its copy, all
  ended alike.
  - **Measured:** a paused stack here holds 1,307 bytes on average.
    Saving costs about 1,105 instructions, and taking up about 355.
- **The `Copy` context fixed a defect.** `Converting` shared one
  `&mut self` reader. When a fault was caught after `binders_same`,
  `eta` or `heads` had changed it, the stages after ran under the inner
  reader's context. A `Copy` context, changed by copying for a call and
  never restored by hand, cannot leak. No verdict on the net moved.
- **Where the comparison's state went:**
  - its reader, its levels and its rows (on the value stack) are one
    `Copy` value that each frame holds;
  - the needs are a stack in the run, and a frame holds only its mark;
  - callers outside keep `Converting::new(..).compare(..)` as their
    plain entry.

## The executor

**Prototyped** in `luminus_checker/src/pausable.rs`; it belongs in the
engine's crates. Where, follows from the engine.

- **The frame stack.**
  - A contiguous byte stack. Each frame is a coroutine's state, then a
    header: how to resume it, and its size.
  - A frame holds no address of either stack, so a stack can be copied
    as bytes and taken up elsewhere.
  - A callee pushed by `begin` runs at once, in place. It is written to
    its frame only where it yields.
  - The driver resumes the frame on top. A frame that ends leaves its
    result in a slot, and the frame below reads it there.
- **The value stack.**
  - The lists of `Values`, last in, first out, each at a multiple of 16
    bytes.
  - A handle is an offset and a length. For a run to be taken up at
    another position (another thread, or a stack in another state),
    offsets must count from the run's floor. The prototype counts them
    from the stack's base, and asserts that a run is taken up where it
    stood. **Argued**: a change of one addition.
- **Where they live while a run works:** on the thread that runs it. A
  run is taken from start to its end or its first wait without
  interruption, so it owns the top of the thread's stacks meanwhile. A
  call from plain code into a waiting function opens a nested run above
  the current top, and drives it to its end.
- **Where they live while a run waits:** in its task. At a wait, the
  bytes of the run's frames and lists are copied into the world's
  `Kept`, a frozen array. The rule's frame (`Copy`) holds the handles,
  and the thread's stacks are free again.
  - **Measured** (test profile, `results/trials.txt`): a pause on the
    net holds 112 bytes in 97% of cases, and 384 in the rest.
  - **Measured:** saving costs about 460 instructions and taking up
    about 135.
  - **Measured** on sizes from 256 B to 1 MiB: 0.63 and 0.19
    instructions per byte, plus about 1,000 and 100 per copy.
  - **Argued:** with every stop waiting (122,586 on the net), saving and
    taking up cost less than 0.1G, under 0.05% of the checker.
- **Waiting in place.**
  - A frame that reads an answer the run holds no reply to sets the
    run's question and yields. The frames on the native stack above the
    driver are written to their reserved slots as they yield. The driver
    sees the question, and the run's stacks are saved.
  - The rule yields the question to the engine. When the reply comes,
    the rule adds it to the run's replies, restores the bytes, and
    drives the top frame again, which reads its answer.
  - **Prototyped and measured** for the rules whose step is evaluation
    alone (2,426 waits on the net, verdicts unchanged). Conversion is in
    the section of its measure.
- **Trials.**
  - A paused run is two handles into frozen arrays. Copying the rule's
    frame copies the run in O(1); each copy restores its bytes when
    taken up.
  - **Prototyped and measured:** with `LUMINUS_TRIALS`, each of the
    2,426 pauses was taken up twice from one saved copy, on copies of
    the budget, then once more for real. All three ended alike. Each
    take-up of 112 bytes costs about 135 instructions.
  - A run that is working is never copied: a trial is opened by a rule,
    and a rule opens one only between steps, when its runs wait or have
    ended.

## What goes, and what takes its place

| Today | Goes | What keeps its guarantee |
|---|---|---|
| Replay (`waiting.rs`): `settled`'s loop of frames, `Frame`, `Call`, `ComparisonCall`, `Recorded`, `Given`, `Handed`, `Record`, `Mark` | All | A stop waits in place. Nothing is taken again, so nothing needs records. |
| The records of each resume point (`resume_point`, `handed_back`, `ended`, `stopped_in`) | All | **Measured** to cost 15.3G (test) and 11.6G (release) on plain code. |
| `settled`'s retakes from the start of a step | All | The same. Retakes cost 9.4G (test) and 6.9G (release) where records are off. |
| `Work` as the carrier of replies | Replaced by `Run<'run>` | `Run` holds the same: replies, budget, reads, and the run's stacks. It is passed by the macro, not by the writer. |
| `GrowingStack` and `deeper` in computations | Gone from computations | Recursion lives in the frame stack. The native stack is bounded by the depth bound and the native floor of `begin`. The rules' and the kernel's own `deeper` stay. |
| The test-only replay check (`taken_again_whole`) | Gone | Replaced by the trial check: test builds take each pause up twice from its saved copy and compare the endings (**prototyped**, `LUMINUS_TRIALS`). |
| The budget (`Budget.steps`, `Wrong::Bound`) | Stays | Steps count as before, in `Run`. A limit only refuses. A run that waits keeps its budget in the rule's frame. |

**Determinism.** A computation is a pure function of its arguments and
the replies its run holds. That is what made replay correct, and it is
what makes waiting in place, trials and the memos correct.

- **Argued:** nothing in the design depends on it more than replay did.
- The trial check tests it directly in every test build. Each pause is
  taken up twice and must end alike, where the replay check took a
  computation again from its start.
- **Memos** (`store.evaluations`, `store.heads`) keep a value with the
  answers it read. A run that reads it reads those answers again, and
  waits where it has no reply to one. **Prototyped:** this is the stop
  that waits in place in evaluation.

## How it fits the engine

What the engine is today (read from `luminus_machine`, `luminus_rules`):

- **A rule's frame.** A rule is one coroutine.
  - Its awaited helpers are locals inline in it.
  - Its frame sits in a table of its own coroutine type: `listing.rs`,
    `Frames = (Slots<R>, ...)`. That frame is `Copy` and `Unpin`.
- **A task.** A task is a `Vec<Frame>`, one per question it asked.
- **A trial.** A trial copies frames as bytes (`rules.copy`), lazily
  per task (`trail.rs`). No rule of the checker opens a trial today.

The design changes none of this in its first steps (**prototyped**):

- **A run is part of its rule's task.** It is driven inside one step of
  the rule (`waiting::waited`, a `#[rule]` today), on the thread's stacks.
- **While it waits, it is two handles in the rule's frame.** Those are
  the `Kept` arrays of its bytes. The frame stays `Copy` and `Unpin`, and
  the engine's tables, tasks and trials see an ordinary rule.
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
  tests it in every test build (**prototyped**).
- **What the model does not cover.**
  - The cost of copying frames, and a frame's size.

## What the writer touches

| What | Kind | How |
|---|---|---|
| Marking a function `#[answers]` or `#[waits]` | Forced by the types | A rule is registered with `language.rule(f)`, which takes only the engine-facing type `#[answers]` makes. A `.await` in an unmarked function is refused by rustc (E0728), whose text speaks of `async`: a gap, the one other message that does not name the remedy. |
| `.await` on every call that may wait | Forced by the types | A waiting function gives a `Call<..>`, not its result. Using it as the result is a type error that names `Call`. Dropping it is the `#[must_use]` error. |
| `ask(question).await`, `tell(..)`, the other verbs | Forced by the types | They are calls like any other; the same two errors. |
| The start form | Invisible | The macro; it never refuses a shape. |
| Where a frame lives, waiting in place, copying for trials, stealing | Invisible | The executor and the engine. |
| A borrow of a caller's local across a call that may wait | Forced by the types | E0597, "borrowed for `'run`" (**prototyped**). |
| A list across an `.await` | Forced by the types | E0277 on `Frame`, naming the value and the `.await`; the remedy, `Values`, is in the doc of `Frame`, not in the message (**prototyped**). |
| Freeing a `Values` | Invisible | Freed when the frame that made it ends. |
| A loop over a range, a `Values` or `Terms` whose body awaits | Invisible | An index loop. Other iterators: forced, E0277 names the iterator. |
| Counting steps for the budget (`run.step()?`) | Invisible, proposed | Today the writer places `work.step()?` in each level. The macro would count one step at the start of each waiting function. The bound is scaled to the calls a step stands for today (about two per step in evaluation). **Argued**: no answer depends on the budget, so only where a run stops at the bound moves. |
| A memo of a computation's result (`store.evaluations`) | A choice, kept | What to keep is the algorithm's design, not a discipline. Its correctness is forced: a kept value is read only through a waiting call that reads its answers again (`memo.read(key).await`), so a reader cannot skip them. |
| Several questions in flight | A choice, by name | Sequential `.await`s, or `join!`, which is a different program (it can answer what asking in turn leaves stuck) and the writer's claim that every call runs whatever the others answer. Not built yet; nothing infers it. |
| Plain callers of waiting functions | Invisible, while the conversion lasts | The macro makes a plain entry that runs a nested run to its end (`run_start` in the prototype). None remains once everything is converted. |

## The order of the conversion

Each step lands on `main` whole and passing, with the verdicts of the
three nets unchanged and the trial check on. It needs no later step.
Until a path is wholly converted, a stop on it falls back to today's
replay (**prototyped**: plain and converted code mixed run the net with
the verdicts unchanged).

1. **The executor** (frame stack, value stack, `begin`, the driver,
   saving and taking up) in `luminus_rules`, with run-relative offsets.
   **The macro** `#[waits]` in `luminus_rule`, `#[answers]` beside
   `#[rule]` as its new name. Tests of the start form on small
   functions: a plain prefix, branches, loops, tail awaits, the
   fallback. Compile-fail tests for a borrow and a `Vec` across an
   `.await`. No user yet.
2. **`Run`**, the run's context, with `Values`, and the plain entry of
   a waiting function. `Work` stays beside it for the plain code.
3. **`evaluate.rs`** in `#[waits]` (prototyped by hand). The rules whose
   step is evaluation alone wait in place (`waited`).
4. **`convert.rs`** (prototyped), and the rule of conversion waits in
   place.
5. **`unify.rs` and `reading.rs`.** Most stops of the comparison are in
   comparisons they call from plain code (51% and 43%). Converted, those
   stops wait in place.
   Then the rest of the large cycle of calls: `equality.rs`,
   `propositions.rs`, `number_values.rs`, `declared.rs`,
   `computation.rs`, `universes.rs`, `arithmetic.rs`. `linear_same` holds
   a `Vec` across its comparisons, and becomes `Values`. Each one
   converted removes a plain re-entry from the cycle.
6. `layout.rs` and `features/properties/` (layouts: 15,461 of the
   stops), then the computations of the other features, and `cells.rs`,
   `rep.rs`, `compile_time.rs`.
7. **Each rule's steps** become `.await`s of their computations in a
   `#[waits]` or `#[answers]` body, in place of `settled`, `computed` and
   `stepped`. Once a rule's steps hold no plain computation, its stops
   never retake.
8. **Replay goes**: `settled`, the records, `Call`, `ComparisonCall`,
   `Recorded`, `Given`, `Mark`, `taken_again_whole`, and the records'
   switch. `Work` goes, and `Run` stays.
9. **`GrowingStack` and `deeper`** go from the computations, which hold
   no plain recursion any more.
10. Optional: **rules' bodies on the frame stack.** Every rule's slot
    holds only its run's handles, and the listing's tables become one.
    Measured first, landed only if it is no slower.

## Risks, and what stays open

- **The macro has no parser library** (BLAKE3 and SQLite are the only
  ones settled). It splits statements and branches on token trees.
  - A shape it misreads must fall back, never mis-split.
  - Its tests carry that; a mis-split that compiles is the risk.
  - **Argued:** the tokens it needs (`;`, `match`, `if`, `let .. else`,
    `for`, `while`, `loop`, `return`, `?`, `.await`, closure bars) are
    few.
- **Code size.** The rest of a function is copied into each waiting
  branch's coroutine. Not measured; evaluation's generated forms build
  in about the time the plain ones did.
- **Native stack while the conversion lasts.** A plain caller that
  re-enters converted code adds the frames of a nested run. Release
  runs aborted on 320 KB threads (the smallest-stacks tuning), 3 of 14,
  where the checker assumes 1 MB. Another session is fixing that room.
  Once nothing plain re-enters, native use is bounded by `begin`'s
  floor.
- **Error messages.** Two errors name the cause but not the remedy: a
  `Vec` across an `.await`, and an `.await` in an unmarked function.
- **Run-relative offsets** are not built. A run is taken up only where
  it stood until they are.
- **The budget's recount**, if steps become invisible. Only where the
  bound falls moves; the tests at the bound would show it.
- **The threads doc's §2** must be brought in line.
- **Not measured:**
  - the cost beyond evaluation and conversion, estimated from those two;
  - rules' bodies on the frame stack;
  - copying with several workers.
