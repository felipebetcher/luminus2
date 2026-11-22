# Computations as coroutines: the design

Brought from `explore/pausable-measure` and kept true as the conversion
is built. Step 1 of the order below is built on `explore/waits`; what
building it changed is said where it changed, and gathered in "What
building step 1 changed".

This is the design of the conversion of the checker's computations
into coroutines that wait in place. It is written for the user, who
decides. Every claim says what it rests on:

- **measured**: on the programs net, the numbers are in `results/`;
- **prototyped**: code on `explore/pausable-measure` that runs the net
  with the verdicts unchanged (its `results/` and forms are there);
- **built**: code on this branch (`explore/waits`), with its tests;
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

The two names say what the function is for. **Built:** both are in
`luminus_rule`, on one base (`syn`). `#[answers]` makes today's rule
coroutine, whose `.await` runs a request inline, and `#[rule]` is its
alias while rules use it. A rule's body becomes a `#[waits]` body run on
the frame stack in step 10; until then a rule awaits a computation
through the rule that drives its run (`waited`, step 3). `.await`
outside either marker is refused by rustc. A call to a waiting function
whose value is not awaited is refused: its type is `#[must_use]`, with
the text "a waiting call runs only where it is awaited", and the
project's lints make warnings errors (**built**).

## The macro

One function in, one function out, read and written as a syntax tree
(`syn`, `quote`). The start form was **prototyped** by hand in
`forms_start.py` (21 functions) and in conversion (`convert.rs`, see its
section), and is **built** in `luminus_rule/src/waits.rs`.

### What a waiting function becomes

`#[waits] fn f(RECEIVER, PARAMETERS, LISTS) -> R { BODY }` becomes two
functions (**built**, `luminus_rule/src/call.rs`):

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
    START FORM OF BODY
}
```

- **A call is a value.** `f(args)` keeps the arguments and runs nothing.
  `.await` runs it.
- **The plain part is a function, not a closure.** A closure would make
  the call an opaque type, and a recursive call inside its own defining
  scope that hands down a list of another lifetime is refused by rustc
  ("concrete type differs from previous defining opaque type use",
  tried). A function pointer names every type, so a recursive call is a
  call like any other. The plain function is a sibling of `f` where `f`
  has a receiver or names `Self`, and an item inside `f` otherwise.
- **`Call` implements `Waitable`.** Its methods are `start(self, run)`
  and `start_at(self, run, mark)`, which runs it as part of the call that
  began at `mark` (a forward). A request of the engine (`ask(question)`
  and every other verb) is `Waitable` too.
- **One meaning of `.await`.** Inside a coroutine, `EXPRESSION.await`
  starts the expression, goes on with its value where it ended, and
  where it waits yields, then reads its value (`taken`). It means the same
  for a call and for a request.
- **`Run<'run, 'call>`** is a token with no address (**built**). `'run`
  is the run's, the same for every call of it. `'call` is the call's own:
  the plain function is a function for every `'call`, and rustc infers
  `'run: 'call` from `Run`'s fields. The macro binds it as `run`, which
  the writer may name.
  - What the prototype's `Work` carried for the run (the replies, the
    step budget, the reads a kept value records) is not in it yet: it
    comes with its first user, in step 3.
- **The parameters' lifetimes.**
  - Each named lifetime and type parameter of `f` outlives `'run`: a
    frame may keep it.
  - A lifetime elided in a parameter is named `'lent_` and the
    parameter's name, with no bound: a frame cannot keep it, and the
    error says so by that name.
  - LISTS are the parameters whose type names `Values`. Their lifetimes
    are the plain function's own (`'given_` and the parameter's name),
    and `Entry` says they outlive `'call` (`L: 'call`, inferred from its
    fields): a frame may keep them, and the call cannot store its own
    lists in them.
  - `elided_lifetimes_in_paths` is denied on `f`: a lifetime hidden in a
    path cannot be named in the type of the call.

### The start form

The macro reads and writes the function's syntax tree with `syn` and
`quote` (**built**, `luminus_rule/src/waits.rs`). The body is plain code up
to the first statement that awaits, outside closures, `async` blocks and
items. In the plain part, `?` hands back `Start::Done` of its residual
(the desugaring of `?` through `Try`, so it works for `Result`, `Option`
and any other), and `return E` hands back `Start::Done(E)`. The first
statement that awaits is taken apart where its shape allows:

1. **Forward.** `E.await` as the value of the function, or `return
   E.await` anywhere in the plain part, hands back `E.start_at(run,
   mark)`: the callee's start is the function's, with no frame. A tail
   `Ok(E.await?)` is not a forward: the macro cannot see whether its error
   types are the same, and a forward where they differ would not compile.
   It is taken by the next rule instead.
2. **The first await of a statement.** Where an `E.await` is what the
   statement evaluates first (`let x = E.await?;`, `Ok(E.await? + 1)`,
   `match E.await {..}`, `total += E.await`), `E` is started in plain
   code. What is evaluated before it may be a name, a literal, a field or
   a shared borrow of one, that `E` does not name; the right of `&&` and
   `||` is never started early.
   - Where the rest of the statement and of its block await nothing
     more, the rest stays plain where `E` ended, and only where `E` waits
     is the rest a coroutine. So `Ok(E.await? + 1)` pushes no frame where
     `E` ends at once (**built**, counted by the tests).
   - Otherwise the rest is a coroutine whose first step reads the value
     of `E`: where `E` ended, from the result slot, where `waiting` put
     it; where `E` waits, once it ends.
   - Its frame goes where the call began, under the frames `E` left
     waiting (`begin` moves them up), so `E`'s arguments may borrow
     locals of the plain part: no frame keeps them.
3. **Branches.** Where the statement is an `if`, a `match` or a block
   whose condition, scrutinee and guards await nothing, each branch that
   awaits is formed as a body of its own (recursively), its value bound
   as the statement binds it, and every statement after the branching
   one copied into its coroutines. Each branch that awaits nothing stays
   plain, and so does the rest after the statement.
   - A branch that binds a name the rest names would shadow it inside
     the coroutine, so such a statement is not taken apart (by name, a
     conservative test).
   - Code size grows by one copy of the rest per waiting branch.
4. **Otherwise** the rest from that statement on is one coroutine. That
   is always right; it only costs the frame. **The start form never
   refuses a shape.** What falls back today: an await that is not what
   its statement evaluates first (`x + E.await` where `E` names `x`), a
   loop that awaits, a labeled block, a `let` with no value that a later
   await follows, a macro whose arguments hold `.await`.
   - Where a coroutine of the form would keep a borrow the plain part
     made (a `let` that takes a reference or makes a closure naming a
     local, a `ref` binding, the bindings of a branch on a reference),
     the whole body is one coroutine, which keeps the borrow and its local
     together as the plain body does (**built**). A borrow by a method's
     autoref is not seen.
   - A branch that never ends takes no copy of the rest.
5. **Two awaits in turn.** Only the last await of a block keeps the rest
   plain where it ends. A body with two awaits in turn begins a frame
   even where both end at once: keeping a plain copy of the rest after
   every await would copy the body once per await, quadratic in the
   awaits. The tests count it (`two_awaits`).
6. **Loops.** A `for` whose body awaits goes over `loop_over(E)`: a range
   goes over its `Indices`, a slice over a `Slice`, both `Copy`. Any other
   iterator is refused by the trait `LoopOver`, whose message names the
   remedy. Taking the first item in plain code, so an empty loop pushes
   no frame, is not built.
7. **Inside a coroutine,** `.await` starts its operand and waits for it.
   A callee that ends in its plain part costs a call and a match, with no
   frame.
8. **`begin`** reserves the coroutine's frame at the call's mark. It
   makes and runs the coroutine at once, in place, in a native frame of
   its own (`inline(never)`), and writes it into its frame only where it
   yields. Past 48 frames nested in place, or below the thread's native
   floor, the frame waits for the driver, so native stack use is bounded
   whatever the recursion (**built**, tested to a depth of 500).

`#[waits(whole)]` makes the body one coroutine, the fallback with no
plain part, which the tests compare the start form with.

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
  - A frame that keeps a borrow of a local of its own plain part:
    "error[E0597]: `local` does not live long enough … returning this
    value requires that `local` is borrowed for `'call`".
  - References into the world (a named lifetime, which outlives `'run`)
    pass.
- **No owner crosses an `.await`.** `begin` requires `C: Frame`, a trait
  implemented for every `Copy` type. A `Vec` across a wait: "error[E0277]:
  the trait bound `Vec<u32>: Copy` is not satisfied in `{coroutine@..}`",
  at the writer's `.await`, with "has type `Vec<u32>` which does not
  implement `Copy`" at the variable and "required by a bound in `begin`"
  at `Frame`. It does not name `Values`; the doc of `Frame` does.
- **A borrow used only in a call's plain part is allowed.** A parameter
  with an elided lifetime read before the first await, or lent to the
  call a split starts first, is kept by no frame (**built**, `borrowed`).
- **A call is awaited.** Used as its value: "error[E0308]: mismatched
  types … expected `u32`, found `Call<_>`". Dropped: "error: unused
  `Call` that must be used … a waiting call runs only where it is
  awaited" (the project's lints make it an error).
- **A loop whose body waits keeps a `Copy` iterator.** Over `iter()`:
  "error[E0277]: a loop whose body waits goes over a range, a slice or
  `indices`: `std::slice::Iter<'_, u32>` is none of them", with "go over
  the indices of the items, or over a slice of them".
- **A closure cannot wait.** "error: a closure cannot wait: it runs as
  plain code. Write a loop, or a `#[waits]` function", at the `.await`.
- **A borrow of a frame's own local across a wait** is refused by rustc
  (E0626, "borrow may still be in use when coroutine yields"): a frame
  moves, so it cannot point into itself.
- **Lists across an `.await` are `Values<'call, T>`** (**built**,
  `luminus_rules/src/runs/lists.rs`). One type: a `Copy` handle, the
  index of an entry of the value stack counted from the run's floor.
  - Its API: `Values::new(run)`, `Values::of(run, slice)`, `.push(run,
    item)`, `.get(i)`, `.len()`, `.read(&run) -> &[T]`, and a loop over it
    whose body waits (`loop_over`).
  - It is freed when the call that made it ends: in its plain part
    (`Waitable::start`) or as a frame (`resume_frame`). A callee may grow
    its caller's list: a push that copies a list to the top leaves a
    `Moved` entry, and the list is copied down when the callee ends.
  - A call cannot return a list it made: no return type can name
    `'call`. A return type that names `Values` is refused by the macro:
    "a waiting function returns no list: a list is freed when the call
    that made it ends. Take a list from the caller and push into it, or
    return the items".
  - A call cannot store its own list where its caller keeps one: in a
    list its caller gave it, or through a borrow its caller lent:
    "lifetime may not live long enough … argument requires that `'call`
    must outlive `'given_lists1`", with "lifetime `'given_lists1` defined
    here" at the writer's parameter. The error's first line points at
    `#[waits]`: rustc blames the signature of the plain function.
  - `Values` is invariant in `T`: a list is shared by every copy of its
    handle, so a handle that let `T` shorten would let a callee push its
    own list into a list of its caller's lists (tried: covariant, it was
    accepted).
  - A list cannot be handed to a nested run (`drive`), which counts its
    lists from its own floor: "a list cannot be handed to a nested run:
    `Values<'_, u32>` holds a `Values`" (`HoldsNoValues`, an auto trait).
  - A slice read from it borrows the run's token, so it lives between two
    `.await`s and is never returned. Items live in chunks that never move,
    and no write reaches the items a slice sees.
  - Miri, Stacked Borrows and Tree Borrows, passes the tests of the lists
    and of the run, one at a time.
- **Iterators across an `.await`.** A loop whose body waits goes over
  `loop_over(E)`: a range, a slice, `indices` or a `Values` (**built**).
  Other iterators are refused, with the remedy named.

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

**Built** in `luminus_rules/src/runs.rs`, with its safety argument at the
top of the module.

- **The frame stack.**
  - A growable array of bytes, one for each thread. Each frame is a
    coroutine's bytes, then a header: how to resume it, its size and its
    serial number.
  - The driver resumes the frame on top by reading it out to the native
    stack, resuming it there, and writing it back where it yields. So no
    address into the stack is held across a resume, and the stack may
    grow; there is no fixed reservation.
  - A frame holds no address of the stacks or of another frame. Offsets
    count from the run's floor, so a paused run is taken up at any height
    of any thread's stacks (**built**; tested at another height).
  - A frame that ends leaves its result in the result slot, marked with
    its serial; the frame under it reads it there, and a read of the
    wrong serial panics. Serials are never reused on a thread's stacks,
    and a run taken up moves the counter past every serial it holds.
- **`Run` is a token.** Each thread's stacks are in a thread-local, and a
  run's code holds `Run<'run>`, a zero-sized `Copy` token. The prototype
  passed a `Copy` pointer, and the design a handle; neither stands (see
  "What building step 1 changed").
- **Waiting on a request.** A request awaited in a run (`ask` and the
  other verbs, and any rule coroutine) is resumed once; where it hands the
  engine a verb, it is pushed as a frame, the verb is set, and every frame
  under it yields up to the driver. `drive(kept, call)` gives
  `Driven::Waits(verb, paused)`, the run's frames saved as bytes in the
  `Kept`. `take_up(kept, paused, reply)` writes them back and resumes the
  request with the reply. So a run yields verbs and takes replies as a
  rule does, and nothing in it is the checker's: the checker's `Wanted`
  goes to the engine as its question.
- **Trials.** A paused run is a handle into a frozen array and two
  numbers; copying it is O(1), and each copy is taken up on its own
  (**built**: one pause taken up three times with two replies, each
  ending as its reply says).
- **Not built:** the value stack (with `Values`, step 2), and the
  measures of the prototype (saving and taking up cost, the trial
  counts), which step 3 repeats on the net.
- **Another thread.** Nothing in a paused run is bound to its thread. A
  `Kept` is not `Send` today, so the tests take a pause up at another
  height of the stacks, and not on another thread.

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
| Marking a function `#[answers]` or `#[waits]` | Forced by the types | A rule is registered with `language.rule(f)`, which takes only the engine-facing type `#[answers]` makes. A `.await` in an unmarked function is refused by rustc (E0728), whose text speaks of `async`: a gap, the one message that does not name the remedy. |
| `.await` on every call that may wait | Forced by the types | A waiting function gives a `Call<..>`, not its result: "expected `u32`, found `Call<_>`". Dropping it: "unused `Call` that must be used … a waiting call runs only where it is awaited" (**built**). |
| `ask(question).await`, the other verbs | Forced by the types | They are `Waitable` like a call; the same two errors (**built**). |
| The start form | Invisible | The macro; it never refuses a shape (**built**). |
| Where a frame lives, waiting in place, copying for trials | Invisible | The executor (**built**); stealing is the engine's. |
| A borrow of a caller's local across a call that may wait | Forced by the types | E0621 "lifetime `'run` required" at the frame's `.await`, or E0597 "borrowed for `'run`" at the borrow (**built**). |
| A list across an `.await` | Forced by the types | E0277 on `Copy`, naming the value and the `.await`, required by `Frame` in `begin` (**built**); the remedy, `Values`, comes in step 2. |
| Freeing a `Values` | Invisible | Step 2. |
| A loop whose body awaits | Invisible over a range or a slice | `loop_over` (**built**). Other iterators: forced, "a loop whose body waits goes over a range, a slice or `indices`". |
| A closure that awaits | Forced | "a closure cannot wait: it runs as plain code" (**built**). |
| Counting steps for the budget (`run.step()?`) | Invisible, proposed | Today the writer places `work.step()?` in each level. The macro would count one step at the start of each waiting function. **Argued**: no answer depends on the budget, so only where a run stops at the bound moves. |
| A memo of a computation's result (`store.evaluations`) | A choice, kept | What to keep is the algorithm's design, not a discipline. Its correctness is forced: a kept value is read only through a waiting call that reads its answers again (`memo.read(key).await`), so a reader cannot skip them. |
| Several questions in flight | A choice, by name | Sequential `.await`s, or `join!`, which is a different program. Not built; nothing infers it. |
| Plain callers of waiting functions | Invisible, while the conversion lasts | `drive(kept, call)` runs any waitable from plain code, nested above the run in work, to its end or its wait (**built**). The macro makes no entry of its own. None remains once everything is converted. |

## The order of the conversion

Each step lands on `main` whole and passing, with the verdicts of the
three nets unchanged and the trial check on. It needs no later step.
Until a path is wholly converted, a stop on it falls back to today's
replay (**prototyped**: plain and converted code mixed run the net with
the verdicts unchanged).

1. **The executor** (frame stack, `begin`, the driver, saving and taking
   up) in `luminus_rules`, with run-relative offsets. **The macros**
   `#[waits]` and `#[answers]` in `luminus_rule`, on `syn`; `#[rule]` is
   an alias of `#[answers]`, so every rule of the checker builds through
   the new base. Tests of the start form on small functions, each
   compared with the same body as one coroutine and with the coroutines
   it begins counted; compile-fail tests with the errors' texts. No user
   yet. **Built**, with `Run` (a token) and the plain entry (`drive`)
   from step 2, which the tests need.
2. **`Values`** and the value stack (**built**, with a call that names
   no opaque type, the lifetime of the call, and the start form's
   fallback where a coroutine would keep a borrow of the plain part).
   What `Run` carries for the checker (replies, budget, reads) comes with
   step 3, its first user. `Work` stays beside it for the plain code.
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

- **A mis-split that compiles** is the risk of the start form. Each
  shape is tested against the same body as one coroutine, on inputs
  where the calls end at once and where they wait, comparing the value
  and the questions asked in order; the coroutines begun are counted, so
  a shape that silently falls back is seen.
- **A split can refuse what the whole body accepts.** A coroutine made
  after the plain part captures the plain part's locals; where one of
  them is a borrow of another, and the rest uses it before its next
  await, the whole body kept the borrow inside one frame, and the split
  passes it into a frame that must live for `'run` (E0597). The first
  await of a statement is started in plain code, which removes the
  common case (a borrow lent to the call); the rest is **argued** rare.
- **Code size.** The rest of a function is copied into each waiting
  branch's coroutine, and into the plain continuation after a last
  await. Not measured.
- **Native stack while the conversion lasts.** A plain caller that
  re-enters converted code adds the frames of a nested run. Once nothing
  plain re-enters, native use is bounded by `begin`'s floor.
- **Error messages.** Two errors name the cause but not the remedy: a
  `Vec` across an `.await`, and an `.await` in an unmarked function.
- **The budget's recount**, if steps become invisible. Only where the
  bound falls moves; the tests at the bound would show it.
- **The threads doc's §2** must be brought in line.
- **Not measured:**
  - the cost beyond evaluation and conversion, estimated from those two;
  - the executor as built (a growable stack, frames read out to resume
    them, a thread-local per operation) against the prototype's;
  - rules' bodies on the frame stack;
  - copying with several workers.

## Decisions taken after the design

- **The macros are written with `syn`, `quote` and `proc-macro2`.** The
  start form is a transformation of the function's syntax tree; done on
  raw tokens it would be fragile, and the macro is the base every rule
  and computation is written on, so it must be robust as a whole. Errors
  point at the writer's code, with spans. The three run only at compile
  time. The root `CLAUDE.md` settles them for macros. `#[rule]` moved to
  the same base as `#[answers]`.
- **The start form is done by the macro, not by the executor at run
  time.**

## Ideas not built

- **The start form at run time.** The executor would keep a child on the
  native stack, and move it to the frame stack only if it waits. It
  cannot avoid building a coroutine for calls that end at once, and it
  needs a local borrowed and then moved in the caller, which is the shape
  of the rustc bug this project hit
  ([rust-lang/rust#152463](https://github.com/rust-lang/rust/issues/152463)).

## What building step 1 changed

- **`Run` is a token, and the stacks are the thread's.** rustc keeps a
  coroutine's local at every yield once it has been borrowed
  (`MaybeBorrowedLocals` holds it until its scope ends), and every
  `.await` borrows the run's handle. So the handle is in every frame,
  and a frame is `Copy`, so the handle is `Copy`. A `Copy` handle with
  an address points at the stacks of a run that moved, once a copy
  outlives the move: unsound. A token with no address reaches the stacks
  of the thread it runs on, which are the run's. The prototype did the
  same (a thread-local `FRAMES`), with an address in its `Resume`.
- **A run waits on the engine's verbs**, not on the checker's questions:
  one mechanism with a rule's `.await`, and nothing of the checker in
  `luminus_rules`.
- **The frame stack grows**, and frames are resumed by reading them out;
  a frame is inserted at its call's mark, so the first await of a split
  is started in plain code (the start form, rule 2).
- **`Ok(E.await?)`** forwards only as `E.await`; with rule 2 it pushes no
  frame where `E` ends at once.
- **Loops** go over a `Copy` iterator (`loop_over`), not a rewritten
  index loop, so labels, `break` and `continue` stay as written.
- **`Values` is not built** (step 2), and its lifetime of a frame cannot
  stand (above). What building step 1 suggests for it: a list is named by
  its index on a stack of list headers and a stamp drawn from the
  thread's serials, so a handle that outlived its list panics rather
  than reading another; a read copies items out, or lends a slice to a
  closure that runs no call, so no slice is alive across a push; a list
  grows in place only where it is on top. To be designed with step 2.

## What building step 2 changed

- **The call is a function pointer, not a closure.** With the call's own
  lifetime higher-ranked, a recursive call that hands down a list it
  made instantiates the call's opaque type with another lifetime inside
  its own defining scope, which rustc refuses. Precise capturing
  (`use<..>`) cannot help a method: it cannot name the lifetimes of its
  `impl`. So the plain part is a function, and `Call` holds a
  higher-ranked function pointer to it with the receiver, the other
  arguments and the lists: every type is named, and a recursion is a
  call like any other. An optimizing build sees the pointer's target
  where the call is made; not measured.
- **`'run` is the run's, and `'call` the call's own**, higher-ranked.
  The lists a call is given come through `Entry`, apart from its other
  arguments, with lifetimes of the plain function's own that `Entry`
  says outlive `'call`.
- **`Values` is invariant in its items.** Covariant, a callee could push
  its own list into a list of its caller's lists (tried, accepted).
- **The split that refuses** a borrow of the plain part is detected: a
  `let` that takes a reference or makes a closure that names a local, a
  `ref` binding, or the bindings of a branch on a reference, named by a
  coroutine of the form, make the whole body one coroutine. A borrow made
  by a method's autoref is not seen; the program `split_autoref` shows
  its error: "`local` does not live long enough … `local` is borrowed for
  `'call`".
- **A branch that never ends** takes no copy of the rest: it returns, so
  nothing follows it in its coroutine.
- **Two names a writer meets in errors**: `'lent_` and `'given_` with the
  parameter's name, `'call` for the call's own lifetime, each declared at
  the writer's code.
- **`syn` 3** is the stable major: a match arm's guard is part of its
  pattern, a receiver's form is `ReceiverKind`, and `TypeBareFn` is
  `TypeFnPtr`.
