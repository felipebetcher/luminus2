# A read with a default: the frame `known_by`

Area A (`switch.md`). The design was shown to the user and approved,
its four questions answered as proposed, and is built: the model, its
proofs, the search, the engine and the rules follow it, and its programs
are in `luminus_machine/tests/reference/programs/known_by/`. Where
building changed it, the change and its reason are in "What building
changed", at the end, and the sections above say what was designed.

## The need

Rules keep meeting one need. They read something about a hole, and
where it is not known yet they go on as a default would. Today each such
rule posts a choice for every node, and the choice's run reads the hole
settled:

1. **A word's view** (fe873575, `forms/mod.rs`, `met`). Every node with
   a type of its own posts `AsWritten`, a choice of the first stage,
   before it reads its own type and the type expected. Where those reads
   would wait for ever, the choice writes the node as it is.
2. **Names beside the type** (`holes.rs`, `say`). A question that
   writes no type posts `SayValue`, a choice of the last stage, which
   decides `Said` with the value the question holds. Its trial is given
   up where another question of the node wrote the type.
3. **Cause 9** (`causes.md`; `forms/entries.rs`, `content_argument`).
   A `T` where a `Content(T)` is expected is its `.Initialized`.
   `content_argument` writes this at a call's binder alone. It reads
   whether a variable's type "stands as a hole" (`hole_as_it_stands`),
   which is a read of an absence outside a barrier: its answer depends on
   the order.

## What was found

Measured at f5a97a8a, the head of `explore/engine-rust`. The library was
checked once in the engine's order, under `LUMINUS_MEASURE` and
`LUMINUS_TRACE` (classes `choice` and `read`, lines that name
`AsWritten`, `SayValue` or a freeze). The counts are of the running
pass; a refused block's explanation is counted apart.

**The head does not run.** At f5a97a8a every block of the library stops
at once: "two kinds of choice at stage 10". fe873575 moved `DEFAULT` to
stage 10, where 0807aba5 had put `SAID`. The numbers below are of the
head with `SAID` at stage 11, a local edit that was not committed. With
it, 805 of 1,175 blocks stand. The process took 325×10⁹ instructions,
282×10⁹ of them in the engine's runs. The running pass took 3,198,810
steps and 56,663 barrier decisions.

**What `AsWritten` costs.**

| | Decisions |
|---|---|
| a choice started, one for each node that meets a type | 9,402 |
| a freeze whose every read is an `AsWritten` run's | 6,827 |
| "not proved", where the node's hole is open at the first stage | 277 |
| a trial opened, for those | 277 |
| **all of `AsWritten`** | **16,783 of 56,663** |

Another 1,285 freezes hold an `AsWritten` read beside other reads. Those
freezes stay. So only 277 of the 9,402 reads truly wait. The other
9,125 nodes pay a start and a share of a freeze for nothing.

Twelve `AsWritten` trials are given up in the running pass, in twelve
blocks. In the explanations, thirteen blocks give one up. Every one of
these blocks is refused (`Counts`, `Fits`, `FixedIntegerLess`,
`view_of_fixed_integer`, and nine more).

**What `SayValue` costs.** It costs 879 starts and 879 trials, 1,758
decisions. No `SayValue` trial is given up in the library, so its
"unless" never decided anything there.

**What the established elaborators do.** A sub-agent read these on their
default branches on 2026-11-26 (lean4 `b9ed3ae1`, the GHC mirror
`56bb91d9`, coq `eaf2ee56`), and quoted them line by line. I checked
the quotes below against the files it saved.
- Lean 4. `mkInstMVar` (`Elab/Term/TermElabM.lean`, 2044-2048) tries to
  synthesize an instance at once. It registers a pending metavariable
  only where synthesis is stuck. A coercion is registered (`.coe`) only
  where `isDefEq` failed and the search answered "not yet" (1335-1337).
  `synthesizeSyntheticMVars` (`SyntheticMVars.lean`, 639-675) runs a
  fixed order of steps, and each runs only where the steps before made
  no progress. It resumes what waits. Then it resumes with postponement
  disabled, and the comment says this gives up learning a type and goes
  on as if nothing more will come. Then it applies default instances
  (`synthesizeUsingDefault`), then forces, then reports what is stuck. A
  postponed elaborator that is forced goes on plainly. A default
  instance is tried under `commitWhen` and kept only where its goals are
  solved.
- GHC. `simplifyTopWanteds` (`GHC/Tc/Solver.hs`, 479-486) solves first,
  then defaults. `tryTypeClassDefaulting` (`Solver/Default.hs`,
  1021-1028) returns at once where the constraints are solved, and
  otherwise looks only at the residual. A candidate default is checked
  by solving its group again and is taken only where nothing is left
  (`tryDefaultGroup`, 1255-1275).
- Coq. `inh_conv_coerce_to_fail` (`pretyping/coercion.ml`, 724-729)
  unifies first and looks for a coercion only where unification failed.
  An evar on either side is unified as it is written, and no coercion is
  postponed.

All three keep a record only for a reader that is stuck. A reader that
met what it needed pays nothing for the default. And all three apply the
default at one fixed point of the solver's loop.

## The design in short

1. **A frame around a body of reads: `known_by::<K>(acting, body)`.**
   What the body gives, where it gives it; none where a barrier finds the
   body still waiting at the stage of `K`. The run goes on from the
   frame either way.
2. **The barrier answers a frame at its stage, as it answers a settled
   read.** First the reads of a value (step 1, as today). Then choices,
   choices' runs ready to write, choices' settled reads of open holes and
   frames, in one order: stage, then place, then structure.
3. **No choice is posted.** A frame exists only while its body runs. A
   barrier sees it only where the body still waits. A body answered in
   propagation costs no decision.
4. **What goes on from "not known" is the reader's own run.** It is no
   trial. The body is dropped there, and what it wrote stands, as any
   run's work does.
5. **`K` is a kind declared with a stage**, as a kind of choice is. The
   listing refuses two kinds at one stage, choices and frames counted
   together.

## 1. The primitive and its meaning in the model

**The verb and the frame** (`reads/model.patch`):

```coq
  | KnownBy (a : action) (body : prog) (k : option result -> prog).
(* frame *)
  | KnownByOf (a : action) (k : option result -> prog) (asked : list (question * option value)).
```

- *Entered.* `KnownBy a body k` pushes `KnownByOf a k (asked t)` and runs
  `body` on the same task. The body goes on in the run's own names, as
  it opens no question.
- *Answered by its body.* A `Ret r` that reaches the frame goes on with
  `k (Some r)`, the questions restored (`back_to`).
- *Answered by a barrier.* `cut s i a` drops the stack down to the
  innermost frame of `a` and goes on with `k None`. The run rests on
  what the barrier read (`after_conflicts`), as "not proved" does.
- *Not a write.* `KnownBy` reads (`writes`), so a choice's run that
  enters a frame opens no trial there.

**Where the barrier answers it.** `barrier_step`'s candidate "a choice's
settled read of an open hole" becomes "a run's absence at a stage"
(`staged`). The stage is the least of:
- the reader's choice, where the run's next step is a settled read of an
  open hole (today's `reading_choice`);
- each frame open on the run's stack.

Two runs are compared by that stage's action (`choice_before`), then as
runs (`run_before`). That is today's `read_before`, with the frame's
action in place of the reader's choice. The answer is "not proved" where
the settled read is what waits for that stage, and a cut otherwise
(`answer_staged`). Nothing else in the barrier moves. Step 1 still
freezes every read of a value first. So a body's head read of a class
that holds a value with no head is answered before any frame is cut
(`value_read_before_the_cut`).

**The own step.** A trial held to the end is kept only once nothing of a
stage is left in it. A run with an open frame counts as such, as a
choice's run does (`choices_left`).

**Why it says the same in every order.** A frame is cut only by a
barrier decision, and a barrier decides only on a settled group. Whether
a body still waits there is the same in every order, since propagation
ends alike (`propagation_ends_alike`). The cut takes its place in the
one total order of the barrier, after every choice of an earlier stage.
The body's reads are threshold reads, so an answer it got in propagation
stays true.

**What was weighed and not chosen.**
- *The settled read as it is.* `settled_value` reads the value settled,
  which can still grow, so its "found" waits for a barrier and is frozen
  there: the 6,827 freezes. A test of whether something decided a hole
  needs only a threshold: the head of the hole.
- *A choice posted only once its read waits.* This is the frame with a
  choice in place of the continuation. The choice's run is a second run
  beside the reader, which must then decide the same thing as the
  reader. That is today's `AsWritten`: it decides the node, and `met`'s
  run, still waiting, must later agree or refuse. The frame lets the one
  reader go on.
- *Every choice's run started when it is posted, with a threshold read
  that a barrier answers absent at the choice's stage.* This would remove
  the 9,402 starts too. But the rule would still be written twice, a
  choice and a run, and the old spelling would stay possible beside it.
- *What goes on from "not known" in a trial*, with the body given back
  to wait where the trial fails. This keeps today's tentative
  `AsWritten`. Lean forces a postponed elaborator plainly, and keeps
  trials for default instances, which are candidates. The library shows
  no block that a trial saves: the thirteen blocks whose `AsWritten`
  trial is given up are refused either way. `fallback_is_no_trial` shows
  the difference in small. It is a choice for the user (below).
- *The first write of a body closes its frame*, as a choice's run opens
  its trial at its first write. This was tried first and dropped. `met`'s
  body asks `infer` (`type_written`), whose rule runs in the asker's run
  and writes. The frame would close at that write, and the default would
  be lost exactly where it is needed.

## 2. What a rule's writer writes

The protocol gives one function and one trait (`luminus_rules`):

```rust
/// What `body` gives, where it gives it; none where a barrier finds the
/// body still waiting once nothing before the stage of `K` is left
/// (`Engine.v`, `KnownBy`). The run then goes on from here. The body is
/// dropped there, and what it wrote stands. It reads an absence, so only
/// what acts reads it.
pub fn known_by<K: Fallback, B: Waitable>(acting: Acting, body: B) -> KnownBy<K, B>;

/// A stage at which what a run has not found is taken as not found: a
/// kind declared as a kind of choice is, with a stage no other kind
/// holds, which the listing checks.
pub trait Fallback: 'static {
    const STAGE: Stage;
}
```

### `met` (`AsWritten`)

Before (`forms/mod.rs`), abridged:

```rust
    post(world.as_written(hole, at.scope, term)).await;
    let own = at.standing(world, checker.asked_at(at.scope, term));
    let Ok(Some(found)) = type_written(own, checker).await else {
        return Ok(term);
    };
    // ... the word's sign, the type expected, the view
    view_written((at, acting), (term, view), world).await
```

The 70 lines of `AsWritten`, `Meeting`, `as_written`, `as_written_taken`
and its `Placed` (`runs.rs`) come with it, and a run of its own for every
node.

After:

```rust
    // Where the types are not known but through the node by the meeting,
    // the node is written as it is.
    let view = known_by::<Meeting>(acting, view_of(at, (type_hole, term), world))
        .await
        .transpose()?;
    match view.flatten() {
        Some(view) => view_written((at, acting), (term, view), world).await,
        None => Ok(term),
    }
```

`view_of` is the body of today's `met` from its read of the term's type
on, and answers the view or none. `Meeting` is a unit type with
`impl Fallback for Meeting { const STAGE: Stage = MEETING; }`. The choice
`AsWritten`, its run and the record it interns go; that record is named
`Meeting` today, and the kind takes the name.

### `say` (`SayValue`)

Before (`holes.rs`):

```rust
        None => post(SayValue(action.0)).await,
```

and `SayValue`, its `Choice`, `say_value` and its `Placed`: the value
decided in a trial, given up where a question wrote the type.

After:

```rust
        // The value the question holds, where no question of the node
        // writes the type by the last stage.
        None => {
            if known_by::<ValueSaid>(acting, bound(said)).await.is_none() {
                decide(acting, said, checker.said(type_)).await;
            }
        }
```

`ValueSaid` is a unit type, a `Fallback` of the stage `SAID`. Where
another question decided `said`, the read is answered in propagation
and nothing is decided. The design serves the session that
is simplifying names. If it keeps "a value said where no question writes
one", this is how it is written. If `SayValue` goes, nothing here is
needed.

### `content_argument` (cause 9)

Before (`forms/entries.rs`), at a call's binder alone:

```rust
            // A type that stands as a hole is one only this place fixes.
            match reader.store().hole_as_it_stands(type_) {
                Some(_) => true,
                None => { /* the head, and whether it is `Content` */ }
            }
```

After, in `met`, wherever a value meets its type. The names
`expected_played`, `own_played`, `Played::Content` and `initialized`
stand for parts not written yet:

```rust
    let expected = known_by::<Meeting>(acting, expected_played(at, type_hole, world))
        .await
        .transpose()?;
    if let Some(Played::Content(of)) = expected {
        // A `T` where a `Content(T)` is expected is its `.Initialized`, and
        // so is a value whose type only this place fixes (`memory.md`, Cells).
        let own = known_by::<Meeting>(acting, own_played(at, term, world))
            .await
            .transpose()?;
        return match own {
            Some(Played::Content(_)) => Ok(term),
            _ => initialized((at, acting), (term, of), world).await,
        };
    }
```

The absence is read by a barrier at the meeting's stage, never by
looking at the store in propagation. `content_argument` keeps only what
it reads off the syntax (a constructor of `Content`, a literal).

**What it costs is open.** `met` would read the type expected of every
node with a type of its own, not only of a word. So a node's decision
waits for its type expected where today it does not. The cause's note
says reading it there "brought back waits that cost 45% more". The frame
removes the choice per node, but not that wait. That cost is measured
first when it is built. The way Lean and Coq take, to unify first and
coerce only where unification fails, is the other way to write it. Here
that would be an attempt per meeting.

### The other reads of presence

Three more rules read a hole settled only to ask whether anything
decided it: "not proved" (`decided.rs`, `not_proved`), the table's
"rests on" (`table.rs`), and `Taught`'s check of a hole the pair told
(`unify.rs`). Each pays a freeze where the hole holds a value. Each is
`known_by::<ItsKind>(acting, head(hole))` at its own stage. A class
that holds a value with no head is frozen at step 1, as today. So
`settled_value` keeps one use, the value read settled, and the test of
presence has one way.

## 3. What can no longer be written wrong

| What | What stops it |
|---|---|
| A choice posted for every reader, taken at a barrier though what it waited for came | There is no choice. The frame exists while its body runs, and a barrier sees it only where the body still waits |
| A default taken at a point that reads the order | Only a barrier cuts a frame, at the frame's stage, after the reads of a value and every earlier stage |
| An absence read in propagation (`hole_as_it_stands` in `content_argument`) | The absence is the frame's `None`, a barrier's answer. The rule reads a head in the body |
| A second run that decides what the reader decides, and must agree with it (`AsWritten` beside `met`) | The reader goes on itself. One run decides the node |
| A test of presence that freezes (`settled_value(..).is_some()`) | `known_by` of the head, a threshold read |
| Two kinds at one stage, a choice and a fallback | The listing counts both, and refuses it when it is built |

What is not stopped:
- A body that writes what is right only if the body completes. The cut
  drops the body and keeps the write. In `met` the body's writes are the
  node's own typing, which its check writes anyway.
- Naming the kind of another stage. The kind is the language's
  precedence, which the writer states, as a choice's stage is today.
- A body that opens an attempt or a round. Its frame waits for that
  group to end, as any run does (`attempt_in_the_body`). `met`'s body
  is to be checked for none.

## 4. Cost

**Measured, the model.** These are the programs, against the same need
written today as a choice that reads its hole settled. The counts are
the model's (`barriers`: the barrier decisions over every state).

| Need | Today | With the frame |
|---|---|---|
| the read answered in propagation | 2 decisions, answer 3 | 0, answer 3 (`known_before_any_barrier`) |
| the read never answered | 3, answer 4 | 1, answer 4 (`not_known_at_its_stage`) |
| the default meets a conflict a later stage avoids | 5, answer 3 | 1, refused (`fallback_is_no_trial`) |

**Predicted, the library**, from the trace at f5a97a8a (running pass):

| | Today | With the frame |
|---|---|---|
| barrier decisions | 56,663 | 40,157 for `met` (−16,783 +277); 39,278 with `say` too (−1,758 +879) |
| steps | 3,198,810 | about 3,182,000 (−0.5%) |

The steps: each decision is a step, and each `AsWritten` run takes at
least two task steps (its settled read answered, its return). The frame
adds two (enter, return) for each of the 9,402 meetings. What the steps
do not show is a decision's census of its block, run before each
decision. That is read in instructions, when it is built.

The rise fe873575 measured (29,753 to 50,105 decisions) was taken before
`SAID` and `DEFAULT` met. It is not comparable with 56,663.

**Space.** A frame is one entry on its run's stack: the kind and the
questions open. It holds no copy of the run. A cut drops the frames
above it.

## 5. What `EngineStatements.v` must restate, and what the search checks

- Layer 1:
  - `barrier_reads_wait_for_a_barrier` gains frames: no propagation step
    removes an open frame but by its body's return
    (`frames_close_by_their_body`). In the model this holds by
    construction: `cut` is called only by `barrier_step`.
  - `reads_are_thresholds` and `alike_steps_alike` stand. `KnownBy` is
    no read, and `task_alike` compares stacks whole.
- Layer 2:
  - New, `frames_cut_in_order`: a barrier cuts a frame of `a` only where
    `reads_first` is false, and no choice, no ready choice's run and no
    staged read before `a` is left inside the group.
  - `decision_reads_the_stable_state` and `decision_waits_for_no_one`
    read `barrier_step` and stand as written. The search checks them on
    the new order.
- Layer 3: `holds_to_end_kept_last` is restated, "no choice left"
  reading open frames too (`choices_left`).
- Layer 4: `explanation_is_the_run`, `roots_order_free` and
  `conflicts_placed` stand. A cut rests on what the barrier read, as
  "not proved" does.
- The proofs over `step_task`, `back_to`, `writes` and the frames
  (`EngineLayer1.v`, the fixed point's items) are repaired for one verb
  and one frame. The trial did not run `scratchpad/proof/check.sh`.

**The trial.** `reads/model.patch` applied to a copy, and the whole
search run (`MODEL=1 holes.sh`): the 230 programs of the reference, the
11 new ones, 5 written for the comparison in section 4 and not kept, and
200 drawn. Every program ends as marked in every order.
57,088 pairs were checked for local confluence, and no state was ill
formed. Every statement of the set held. One tally outside the set, "a
group's own step still ready", breaks 16 and 4 times in
`makers/two_attempts_and_frame_make_hole`. The base model breaks it the
same 16 and 4 times. The model of every program already in the
reference, named or drawn, is byte for byte the same.

## 6. The programs

They are in `luminus_machine/tests/reference/programs/known_by/`, with
their models. The search writes `(known-by CODE BODY v FOUND OPEN)`; the
frame's stage is the code's: 91, 93 and 95 name the stages 1, 3 and 5,
between the kinds of choice, which take 2, 4 and 6.

| Program | Mark | Decisions | What it holds |
|---|---|---|---|
| `known_before_any_barrier` | answer 3 | 0 | a body propagation answers costs no decision |
| `not_known_at_its_stage` | answer 4 | 1 | nothing tells the hole: "not known", and the run goes on |
| `earlier_choice_tells_first` | answer 3 | 2 | a choice of an earlier stage is taken before the cut |
| `later_choice_after_the_cut` | answer 4 | 3 | the cut comes before a later stage, whose choice is then given up |
| `value_read_before_the_cut` | answer (next 3) | 1 | a read of a value is answered before any stage |
| `two_frames_by_place` | answer 3 | 1 | two frames of one stage, by the place of their runs |
| `cut_inside_a_trial` | answer 4 | 3 | a frame inside a trial is cut by the trial's barrier |
| `question_dropped_with_the_body` | answer 5 | 1 | a question's run inside the body is dropped with it |
| `writes_stand_after_the_cut` | answer 3 | 1 | what a dropped body wrote stands |
| `attempt_in_the_body` | answer 5 | 2 | a body waits for an attempt it opened, then is cut |
| `fallback_is_no_trial` | refused | 1 | what goes on from "not known" is no trial: its conflict refuses the block |

## 7. Risks

- **The fallback is no trial.** A default that meets a conflict refuses
  the block, where today's `AsWritten` trial was given up and a later
  stage could still decide. No block of the library stands by that. The
  thirteen that give an `AsWritten` trial up are refused today. Their
  errors may move: the root becomes the conflict the fallback met, where
  today it is a stuck read resting on the given-up trial.
- **A dropped body's writes stand.** This is safe where the body writes
  only what its question writes anyway, as `infer` does.
- **A body that opens an attempt waits for it.** If the attempt waits on
  what only the frame's "not known" would bring, the attempt is refused
  as stuck after every stage, and only then is the frame cut. If `met`'s
  body opens one, the build finds it in the trace.
- **Cause 9 at `met`** makes every meeting read its type expected. The
  frame bounds the wait at the meeting's stage, but the wait is there
  until a barrier comes.
- **The engine.** The census reads, for each task, its least open frame
  beside its settled read. That is one scan of the stack per waiting
  task, and only where a block has no task that can step.

## Settled with the user

1. What goes on from "not known" is a plain continuation, not a trial.
2. What a dropped body wrote stands.
3. The other reads of presence (`not_proved`, the table's "rests on",
   `Taught`'s check) are frames.
4. Cause 9: what reading the type expected of every node costs is
   measured; where it is high, the route Lean and Coq take.
5. Added by the user: one mechanism. The settled read by stage is a frame
   around one read, so there is one way to say "not known by my stage".

## What building changed

- **One mechanism: the settled read is a frame around one read.** The
  user asked that the settled read by stage (f7f9dafc, d3dc2002) be a
  frame, so there is one way to say "not known by my stage". A settled
  read (`settled`, `SettledValue`) now answers only a value, frozen at a
  barrier; where the class holds none it waits, and a frame around it
  says "not known". The barrier's two "not proved" (a choice's run's,
  and any other run's after the facts read whole) go: what is staged is
  frames alone. The frame names its stage (`Until`): a choice's run names
  its own choice, so it reads by the stage it read by before, ordered as
  before (`choice_before` of the reader's choice, then `run_before`); a
  run that is no choice's names the stage after every choice
  (`Stage::LAST`, which no kind takes now: `NotProved` moved from it to
  12); a kind of fallback names its own (`Meeting`, 1). A
  rule cannot say "my stage" without naming it, since `Acting` holds no
  action, so it names it.
- **Stages, spread in the search.** The engine's listing refuses a kind
  of fallback at a choice's stage, so the search's codes take apart
  stages: choices 2, 4 and 6, the frames' codes 91, 93 and 95 the stages
  1, 3 and 5, and 99 the stage after every choice. Only the order counts:
  every model of the reference is as it was but its counts, below.
- **The said value is no frame.** Built as a frame (`ValueSaid`), it went
  at the rebase with `SayValue` itself: names beside the type (B) said a
  node's type with no write-back, so no question says a value where none
  writes one.
- **The models that moved, by counts alone.** 38 programs that read
  settled count one more step (the frame's entry), so more states and,
  where blocks interleave, more barrier decisions counted over states
  (`three_blocks_read_settled`: 243 to 300). Every ending, settled hole,
  explanation and root is as it was.
- **A frame's body goes on in the run's own names.** It was named as a
  question's rule is (`0 :: name`), and an attempt at the body's first
  step was then taken for the block's try (`attempt_in_the_body`, found
  by the search's `answers_where_the_run_does`).
- **The proofs.** The verb has its fixed-point file (`fixpoint/KnownBy.v`,
  its four parts proved), the assembly and `alike_steps_alike` take its
  case (`alike_steps_alike_known_by_given_holds`, proved), and the case
  splits over the verbs and the frames take one more each.
  `frames_cut_in_order` is stated and checked by the search (452 times
  over the reference); `holds_to_end_kept_last` reads open frames among
  the choices left. `scratchpad/proof/check.sh` builds.
- **The reads of presence keep a settled read, in a frame.** A `head`
  read of a hole its rule decides waits for the rule's decision, where a
  settled read answers any value its class holds, so `not_proved`, the
  table's "rests on" and `Taught`'s check read settled inside a frame of
  their own choice: their meaning is as it was, and they pay a freeze
  where the hole holds a value. They run on rare paths.
- **`met`'s body hands back how the node meets its type** (`Meets`), a
  datum, as a frame's body hands back a datum or a datum or a refusal
  (`Through`).
- **Cause 9.** Reading the type expected of every node in `met`, inside
  the frame, was measured: the library's check took 357×10⁹ instructions
  where it took 271×10⁹ (+32%), with 1,325 more barrier decisions, and
  one block fewer stood. That is the wait the cause named, so it is not
  taken. The binder keeps its rule, the route Lean and Coq take: the
  argument's type is read with no type expected, as unification reads it
  first, and only where nothing gives it a head once every choice is
  taken does only this place fix it, and the value is its
  `.Initialized` (`memory.md`, Cells). That is a frame after every
  choice, in place of the read of whether the type stood as a hole,
  which read an absence in propagation. `update` and the blocks over it
  stand (826 to 856). A `T` where a `Content(T)` is expected as a block's
  value (`memory/contents` 10) is still not written: writing it wherever
  a value is expected needs the node's check to coerce where its
  comparison fails.

## The cost, measured

The library checked once in the engine's order (`LUMINUS_MEASURE`), the
base 4df256c7 against the frame without cause 9, then the tip.

| | Base | Frame | Tip (with cause 9) |
|---|---|---|---|
| blocks that stand | 826 | 826 | 856 |
| the process | 259×10⁹ instructions | 271×10⁹ | 276×10⁹ |
| the engine's runs | 221.1×10⁹ | 229.7×10⁹ | 233.6×10⁹ |
| barrier decisions | 61,565 | 41,136 | 42,817 |
| steps of the running pass | 3,271,044 | 3,252,412 | 3,369,834 |

Split between the 816 blocks that stand in both and the 346 refused (and
explained) in either, base against the frame:

| | Stand in both | Refused |
|---|---|---|
| the engine's instructions | 126.2×10⁹ → 123.0×10⁹ (−2.5%) | 95.0×10⁹ → 106.7×10⁹ (+12.3%) |
| barrier decisions | 47,897 → 31,372 (−34.5%) | 13,668 → 9,764 (−28.6%) |
| running steps | 2,593,384 → 2,579,203 (−0.5%) | 677,660 → 673,209 (−0.7%) |

The rise is the explanations of refused blocks, chiefly the thirteen
whose `AsWritten` trial was given up: the as-written decision now meets
its conflict in the block's own work, which the explanation goes on past,
where the trial was given back and the block was stuck.
`read_cells_make_valid_array` alone went from 4.7×10⁹ to 19.3×10⁹, its
running pass shorter (12,299 steps to 11,665) and its explanation longer
(12,348 to 22,416). That an explanation costs ten times a run's step is
H's (`switch.md`).
