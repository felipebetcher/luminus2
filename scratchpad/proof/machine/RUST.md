# The machine in Rust: a proposal for the prototype

How `../Machine.v` becomes a Rust prototype, one definition for one
function. `ALGORITHM.md` says what replaces each scan of the machine and
at what cost. This file says the API a feature is written against, the
machine's types, the modules, what each step costs at run time, and
where the Rust has to differ from the machine. It is a prototype: it
does not replace the compiler's engine, and it lives beside the model
(`scratchpad/proof/machine/rust/`, on `nightly-2026-11-17`, rustc 1.102), not in
`compiler/`. Nothing is built yet.

## As the old prototype does

`scratchpad/store/engine.rs` is the model for the style:
- each question is a plain struct with its answer as an associated type;
- each piece is a plain struct, generic over its phase;
- rules are plain functions, composed into a language by types, so a
  language is one monomorphized type.

There is no macro, and nothing per step is dynamic. The prototype keeps
all of that. It writes its own code for everything, its structures
included, and copies no file.

## What a step may cost

The machine is a proof's reference: it copies lists and scans
everything. The prototype must run each step at the cost of what it
touches, and also:
- **No work done twice.** A task that waits is kept where it stands
  and taken up there. Nothing is run again to get back to where it was.
- **No copy but one.** A rule's state is copied in one place only: the
  first time a trial wakes a task of its frame. That copy is the rule's
  own state, at its exact size, and it is made once per trial.
- **No memory moved.** Frames, spaces and layers stay where they were
  made. Moving a space's contents is a pointer joined (union-find),
  never a copy. Tables grow in blocks that never move.
- **No allocation per step.** No `Rc`, no `Box`, no `dyn`. Values and
  names are interned where they are made. A task's scope, contexts,
  questions open and place are `Copy` handles into arenas of persistent
  lists, so keeping them for an asker or a trial copies a word.

## A rule is a coroutine

The old prototype's rule calls `cx.ask(q)?`, which runs the asked rule
on the thread's stack, so a rule that cannot go on cannot be kept where
it stands. A coroutine can: the compiler turns the function into a
typed state machine of the variables live at each `yield`, and the
engine resumes it with each reply. It is `Clone`
(`#![feature(coroutines, coroutine_clone, yield_expr)]`), which a future
is not, even on nightly. A trial needs that clone: it gives its frame
back as it was, after the frame's tasks have stepped inside it.

A rule is written as a plain function marked `#[rule]`, with `.await`
where it hands the engine a request:

```rust
#[rule]
fn type_of_call(question: TypeOf, call: Call<Term>) -> Result<Type, Refusal> {
    let function = ask(question.of(call.function)).await?;
    require(question.of(call.argument), function.parameter).await?;
    Ok(function.result.given(value(call.argument)))
}

#[rule]
fn default_width(cell: Hole<Width>) -> Result<(), Refusal> {
    fill(cell, Width(64)).await
}

#[rule]
fn type_of_field(question: TypeOf, field: Field<Term>, cell: Hole<Width>) -> Result<Type, Refusal> {
    attempt(default_width(cell)).await.ok();
    ask(question.of(field.of)).await
}
```

**A request is a rule.** `ask(q)` is a small rule that hands the engine
one verb and reads the reply as `Q::Answer`. `attempt(body)` is a rule
that opens a space, runs `body` inside it, and closes it. `body` is any
rule, called as a function is. `.await` runs a rule inside the one that
awaits it, until it answers: each verb the inner rule hands out is
handed to the engine, and each reply is handed back to it. So the body
of an attempt or of a put is a call to a rule, or a rule written for it.
It needs no name of its own, and nothing lists it. Its state is part of
its caller's, and a trial that copies the caller copies it as well.

**`.await`, not `.yield`.** In Rust, `.await` runs an inner computation
to its end and suspends the outer one each time the inner one does. That
is what every request is. An attempt suspends its caller at every step
of its body, and a call to another rule as many times as that rule
waits. `.yield` hands one value out and takes one back, which only a
single verb does. Where a request is one verb, `.await` costs the same
as `.yield`.

`#[rule]` turns the function into the coroutine
(`-> impl Rule<Return = …> { #[coroutine] move |_: Reply| { … } }`). It
turns each `request.await` into the loop that runs the inner rule and
yields each of its verbs. The answer is the inner rule's `Return`, so it
is typed by the question at compile time: binding an answer to the
wrong type is a type error, at the line of the `.await`.

The macro is about seventy lines of `proc_macro`, with no outside crate.
It reads the signature and finds where the expression before each
`.await` starts (a path, calls, fields, methods). It was tested on
nightly-2026-11-17:
- a rule asks a question and attempts a body that is another `#[rule]`
  function;
- the attempt commits, or its space fails and the rule gets a refusal;
- `?` returns a refusal;
- the rule is cloned while it waits and resumed after with another
  reply;
- a wrong binding fails to compile at its line.

The rule of the test, with its attempt's body inside it, is 48 bytes.

## The API a feature is written against

The verbs are the five of Design.v. Each is a function that makes a
typed request, and `.await` sends it:

| Design.v | Rust | What it does |
|---|---|---|
| `Ask (Ruled q uses)` | `ask(question).await -> Result<Q::Answer, Refusal>` | the answer of a question a rule answers |
| `Ask (AtLeast f v)` | `at_least(fact, value).await` | goes on once the fact holds at least the value |
| `Ask (Final f)` | `final_value(fact).await -> F::Holds` | the fact's final answer, once it has one |
| `Ask Depth`, `TypeAt`, `ValueAt`, `KnownAt`, `InForce` | `ask(Depth)`, `ask(VariableType(level))`, `ask(VariableValue(level))`, `ask(VariableKnown(level))`, `ask(InForce(slot))` | readings of the rule's view, as questions the engine answers |
| `Ask (NewCell Hole)`, `Ask (NewCell Name)` | `hole().await -> Hole<T>`, `symbol().await` | a cell to fill once; an identity that holds no value |
| `Tell (Owned …) v`, `Tell (Made c) v` | `tells.tell(value).await`, `fill(hole, value).await` | the block's fact grows by its join (through the capability the rule was given, below); a hole is filled |
| `Check q us a` | `require(question, answer).await` | the question must have this answer: now, when it can, or when its stage chooses |
| `Put p body` | `under(change, body).await` | the body runs with the scope or contexts changed, and they come back after |
| `Attempt body` | `attempt(body).await -> Result<T, Refusal>` | the body runs in a space of its own; a conflict in it is a refusal, and it leaves nothing |

A change of scope (`ScopeChange`) is one of `Bind(type)`,
`Define(type, value)`, `Refine(level, value)` and `Enforce(slot, value)`,
which `InForce(slot)` reads.

A question and a fact are declared as types. `Value` is what a type must
be for the engine to hold it, as an answer or as what a fact holds: it
is copied, compared and hashed, and the engine interns it, so two equal
values are one `ValueId`.

A question and a fact are declared as types:

```rust
pub trait Question: Copy + Eq + Hash + 'static {
    type Answer: Value;
    /// How the rules that name it answer: the most precise one, or every one joined.
    const LAW: Law;                                      // Law::Override | Law::Contribution
    /// When it runs: propagation, or a later stage that chooses.
    const STAGE: Stage = Stage::PROPAGATION;
    /// Two answers given to it, joined; None refuses.
    fn join(first: Self::Answer, second: Self::Answer) -> Option<Self::Answer>;
    /// What every answer must pass, whichever rule gave it.
    fn admits(_: Self::Answer) -> bool { true }
    /// What it assumes of itself where answering it asks it again.
    fn assumption(self) -> Option<Self::Answer> { None }
}

pub trait Fact: Copy + Eq + Hash + 'static {            // a fact a block owns, by its form
    type Holds: Value;
    fn join(old: Self::Holds, new: Self::Holds) -> Option<Self::Holds>;
    fn is_final(value: Self::Holds) -> bool;
}
```

The law's two names are the two capabilities it gives (README, "How far
least holds"): one rule overrides the less precise ones, or every rule
contributes.

A feature is a type that implements `Feature`, and the function that
adds what it owns. Each question, fact and kind names its owner
(`type Owner`, `Unowned` by default: the language's own). The function
is given the listing as the feature sees it, `Within<Ft, _>`:

```rust
pub fn pairs(rules: impl Rules) -> impl Rules {
    rules.feature::<Pairs, _>(|pairs| {
        pairs
            .rule_for::<Pair, _, _, _>(pair_size)   // any question, for its own kind
            .contribute(pair_notes)                  // a question whose law is Contribution
    })
}
```

`Within` takes:
- `rule` and `guarded` for its own questions;
- `rule_for` for any question, about its own kinds;
- `contribute` for any question whose law is `Contribution`;
- `fact` for its own facts;
- `tells`, the capability to tell one of its own facts.

`Rules` outside every feature takes only what is `Unowned`.
`rules/src/listing.rs` holds a `compile_fail` doctest for each refusal.
`rule_of` of `rules/DRules.v` (rank, guards, contributions as
requirements) is written once, over `Rules`. A feature that names no
rule for a question changes no run of it (`extension_design`,
`machine/tests/features.rs`).

## What is refused when the language is compiled

A feature that breaks a rule of the design should not compile. Three
sources show how a plain function becomes a typed handler, and where
each catches what is wrong.

**Axum, read** (`axum` 0.8.9 and `axum-core` 0.5.6, from the cargo
registry):
- `Handler<T, S>` is implemented for every `F: FnOnce(T1, …, Tn) -> Fut`
  of up to 16 arguments, by `macro_rules! impl_handler` run over
  `all_the_tuples!`.
- Each argument must be an extractor (`FromRequestParts`), and the last
  may take the body (`FromRequest`). So which argument may stand where
  is a trait bound.
- A marker type parameter `M` keeps the impls for two arities from
  overlapping.
- `#[diagnostic::on_unimplemented]` puts a message on `Handler`
  ("Consider using `#[axum::debug_handler]`") and one on
  `FromRequestParts` ("Function argument is not a valid axum
  extractor").
- `#[debug_handler]` is an attribute that asserts each argument apart,
  so the error points at the argument, not at the whole router.

**Bevy ECS, read** (`bevy_ecs/src/system/function_system.rs` whole;
`system_param.rs` in part, through a fetch):
- A system is a plain function: `SystemParamFunction<Marker>` is
  implemented by `all_tuples!(impl_system_function, 0, 16, F)`, with the
  marker `fn(P1, …) -> Out`.
- `#[diagnostic::on_unimplemented(message = "`{Self}` is not a valid
  system")]` is on that trait.
- Each parameter (`Query<&mut A>`, `Res<B>`) declares what it reads and
  writes (`init_access`). But a conflict between two parameters is
  found when the system is initialized, at run time: it panics with
  `error[B0001]`.
- `#[derive(SystemParam)]` bundles parameters into one.
- A plugin is a function that adds to the `App`.

**The old prototype, read** (`scratchpad/store/engine.rs`):
- `App::answer` and `App::by_parts` take a rule `Fn(Q, N, &mut Cx) ->
  Got<A>`, where `N` is the pattern the subject must match.
- A rule of a question that hands its piece back returns the piece
  with each part's answer in place (`Pieced`), so a part it forgot does
  not compile.
- `Rules::SOUND` is a constant evaluated where the language is used. It
  walks the listing (`LISTED`, a chain of `&'static` nodes) and does not
  compile where two rules answer one question of the law `One` for the
  same kinds. Being evaluated after monomorphization, it fails at
  `cargo build`, not at `cargo check`. Session #1031 found that its
  message is a single line of 15,115 characters that does not name the
  rule.

What applies, by what the design asks to be checked:

| The design asks | Refused how |
|---|---|
| a rule answers what its question answers, about a subject of the right kind | its signature: the question, the pattern and the return type are types; `Rules::rule` binds them (`F: RuleFunction<Marker>`, as Axum's `Handler`) |
| a rule names only its feature's kinds and tells only its feature's facts (README 20) | each question, kind and fact names its owner (`type Owner`). `Within<Ft, _>` bounds what a feature adds by `Owner = Ft`, and gives `Tells<Fa>`, the capability to tell a fact, only for its own facts (as Bevy's `ResMut<T>`). Bevy checks access at run time because its world is dynamic. Here ownership is a static relation, so it is a trait bound (`E0271`). A contribution to another's question is a const assertion on its law (`E0080`) |
| a question of a later stage is chosen, never asked (`not_yet`) | at run time, as Machine.v: the ask is refused with `LaterStage`. The stage is the question's value's (`Question::stage(self)`), so one type may hold questions of more than one stage, as the corpus's language does |
| a fact told by more than one block has a join that never refuses (README 23) | no fact is shared: Machine.v gives each fact one teller, its block, and another block's tell of it fails as a conflict |
| a guard reads only final facts or questions of the first stage | `Guard` is sealed, and its only forms are `by_fact` and `by_question` (`rules/DRules.v`, `guard_by`): one read, then a test that is a plain `fn` of what was read. That the question is of the first stage is checked at run time, as above |
| a rule that hands back its piece forgets no part | the machine has no pieces; the count of uses carries the uses in answers (`machine/tests/count.rs`) |
| one precision per pattern under `Override` (README 19) | a constant over the listing (`SOUND`), at `cargo build`. Its message names the question and the two rules: `#[rule]` gives each its path as a constant, and the message is put together in a constant buffer (tried: `two rules answer `TypeOf` for the same kinds: `type_of_call` and `typing::call_again``) |
| a contribution's join leaves its unit unchanged; the join's laws | not checked. A contribution's join starts from the first answer, so it has no unit; that the order of the features changes nothing rests on the join being commutative and associative, which `machine/tests/features.rs` shows on one case |

For the errors to point at the rule, `#[rule]` also emits one assertion
for each parameter, as `#[debug_handler]` does. Each trait the author
meets (`Question`, `Fact`, `Value`, `Rule`, the capabilities, the patterns)
carries a `#[diagnostic::on_unimplemented]` that says what the author
did wrong in the words of the design.

**Where a rule's frames live.** The listing gives each rule a table of
its own coroutine type, and a frame is that rule's kind with an index
into it. So every frame is stored at its own size: there is no sum of
all the rules, as large as the largest, and nothing to match down.
Starting and resuming go through a static table of functions by kind,
filled from the listing in a constant. Session #1031 measured this form
(report `f_73l4m3zq3n`): it compiles in about a second at the size of
the real compiler. A chain generic over the kind costs tens of seconds.
At run time the chain compiled to a jump table as fast as a `match`.
Only a rule of a question has a table. A rule that is only awaited (the
body of an attempt, a part of a rule written apart) lives inside its
caller's frame.

## The machine

The names are chosen for what each thing is. The machine's names are
in the last table.

- A **space** is the machine's group: a part of the run with its own
  layer of the store, as in Oz. It is the root, a block's, a block's
  try, an attempt's, a trial's or a round's.
- A space **commits** into the space around it where Machine.v
  `keep`s, and **fails** where Machine.v `drop`s.
- A **choice** is a requirement of a later stage, chosen once nothing
  else can move (Machine.v's item).

```rust
pub struct Machine<R: Rules> {
    rules: R,
    frames: R::Frames,            // a table for each rule's coroutine type
    tasks: Tasks,                 // each task, the interior it stands in, its state
    spaces: Spaces,
    interiors: Interiors,         // what stands directly in each space (below)
    facts: Facts,                 // a hole's maker; the tasks blocked on each fact
    runnable: Queue<TaskId>,
    ready: Queue<SpaceId>,        // spaces that may take their own step
    verdicts: Verdicts,           // a block with a verdict has left
    failures: Failures,           // what each block's try met; no step reads it
}

pub struct Task {
    top: FrameId,                 // the rule asked last; each frame knows the one below
    context: Context,             // scope, contexts in force, questions open, place, stage: handles
}
pub struct FrameId { kind: Kind, index: u32 }
pub struct Frame {                // beside the coroutine, in its rule's table
    below: Option<FrameId>,
    returns_to: ReturnTo,
}
pub enum ReturnTo {
    Asker { question: Option<Asked>, context: Context },
    Body(SpaceId), Requirement(Asked, ValueId), Block(Block),
}

pub struct Space {
    origin: Place,                // where its body starts: orders choices, nothing else
    kind: SpaceKind,
    around: Interior,             // the space around is this interior's owner
    interior: Interior,           // what stands directly in it
    layer: Layer,                 // each fact's join of what was told in it
    answer: Option<Answer>,       // what its body answered
    ended_at: Option<Place>,
    waiter: Option<TaskId>,       // the task waiting for it, kept blocked
    counts: Counts,               // ALGORITHM.md "Stability"
    choices: Choices,             // an attempt's choices, by stage then place
    trial_requests: TrialRequests, // an attempt's tasks waiting to open a trial
    trail: Option<Trail>,         // a trial's: how to give its frame back
}
pub enum SpaceKind { Root, Block(Asked), Try(Block), Attempt, Trial, Round { asked: Asked, key: Key, assumed: ValueId } }
pub enum Failure { Conflict(FactId, ValueId), Unmet(Asked, ValueId), Refused(ValueId), Stuck(FactId) }
```

A task's frames are a list through the rules' tables. Asking a question
pushes a frame and answering pops it, and a frame never moves while it
runs. A frame that has ended frees its slot, and the next frame of the
same rule takes it.

## Where the Rust has to differ from the machine, and why

Each is a replacement in the sense of `ALGORITHM.md`: the machine's
result, at another cost.

- **Interiors: where a thing stands.** The machine moves what is inside
  a space in three steps: a committed space into the one around it, a
  frame's contents into an opened trial, a committed trial back into
  its frame. Renaming every task and space moved costs what is directly
  inside, and choices made one after another open trials inside one
  another, so that cost would be paid again for each. In Rust a task or
  a space holds the `Interior` it stands in, and each interior has one
  owner. Committing a space joins its interior into the outer one
  (union-find, the inner linked under the outer). Opening a trial gives
  the frame's interior to the trial and gives the frame a new one that
  holds only the trial. Each interior keeps a linked list of its
  members, so a union is O(1) and clearing walks only what it drops. A
  hole's maker is the interior it was made in, so the machine's `made`
  lists are not needed.
- **Setting aside: a trail.** A trial opens in a ready frame, and the
  machine's stability says nothing outside the frame can write inside
  it until the trial ends. So the trial copies nothing when it opens.
  Every write inside the trial goes through one function that logs how
  to undo it in the trial's trail (the trail of the WAM, Warren 1983).
  For a frame of a task set aside, that is a copy of its coroutine, made
  the first time the trial resumes it. Failing undoes the trail, newest
  first: each copied frame goes back into its slot, which gives the
  frame back as the machine's `Saved` holds it. Committing drops the
  copies, or links the trail into the trail of the trial around it, if
  there is one, in O(1). The counts of the spaces around a trial are not
  logged: failing the trial takes away what it holds, and giving the
  frame back adds it again, as for any space cleared or made.
- **Waits are dropped lazily.** Each entry in a fact's list of blocked
  tasks carries the task's generation. A task that was dropped, or that
  changed state, leaves a stale entry, and a tell skips it and removes
  it, once.
- **Handles, with places beside them.** The machine finds a group by its
  name; Rust finds a space by `SpaceId`, and keeps its origin only to
  compare places.

## Costs at run time

`ALGORITHM.md` gives the cost of each step in the number of spaces `d`
around it. On top of that, the prototype pays:

| Step | Cost |
|---|---|
| a verb that goes on | one resume of the coroutine; no allocation |
| `ask` of a rule | a frame in its rule's table (a slot reused); the key interned, O(the view) |
| `under` | a change of the task's context: a node of the arena, and a handle kept for the way back |
| a read that waits | one entry in the fact's list; woken only by a tell of that fact |
| a trial opened | O(1) |
| a frame woken inside a trial | a copy of that frame, at its size, the first time only |
| a trial failed | O(what it wrote): each copied frame put back, each layer entry undone |
| a trial or attempt committed | its layer merged into the one around, O(its facts · d); its interior joined, O(1) |
| a space failed | O(what it holds), which is dropped |

## Features apart from the engine

Every feature of the kernel or of the elaborator is a crate that sees
only the API, never the machine. The crates:

| Crate | Depends on | Holds |
|---|---|---|
| `structures` | | the tables, maps, interning, arenas, queues and heaps every other crate uses |
| `rule` | | `#[rule]` |
| `rules` | `structures`, `rule` | the API a feature is written against: the verbs as rules, `Rule`, `Question`, `Fact`, `SharedFact`, `Value`, `Feature`, the capabilities, the listing (`Rules`, `Language`, `SOUND`) |
| `machine` | `structures`, `rules` | the engine: it runs any listing, and knows no feature |
| a feature (`typing`, `levels`, `uses`, …) | `rules`, and the features whose questions it asks or whose kinds its rules name | its questions, facts, kinds and rules, and the function that adds them |
| `languages` | `machine`, the features | `Kernel` and `Elaborator`: which features each lists |

A feature crate cannot name the machine, because it is not among its
dependencies, so no rule can reach into the engine. What a feature uses
of another is the questions it asks, and that dependency is written in
its `Cargo.toml`.

Adding a feature is a new crate and one line in each language that
takes it. Editing one recompiles that crate and `languages`, where the
listing is monomorphized. #1031 measured about a second for each place
that walks the listing.

What keeps two features from meeting at run time:
- the design's `extension_design`: a feature that names no rule for a
  question changes no run of it;
- the bounds of "What is refused when the language is compiled": a rule
  names only its feature's kinds and tells only its feature's facts;
- `SOUND`: no two rules answer one question for the same kinds.

A rule is written once for both the kernel and the elaborator, as the
old prototype's rules of typing are written once over `Typing`. Where
the two differ (the kernel confirms what is there, the elaborator
writes it), the rule is generic over the language's question.

## Modules of the `rules` and `machine` crates, one for each section of Machine.v

Each module starts with the algorithm, its cost and its source. Where
the machine has a scan, the function has the body `ALGORITHM.md` gives
instead.

| Module | Machine.v / Design.v | Holds |
|---|---|---|
| `rules/verbs` | Design.v: result, question, put, prog | `ask`, `at_least`, `final_value`, `hole`, `symbol`, `Tells`, `fill`, `require`, `under`, `attempt`; `Rule`, `Verb`, `Reply`, `ScopeChange`, `Refusal` |
| `rules/declared` | Design.v: declared | `Question`, `Fact`, `SharedFact`, `Value`, `Feature`, `Law`, `Stage` |
| `rules/values` | `nat`, `cell_name`, `key_of`, places | `ValueId`, `Place`, `Cell`, `Hole`, `Symbol`, `Key`, `Context` |
| `rules/listing` | rules/DRules.v | `Rules`, `Language`, the frame tables, `rule_of`, `SOUND` |
| `machine/spaces` | "groups" | `Space`, `SpaceKind`; `chain`, `frame_of`, `attempt_of`, `seen_through` |
| `machine/store` | "the store" | `Layer`; `known`, `visible`, `tell_in`, `made_in_frame`, `made_within`, `made_around` |
| `machine/ending` | "a group ends" | `resume_waiter`, `clear`, `end`, `fail`, `conflict`, `commit`, `merge_layer` |
| `machine/task` | "the step of a task" | `Task`, `Frame`, `ReturnTo`; `step`, `enter_rule`, `restart_round`, `return_to`, `read_view`, `open_attempt` |
| `machine/stability` | "stability" | `Counts`; `stable`, `ready`, `deferring` |
| `machine/choosing` | `group_step` | `Choices`, `TrialRequests`; `stuck_inside`, `what_was_waited`, `step_space` |
| `machine/trail` | `saved`, `set_aside` | `Trail`, the one write function |
| `machine/run` | "running" | `Machine`, `run`, `conduct` |
| `machine/memory` | README "The memory over the machine" | records kept and taken again, the index of readers (stage 5) |

The machine's names, and the prototype's:

| Machine.v | Rust | Why the name changes |
|---|---|---|
| `group`, `gid`, `up`, `main`, `ends` | `Space`, `origin`, `around`, `answer`, `ended_at` | what each is |
| `Frame` (a kind of group) | `SpaceKind::Attempt` | it is an attempt's space |
| `frame`: `Back`, `MainOf`, `CheckOf`, `BlockOf` | `ReturnTo`: `Asker`, `Body`, `Requirement`, `Block` | what the task returns to |
| `held`, `seen`, `told_in` | `known`, `visible`, `tell_in` | what a space knows; what a task may read |
| `made_here`, `made_inside` | `made_in_frame`, `made_within` | |
| `keep`, `drop`, `cleared`, `ended`, `join_into` | `commit`, `fail`, `clear`, `end`, `merge_layer` | Oz's words for a space |
| `resume`, `again`, `back_to`, `step_task`, `attempted`, `reading` | `resume_waiter`, `restart_round`, `return_to`, `step`, `open_attempt`, `read_view` | |
| `stable`, `settled`, `deferring` | `stable`, `ready`, `deferring` | a settled space is ready for its own step |
| `item`, `opener` | `Choice`, `TrialRequest` | a task that asks its attempt to open a trial |
| `aside`, `saved` | `Trail` | |
| `said`, `met`: `Clash`, `Unmet`, `Gave`, `Waited` | `failures`, `Failure`: `Conflict`, `Unmet`, `Refused`, `Stuck` | |
| `group_step`, `conductor` | `step_space`, `conduct` | |
| `NewCell Name` | `symbol()` | an identity that holds no value |
| `law_of`: `One`, `Every` | `Law::Override`, `Law::Contribution` | the capability each gives |
| `passes`, `assumed` | `admits`, `assumption` | |
| `Check` | `require` | |
| `prog` | `Rule` | a rule of a question and the body of an attempt are one thing: a rule |
| `Put`, `Context` | `under`, `Enforce` | `InForce` reads what `Enforce` puts |
| the six reasons | `NoSuchVariable`, `Conflicted`, `AlreadyKnown`, `AsksItself`, `LaterStage`, `NotAdmitted` | |

## The compiler's levels and count of uses, on the machine

What the compiler's kernel does today, read from
`luminus_kernel/src/rules/level.rs`, `count.rs`, `replay.rs` and
`writer/ranks.rs`, and from session #1036's catalogue of what the
kernel and the elaborator ask of an engine:

- **Levels.** A rule asks for a fact `lower + steps <= upper`
  (`Run::fact`). The kernel checks a table of ranks the block states,
  with no search: one lookup per edge (`check_table`, the feasible
  potential of difference constraints). The writer finds the ranks as
  the facts come (`ranks.rs`, Bezem and Coquand's forward reasoning with
  loop detection, as Rocq's `loop_checking.ml`). Each fact is judged
  against the facts before it, and a comparison chooses its path by the
  answer. #1036 found this the one step of the kernel whose verdict
  follows the order of the walk: `a_first.lus` is refused,
  `b_first.lus` admitted.
- **The count of uses.** The rules of typing log events, O(1) each.
  `Check::settle` replays the log of a member once, when it is whole,
  in source order: one walk of the paths, and analyses at fixed hooks
  (`closed`, `runs`, `uses`, `region`, `compiled`), as rustc's borrow
  checker runs its three. During the walk, a search asks what is left of
  a value used once (`spent`), in O(the local's uses), and the replay
  checks the answer.

On the machine:

| What | How | Result | Cost |
|---|---|---|---|
| the kernel's check of levels | the ranks are a certificate: final facts of the block, stated before the walk. A level fact is a requirement that reads two final ranks | the same as `check_table`, in every order | O(d) per fact, against O(the path's depth) |
| the writer's search for ranks | each rank is a fact that only grows (join: max). Each edge is a rule that waits for `at_least(lower, r)` and tells `upper` `r + steps`. A cycle is a rank that passes the bound of the block's levels, which the rank's join refuses | the least ranks, the same in every order. Whether two calls of one definition are one, with their level equalities, is a choice of a later stage: tried once propagation has settled, failed where the equalities close a cycle, and then the calls unfold. The certificate states which mentions are one, and the kernel reads it | the edges leaving each level raised, as Rocq's; a cycle costs up to the bound |
| the count of uses | the events travel up as answers (README, `told_is_forced`): a rule of typing hands back its piece with each part's answer (`Pieced`). Once the member's rule has answered, its tree of answers is complete, in source order, and the count is one walk of it, with the same analyses at the same hooks | the same as the replay | O(the events), as the replay. A part that waited is a task that answers later, in its place, so no splice is needed |
| `spent` during elaboration | a choice of a later stage: it reads the uses so far once nothing else moves, and the walk at the member's end checks it | the same: a guess the replay checks | O(the local's uses) |

**The verdict of `a_first.lus` and `b_first.lus`: both stand.** The two
programs differ only in where `m: F(Natural) = n` stands. It compares
`Same@v(Natural)` with `Same@u(Natural)`, two calls of one definition
whose arguments are one. Their levels:
- `a: Type = F(S)` asks `a + 1 <= param(u)`;
- `Same`'s own body asks `param(u) <= result(u)`;
- `inside: S = G(Natural)` asks `result(v) <= a`.

Making the two calls one adds `result(u) = result(v)`, which closes a
cycle. Unfolded, both are `Natural`, and nothing is asked.

`language/theory.md` (Universes) says two such calls are one where
their levels are equal, "only otherwise do they unfold", and "a block's
levels are the least that refuse no program". Levels exist that
refuse nothing: those of the unfolded comparison. So the block stands.
The compiler today refuses `a_first.lus` (LUS2006) only because it
makes the calls one before the other two facts are known, and then
cannot take it back. On the machine, making them one is the choice of a
later stage described above. It is tried after both facts, in either
order, fails, and the calls unfold.

**What the cost doesn't show is the constant.** The kernel walks
directly, one call per node: #1028 measured about 4 ns per node, and
#1034 holds a baseline written directly. On the machine each ask is a
request, a frame pushed and popped, a key interned and, from stage 4, a
record looked up. The bounds are the same, but the constant is not
known. The way to know it is to port one member's typing, its levels
and its count to the prototype and run it on the baseline's programs.
Until that is measured, "the same efficiency" means the same bounds.

## What checks it, smallest first

1. **The corpus.** `search/wide.ml` gets a `dump` mode. For every
   program it already runs (the counterexamples, the families, the
   seeded random draws), it writes the program in `lang.ml`'s syntax and
   the machine's `ending_of`, but only where every order of the machine
   ends alike. A Rust test reads the file and builds each program as
   rules of a test language. It runs them and compares verdicts, the
   owned facts in Root, and the failures sorted, which is the
   comparison `ending_of` makes. `cargo test` then needs no Rocq.
   Because the corpus holds only programs whose orders all end alike, a
   mismatch is a fault of the Rust, never of the machine's confluence.
2. **The audit, in tests only.** After every step it checks each
   replacement against the machine's scan: `known` against joining the
   whole chain, the counts against `stable_in`, the heaps against
   `least`, the interiors against the tree, a frame given back against
   one copied when the trial opened.
   It also checks the invariants of `rules/Invariants.v` that the search
   checks. A wrong count then fails at the step that made it, not at the
   end of the run.

## In what order

Each step ends in a commit on `explore/one-store`, once its check
passes. Each check is the smallest that proves the step. The step
names it.

One session builds it all, in this order, and nothing else writes to
`machine/rust/`. A subagent only reads and explores: the kernel's rules
to port at step 3, how a source solves a problem. Its work is isolated,
so nothing it does can meet the main line. The builds run one at a
time, beside no other heavy build.

**0. The ground.**
1. `machine/rust/`: the workspace of the crates below ("Features apart
   from the engine"), on `nightly-2026-11-17` (`rust-toolchain.toml`), with the
   compiler's lints. Check: `cargo test`, empty, passes.
2. `wide.ml dump`: each program of the quick check and its ending,
   where every order of the machine ends alike, written to
   `machine/rust/engine/tests/corpus/`. `dump.sh` makes it again from
   Machine.v. Check: `quick.sh` still passes; the corpus counts its
   programs, plain and not.
3. The corpus reader: it parses each program and ending, with no machine
   behind it. Check: every line parses, and is printed back as it was.

**1. The language.**
1. `structures`: tables in blocks that never move, the map, interning,
   the arena of persistent lists, the queue, the heap. Check: each with
   its own tests.
2. `rules/values`: `ValueId`, `Place`, `Cell`, `Key`, `Context`. Check:
   equal shapes give one handle; places compare in text order.
3. `rules/verbs`, `rules/declared` and `#[rule]`: the verbs as rules,
   `Verb`, `Reply`, `Question`, `Fact`, `SharedFact`, `Value`,
   `Feature`, the capabilities, `ScopeChange`, `Refusal`. Check: a rule
   resumes and answers, attempts a rule written apart, and its frame is
   cloned.
4. `rules/listing`: the listing by type, each rule's frame table, the
   static table by kind, `SOUND`. Check: each row of the table in "What
   is refused when the language is compiled" is a `compile_fail`
   doctest (no outside crate), and a feature crate that names `machine`
   does not build.

**2. The plain fragment (`ends_alike_plain`).**
1. `spaces` and interiors, `store`. Check: unit tests and the audit
   (`known` against the whole chain).
2. `task`: every verb at the first stage; `enter_rule`, `return_to`;
   the waits on facts.
3. `ending`: commit, fail, clear, conflict, `merge_layer`,
   `resume_waiter`; blocks and `conduct`.
4. `stability` and `choosing` for attempts, tries and blocks: commit,
   and refusing what is stuck.
5. The test language: `lang.ml`'s programs as rules. Check: every plain
   program of the corpus ends as the machine does, with the audit on
   at every step.

**3. Measured before going on.** One member's typing, its levels (the
ranks as a certificate) and its count of uses, written as rules, run on
the programs of #1034's baseline written directly. Check: the same
verdicts as the kernel, and the time per node beside the baseline's.
This tells whether the constant per ask is worth the rest. If it is
not, the structure changes before rounds and trials are built on it.

**4. Rounds, trials and choices.** The trail and the frames copied,
a trial's interior handed over, the heaps, `deferring`, rounds started
again. Check: the whole corpus.

**5. The memory.** Records, taken again where the README's rule allows,
and the index of readers. Check: the corpus run with reuse and without
ends alike, and the steps it saves.

## Risks to measure on the corpus, not assume

- **`d`.** `ALGORITHM.md` assumes spaces nest a handful deep. A trial
  whose body waits opens the next choice inside itself, so a frame with
  many waiting choices nests as deep as it has choices, and every O(d)
  walk then pays for that.
- **The waits checked again.** A blocked read is checked again at each
  tell of its fact. Its cost is the height of the fact's join, times the
  readers waiting on it.
- **Committing a layer.** It costs the facts told in it, joined one by
  one into the space around. A trial kept inside a trial pays it at
  each level.
