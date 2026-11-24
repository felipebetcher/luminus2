# The rules

What a feature is written against, and all it sees of the engine:

- `Value` and `ValueId`: every value the engine holds is a word it can be
  read back from; identical values give one word. A value has identity
  (`luminus_structures`, `Identity`) and need have no equality. A word has no order and
  only this crate reads it: a type made of numbers, handles and sets is
  made of the `Value`s this crate gives them, a pair among them, since
  the word of a handle is numbered by the order of the steps.
- `Question` (its answer, its law, how two answers join, what it
  assumes of itself, whether it is a block's, whether it restricts:
  `REQUIRED`, never asked), a function of what it reads, whose answer the
  memory keeps; `Action` (its stage: the first propagates, a later one is
  a choice), an effect, posted and run once in each space, which keeps no
  answer; `OrderOfRuns` (how the runs of an action are ordered among
  every run of the language, by what each holds: the place in the source
  a run stands at, then the kind, by where the language first lists it,
  then two of the kind by what they hold; every function that performs
  an action needs its kind to state it, so the compiler refuses a kind
  with no order); `Equation` (the action that takes apart two values of
  holes, which the engine posts where they meet at a hole, what a value's
  shape is, the value of a hole, and the order of values by what they
  hold, which decides the value a hole is settled at: a language declares
  one with `equation`)
  and `Fact` (what it holds, and how it is read, in its type: as it is
  told, `ReadAsTold`, or whole, `ReadWhole`, from the value it starts
  from). Each names the `Feature` that owns it. `Join` is how a tell of
  a fact joins, when it is final and whether it holds a hole, given the
  language's shared state: a fact's value may be a handle to what is
  interned there by its content.
- The verbs, as requests a rule awaits (`requests.rs`): `ask`,
  `require`, `post` (an action, run once in the space it is posted in
  and in each space inside it, a value posted there or in a space around
  running no more; in place where it can, apart where it waits; a
  refusal of it is a conflict), `any_filled` (goes on once one of several
  holes has a head, and says none; it names one at least), `as_they_are`
  (which of several holes lead to a value now, read in one step, for the
  unifier alone, which tells only what every later filling keeps), `hole` (made with what its maker
  says it is, its description, which `description` reads, and which
  lives and dies with the hole), `at_least`, `final_value` and
  `whole_value` (the reads of a block's fact, named by `owned` as a
  `BlockFact` typed by its kind: a threshold, the final value of a fact
  read as it is told, and the value of a fact read whole, which reads
  that nothing more is told, so it takes what acts), `lead` (the value that leads a hole's class, the
  first told, which follows the order: read only as a type the language
  declares a lead, `Leads`, which gives no form, so no term is written
  from it), `settled_value` (the value a hole is settled at, the same in every
  order, or none where nothing is left to give it one: it takes what
  acts; it, `as_they_are` and `any_filled` name a `Hole`, a cell that is
  one, so none waits on a name), `every_value` (runs a body once for
  each value of a hole's class, past and future, each as it joins, in a
  copy of the run, and goes on at once: it takes what acts, and reads no
  absence, since what each copy tells is read from a value the class
  holds, which only grows),
  `fill`, `symbol`, `under`, `attempt` (`attempt_in` names the `Order`
  its steps are taken in; a block's question names its try's,
  `Question::order`), and `Tells`, the capability to tell one kind of
  fact. `hole`, `fill` and `attempt` take what acts, `Acting`, which the
  engine makes only for the function of an action (`perform`) and the
  try of a block's question, which it hands the try's body: a question's
  function, given none, cannot act, and the verbs that act hold it, so `handed` builds none of them.
  `Acting::raw`, behind the feature `raw`, is for the machine's tests,
  whose raw rules act as `Machine.v` lets any task. `under` and `attempt` take a call and bracket it
  with the engine's verbs, in a frame of their own.
- What a language's rules share, `W`: handed to each rule by `&` as a
  parameter `world`, and `Shareable` (`luminus_structures`), so it holds
  nothing that changes behind a shared reference but an `Arena` or a
  `Kept`, which a rule adds to and cannot count. So no rule changes what
  another reads: what one rule tells another goes through the engine, as
  an answer or a fact, where the memory records it, a trial undoes it,
  and no order of the steps changes it. The world gives the runs of its
  rules where they keep what they freeze, the state each starts with,
  its fuel, and what one past it is refused with (`Runs`,
  `driving.rs`); `Kept` is a world that gives them nothing more.
- A rule is a `#[waits]` function of its question and the world, listed
  with `answer` or `answer_for`, or of its action, what acts and the
  world, listed with `perform` or `perform_for` (`Performed`, what the
  listing dispatches on beside a question: `Declares`), and the engine begins its call on a run
  of its own and drives it (`driving.rs`, the one driver): a step of the
  rule is the run taken up with a reply until it waits again, its frames
  kept as bytes of its own where it waits. A rule's own state is its
  own, and each frame of its run is `Copy` (`runs.rs`, `Frame`): a trial
  copies the run. The bound is `Copy`
  and not `Clone` because rustc's clone of a coroutine is unsound
  ([rust-lang/rust#152463](https://github.com/rust-lang/rust/issues/152463)):
  a local borrowed once and then moved out stays in the saved state at
  every later yield in its scope, and a clone there clones a value whose
  memory may be freed. A coroutine is `Copy` only where all it keeps
  across a yield is `Copy`, and a copy of the bytes of a moved value
  reads no memory of it, so no rule can be written in that shape. What a
  rule builds and keeps across its steps is in a `Kept` its world holds:
  an `Array`, a `Dictionary` or a `Boxed` value, each by a `Copy` handle
  with no equality, so where a value is kept decides no answer. A loop
  whose body awaits goes over `indices`, which is `Copy`. A rule's run holds the
  reference, so the shared state is made first, then the language, then
  the machine.
- The listing (`listing.rs`): a language is a `Language`, its rules,
  kinds of fact and equation kept flat, each behind what the engine asks
  of it, so listing a rule names no type of the rules before it. A rule
  is found by its place, a question's rules by the question's type; each
  rule keeps its frames in a table of its own (`Tables`), made where it
  first starts, with a copy of its function and guard. Its type carries
  only its keys (`KeySet`), what it must not hold twice, in a binary
  counter of trees that nests O(log n) deep, for the refusals below.
  `Listing` is what it holds;
  `Rules<'w, W>` runs it with `W` shared for `'w`, and each method that
  adds to a listing gives a `Language`. A listing starts
  from `Nothing` (nothing shared but the `Kept` of its runs) or
  `NothingIn::<W>::new()`. A listing
  over `W` runs in a larger world `Whole: AsRef<W>` once `lifted`: each
  rule, join and equation is given the part, and rules over `Whole`
  follow it. The choice of a rule is
  `rules/DRules.v`'s `rule_of`: a pattern of the subject, a guard, and the
  law (`Override` or `Contribution`). A block's question
  (`Question::BLOCK`) has one rule, given by `block`, which runs as the
  block's try, the one space where the block's facts are told; only a
  block's question names a block's fact (`owned`). So no tell of a
  block's fact can be written outside its try.
  What wraps a listed function (`Performs`, `Tries`) is a type generic
  over the function alone.

- The runs (`runs.rs`): where a computation waits in place. A
  `#[waits]` function gives a `Call`, which runs where it is awaited, on
  the frame stack of its thread; a request of the engine awaited in a run
  pauses it, and `drive` gives its verb with the run saved as bytes in a
  `Kept` (`Paused`), which `take_up` resumes with the reply, as often as
  it is copied. `drive` hands its `begin` the run's `Root` for every
  lifetime `'run`, so a run's lifetime is fresh and no caller chooses
  it; the root gives the run's `Region` and begins its call. A call's
  type names no run, so a call made before its run is begun in one
  (`Begins`), and a function no caller hands a region reaches its run's
  with `region()`. A frame is
  `Copy` and `Shareable` and lives for its call (`Frame`, `Run<'run,
  'frame>`), so it holds no owner, no cell and no borrow of a local.
  Between two `.await`s a body is plain Rust; what it keeps across one
  that is neither `Copy` nor a reference outliving the run is frozen in
  the run's region (`runs/region.rs`, `InRun`: `freeze`, `keep`, `own`,
  `with`, `freeze_each`), as `&'run T`, which no type outside the run
  can name; a list grown or a map changed across waits is persistent
  there (`runs/frozen.rs`: `FrozenArray`, `FrozenList`, `FrozenMap`, the trie of
  `luminus_structures::Trie` with its nodes in the region;
  `Chain`). A call whose result holds no borrow gives back what it froze
  where it ends (`runs/gives_back.rs`), decided by the types; the
  region of a run is dropped where it ends, and moves into the `Kept`
  where it pauses. A loop whose body waits
  goes over `loop_over`, a `Copy` iterator (`indices.rs`). A run carries
  one `Copy` value of its driver's, its state (`Region::state`), saved with
  it where it waits, and its fuel, one for each waiting call it begins:
  past it the run is ended (`Driven::Spent`), whatever its frames do.

What is refused when a language is compiled, each with a `compile_fail`
doctest: a feature that gives a rule to another's question, names
another's kind, or tells another's fact; a contribution to a question
whose law overrides; a guard that does more than one read and a test;
two rules of one question for the same pattern under `Override`
(`once`), and a second equation, each read from the keys the listing's
type carries; a rule of a block's question given otherwise than by
`block`; a block's fact named by a question that is not a block's; an
ask of a question that restricts (`Question::REQUIRED`).
