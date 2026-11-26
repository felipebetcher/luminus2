# The rules

What a language is written against, and all it sees of the engine. The
engine (`luminus_machine`) reads a language through one module of this
crate, `engine`, and a language never names it.

- `Datum` (`datum.rs`): every thing the engine holds (a question, an
  answer, an action, a fact and what it holds, a value a hole is told) is
  a datum, a fieldless enum or a structure of at most four fields, whose
  parts are numbers, flags, handles, sets and holes, each of a width in
  bits (`Word::BITS`), packed in order into one 64-bit word
  (`#[derive(Datum)]`, `luminus_rule`). This crate alone turns the parts into a word
  (`ValueId`) and back (`word_of`, `datum_of`), and no handle or hole is
  made from a number: a word has equality and no
  order, so the engine compares data and orders none. A datum is
  written for a person by `Debug`, where a hole prints its number only
  while the engine writes its trace (`engine::writing`). A datum wider than
  64 bits is refused when its word is made: it is interned in the world
  and its type holds the handle. `Hole::raw`, behind the feature `raw`,
  makes a hole for a test that reads values with holes and runs no rule. What crosses back
  to a reader that names its type is `Erased`, read as that type or as
  none. A hole (`Hole`, `DecidedHole`, and `Name`, a hole no rule
  tells, which a term holds where the language names something by its
  description) and the engine's refusal
  (`Refusal::TakenBack`) are made by the engine alone. What no rule of
  the listing applies to is refused with the listing's own refusal,
  `NoRule`, as `rules/DRules.v`'s `rule_of` refuses.
- What a language declares (`declared.rs`), per kind of thing: a
  `Question` (its answer, how two answers join, what it assumes of
  itself, whether it is a block's, whether it restricts: `REQUIRED`, never
  asked), a function of thresholds of what it reads, with its place
  (`Placed`), none where it is about no node of the source; an
  `Action` with its place (`Placed`), an effect, posted and run once in
  each group, which keeps no answer, ordered by structure since the name
  of its run holds it; a `Choice`, an action of a later
  stage, taken at a barrier, the least first by stage, place and the
  order by structure, in a trial the engine opens; a `Fact` (what it
  holds and how it is read, in its type: as it is told, its value a
  `Lattice`, or whole, its value a `Total`, from its least value; each
  hands over the values of the solution it holds, `with_values`, so a
  block that leaves gives them settled); and,
  once for its holes, a `Solution` (what the holes read of a value: a
  hole, a head over parts, a value no head takes apart, one that waits;
  the imitation; the depth every walk ends on) with its `Description`,
  what a maker says a hole is, and each other kind of description its
  rules make holes with, such as a decided hole's. Each names the `Feature` that owns it. A
  language writes no order, no word and no lead: the order by structure
  is `ContentOrder`, which `#[derive(ContentOrder)]` writes, a handle
  compared by what it points to in the stores the world names
  (`Runs::stores`, `contents!`).
- The verbs (`verbs.rs`, `Verb` and `Reply`, one for each constructor of
  `Engine.v`'s `prog`), as requests a rule awaits (`requests.rs`): `ask`,
  `require`, `post`; the reads of a block's fact, named by `owned` as a
  `BlockFact` typed by its kind: `at_least` (a threshold),
  `final_value` (a fact read as it is told) and `whole_value` (a fact
  read whole, which reads that nothing more is told, so it takes what
  acts); the reads of a hole: `head` (its imitation, the same in every
  order, once its class holds a head), `bound` (what its rule decided)
  and `settled` (read through, at a barrier, once its class holds a
  value; it takes what acts); `known_by`, a frame around a body of reads
  that a barrier answers "not known" at a stage (`Until`): a choice's run
  names its own choice, a run that is no choice's the stage after every
  choice, and a kind of fallback (`Fallback`, listed with `fallback`) a
  stage of its own; it reads an absence, so it takes what acts. It is
  the one way a rule reads what is not known by a stage; and what
  acts: `hole`, `tell`, `decide`, `Tells::tell` (the capability to tell
  one kind of fact) and `attempt`, which runs a body in a group of its
  own and brackets it with the engine's verbs. Two reads are of content
  that never changes, and no verb: `description` (what a hole's maker
  said) and `in_order` (a set of the world in the order by structure,
  which the engine sorts since it alone compares a hole, the one way a
  rule orders what may hold one). The engine lends its reader of them to
  every run it drives, and a run reads them where it awaits them, as a
  call, with no pause (`runs/content.rs`). What acts is `Acting`,
  which the listing makes only for the function of an action, a choice,
  the language's equation and a block's try: a question's function,
  given none, cannot act, and `handed` builds no verb that acts.
  `Acting::raw`, behind the feature `raw`, is for the machine's tests,
  whose raw rules act as `Engine.v` lets any task.
- What a language's rules share, `W`: handed to each rule by `&` as a
  parameter `world`, and `Shareable` (`luminus_structures`), so it holds
  nothing that changes behind a shared reference but an `Arena` or a
  `Kept`, which a rule adds to and cannot count. So no rule changes what
  another reads: what one rule tells another goes through the engine, as
  an answer or a fact, a trial undoes it,
  and no order of the steps changes it. The world gives the runs of its
  rules where they keep what they freeze, the state each starts with,
  its fuel, what one past it is refused with, its stores, and the error
  of a block the explanation refused (`Runs`, `driving.rs`); `Kept` is a
  world that gives them nothing more.
- A rule is a `#[waits]` function of its question and the world, or of
  its action, what acts and the world, and the engine begins its call on
  a run of its own and drives it (`driving.rs`, the one driver): a step of
  the rule is the run taken up with a reply until it waits again, its
  frames kept as bytes of its own where it waits. Each frame of its run is
  `Copy` (`runs.rs`, `Frame`): a trial copies the run. The bound is `Copy`
  and not `Clone` because rustc's clone of a coroutine is unsound
  ([rust-lang/rust#152463](https://github.com/rust-lang/rust/issues/152463)):
  a local borrowed once and then moved out stays in the saved state at
  every later yield in its scope, and a clone there clones a value whose
  memory may be freed. What a rule builds and keeps across its steps is
  in a `Kept` its world holds. A rule's run holds the reference, so the
  shared state is made first, then the language, then the machine.
- The listing (`listing.rs`): a language is a `Language`, its rules,
  kinds of fact and solution kept flat, each behind what the engine asks
  of it, so listing a rule names no type of the rules before it. A rule
  answers (`answer`, `answer_for`, `guarded`, `block`), performs
  (`perform`, `perform_for`) or chooses (`choose`); a fact is listed with
  `fact` or `whole_fact`; the one solution and its equation, a function
  of two values that acts, with `equation`; each other kind of
  description with `description`. Where two kinds tie, two choices at
  one stage and place, two holes or two facts, they go as the language
  lists them, never by a name; two facts of one kind go by their forms,
  since a `Fact` is a `ContentOrder`, so a fault names the least. A rule is found by its place,
  a question's rules by the question's type, a fact by its kind; each
  rule keeps its frames in a table of its own (`Tables`), made where it
  first starts. The type of a language carries only its keys (`KeySet`),
  what it must not hold twice, in a binary counter of trees that nests
  O(log n) deep. A listing starts from `Nothing` or
  `NothingIn::<W>::new()`; one over `W` runs in a larger world
  `Whole: AsRef<W>` once `lifted`. The choice of a rule is
  `rules/DRules.v`'s `rule_of`: a pattern of the subject and a guard
  (`by_fact`, `by_question`), the more precise first. A block's question
  (`Question::BLOCK`) has one rule, given by `block`, which runs as the
  block's try, the one group where the block's facts are told; only a
  block's question names a block's fact (`owned`). A feature lists
  through `Within`, which takes only what the feature owns.
- The crossing (`engine.rs`): what the engine alone reads and makes. It
  reads a language through `Rules`, every datum as its `ValueId` and every
  kind as its `TypeId`: what is posed (`declared`), the joins, the runs of
  rules and of the equation in the listing's frames, places, the order by
  structure of choices, values, heads and descriptions, and what the
  solution says of a value. It writes a datum of any kind the listing
  names for its trace (`Rules::write`): by `Debug`, and a value of the
  solution and a description by the language's own `write`
  (`Solution::write`, `Description::write`); the world writes a place
  and a refusal (`Runs::write_place`, `Runs::write_refusal`). Each has a
  default, so a language that writes nothing of its own is traced all
  the same. It makes holes, data handed back with their
  kind (`erased`) and its own refusal. `clippy.toml` refuses its makers
  everywhere but where the machine mints;
  `scratchpad/kernel-on-machine/boundary.md` is the contract.

- The runs (`runs.rs`): where a computation waits in place. A
  `#[waits]` function gives a `Call`, which runs where it is awaited, on
  the frame stack of its run; a request of the engine awaited in a run
  pauses it, and `drive` gives its verb with the run's frame stack and
  region moved out whole, nothing copied (`Paused`), which `take_up`
  resumes with the reply, as often as it is copied: a copy copies the
  frames' bytes and shares what the run froze before it. `drive` hands its `begin` the run's `Root` for every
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
  region of a run is dropped where it ends, and goes with the run where
  it pauses. A loop whose body waits
  goes over `loop_over`, a `Copy` iterator (`indices.rs`). A run carries
  one `Copy` value of its driver's, its state (`Region::state`), saved with
  it where it waits, and its fuel, one for each waiting call it begins:
  past it the run is ended (`Driven::Spent`), whatever its frames do.

What is refused when a language is compiled, each with a `compile_fail`
doctest or a program of `tests/refused/`: a feature that gives a rule to
another's question or choice, names another's kind, or tells another's
fact; a guard that does more than one read and a test; a question or
an action with no place; two rules of one question for the same pattern (`once`), and a
second equation, each read from the keys the listing's type carries; a
rule of a block's question given otherwise than by `block`; a block's
fact named by a question that is not a block's; an ask of a question
that restricts (`Question::REQUIRED`); a question's function that acts;
a datum of more than four fields or wider than 64 bits.
