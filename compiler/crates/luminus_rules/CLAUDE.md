# The rules

What a feature is written against, and all it sees of the engine:

- `Value` and `ValueId`: every value the engine holds is a word it can be
  read back from; equal values give one word. A word has no order and
  only this crate reads it: a type made of numbers, handles and sets is
  made of the `Value`s this crate gives them, a pair among them, since
  the word of a handle is numbered by the order of the steps.
- `Question` (its answer, its law, its stage, how two answers join, what
  it assumes of itself, whether it is a block's) and `Fact` (what it holds, and where it is read
  whole, the value it starts from, and its order, by which a space
  freezes facts of one kind read whole). Each names the `Feature` that owns it. `Join` is how a tell of
  a fact joins and when it is final, given the language's shared state:
  a fact's value may be a handle to what is interned there by its
  content.
- The verbs, as requests a rule awaits (`requests.rs`): `ask`,
  `require`, `at_least`, `final_value`, `hole`, `fill`, `symbol`,
  `under`, `attempt`, and `Tells`, the capability to tell one kind of
  fact.
- What a language's rules share, `W`: handed to each rule by `&` as a
  parameter `world`, and `Shareable` (`luminus_structures`), so it holds
  nothing that changes behind a shared reference but an `Arena` or a
  `Kept`, which a rule adds to and cannot count. So no rule changes what
  another reads: what one rule tells another goes through the engine, as
  an answer or a fact, where the memory records it, a trial undoes it,
  and no order of the steps changes it. A rule that names no `world`
  runs in any language.
- A rule's own state is its own, and a rule is `Copy` (`Rule`,
  `verbs.rs`): a trial copies its frame as bytes. The bound is `Copy`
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
  whose body awaits goes over `indices`, which is `Copy`. A rule's coroutine holds the
  reference, so the shared state is made first, then the language, then
  the machine.
- The listing (`listing.rs`): a language is a list of rules and facts
  built by type, so it is one type. `Listing` is what it holds;
  `Rules<'w, W>` runs it with `W` shared for `'w`. A listing starts
  from `Nothing` (nothing shared) or `NothingIn::<W>::new()`. The choice of a rule is
  `rules/DRules.v`'s `rule_of`: a pattern of the subject, a guard, and the
  law (`Override` or `Contribution`). A block's question
  (`Question::BLOCK`) has one rule, given by `block`, which runs as the
  block's try, the one space where the block's facts are told; only a
  block's question names a block's fact (`owned`). So no tell of a
  block's fact can be written outside its try.

- The runs (`runs.rs`): where a computation waits in place. A
  `#[waits]` function gives a `Call`, which runs where it is awaited, on
  the frame stack of its thread; a request of the engine awaited in a run
  pauses it, and `drive` gives its verb with the run saved as bytes in a
  `Kept` (`Paused`), which `take_up` resumes with the reply, as often as
  it is copied, on any thread. A frame is `Copy`, keeps no `Run` across
  a yield and lives for its call (`Frame`, `HoldsNoRun`, `Run<'run,
  'frame>`), so it holds no owner, no address of a thread's stacks and
  no borrow of a local: each `.await` hands `run` anew. A
  list it keeps across an `.await` is a `Values` (`runs/lists.rs`),
  freed when the call that made it ends, which the types forbid to return
  or to store past it. A value that is not `Copy` and is kept across an
  `.await` is owned by the run (`Owned`, `runs/owned.rs`), changed in
  place by a closure that cannot wait, dropped with the call that made
  it, moved into the `Kept` where the run pauses and cloned for each copy
  taken up. A loop whose body waits walks `loop_over`, a `Copy` walk
  handed the run at each step (`indices.rs`). A run carries one `Copy` value of its
  driver's, its state (`Run::state`), saved with it where it waits.

What is refused when a language is compiled, each with a `compile_fail`
doctest: a feature that gives a rule to another's question, names
another's kind, or tells another's fact; a contribution to a question
whose law overrides; a guard that does more than one read and a test;
two rules of one question for the same pattern (`SOUND`); a rule of a
block's question given otherwise than by `block`; a block's fact named
by a question that is not a block's.
