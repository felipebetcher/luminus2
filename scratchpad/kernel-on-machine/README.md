# The checker on the machine

The round writes the rules of the language again, as features of the
machine (`compiler/crates/luminus_machine`), in a crate of their own
(`luminus_checker`); then the elaborator asks them, and the kernel of
today goes. It answers whether the machine's design holds the real
language, before its speed is worked on.

`design.md` is the design. What the engine holds, and what is proved of
it, is in the crate's `CLAUDE.md`. The surveys this round reads:
`kernel.md` (the kernel's checks), `elaborator.md` (the elaborator's
mechanisms), `lean-rocq.md` (how Lean 4 and Rocq elaborate), each
against the engine's channels.

## Settled

- **Written again, not moved.** A feature is written from `language/`
  for the machine. The kernel of today is read for what it found and
  run beside the checker as a measure; where they disagree, the language
  decides, and the checker copies no defect.
- **One text of each rule.** The kernel is the checker's questions on
  finished terms; the elaborator writes terms with holes and asks the
  same questions, waiting where a rule needs a hole's value.
- **No rule changes what another reads, by type.** A rule is given its
  language's shared state by `&`, and the machine asks that it be
  `Shareable` (`luminus_structures`), an auto trait that nothing holding
  an `UnsafeCell` has. What changes there only grows: an `Arena`, and the
  store of values, interned by shape. What one rule tells another goes
  through the engine: an answer, a fact.
- **Tests:** while a feature is written, the blocks it lets the checker
  read, against the kernel of today. The whole suite at the end. The
  machine is not tuned yet.
- **The compiler moves to `nightly-2026-11-17`**, for coroutines.

## Phases

Done: the compiler on the nightly; the machine's crates in
`compiler/crates`, their structures in `luminus_structures`; the
admission conducted on the machine, its rule walking a block with a check
and a search of its own; what rules share is `Shareable`. The kernel no
longer keeps one region across blocks: each walk makes its own (to weigh
when speed is worked on).

The round goes to the final state directly, by the order of
`design.md`. No state between is kept working for its own sake: what a
working state between gave, a failing test pointing at one change, the
kernel of today gives instead, as the measure of the checker. `main`
takes the round whole.

## Where the work stands

- The design: `design.md`.
- `luminus_checker`: the store, evaluation and conversion; sorts,
  function types, functions, calls, variables, mentions, tuples,
  records; `match`, with the unification of indices and refinements in
  the context; sequences, with bindings, statements that open or take
  apart a value, and join points and labels; numbers, lists and offsets,
  the operations the library states computed on closed numbers, and
  conversion by linear forms; `Equal` computed from the head of its
  type, `cast` and `ap`, the irrelevance of proofs, lemmas that never
  unfold, and the rules of computation a block states; decided holes, the goal read into a
  problem its certificate refutes; memory (fields, arrays, layouts,
  reps, floats); termination and what may not end, carried up in
  answers, through the fields of records too; the block, each member
  declared then defined; levels, each fact a comparison needs found
  among the edges the block states, and the table checked at its end;
  each name the rules know a block states checked against the shape its
  rules read (`features/known.rs`). Every binding is
  transparent until the feature of actions says which name a call that
  is no term makes opaque. The class of a type is not asked where a
  marked sort is, nor whether a `match` on a proof gives data (rule 4);
  of the names a block states, what the features of arithmetic,
  fractions and type properties read is theirs to check (`known.rs`).
- The measure: `LUMINUS_MEASURE=<file> cargo test -p luminus_cli --test
  programs -- net=programs` writes a line for each block admitted, what
  the kernel and the checker said. Of 29012 blocks of the suite, 27371
  are admitted by both. The rest wait on judgments (in decided holes,
  cut and mend) and fractions (`Missing`), on the names of actions and on refinements read through nested
  `match`es (a `Mismatch` or a `Hypothesis`), and
  on 12 blocks of `tests/equality/casts_open.lus` the kernel admits by
  fitting a function's written binder into the binder asked, where the
  language asks them to be one (`language/theory.md`, Universes: a
  function type fits by its result). Every block the kernel refuses, the
  checker refuses.

## The state of the kernel's walk, as read

Read from `rules/count.rs`, `check.rs`, `typed.rs`, `replay.rs`,
`termination.rs`, `holds.rs` and `oracle/admit.rs`.

- **Locals of one question**, set and read inside one rule: `Check`'s
  `level_refused` (an out-parameter of `convert_fit`), `comparing` (one
  conversion), `frame_taken` and `frame_binder` (parameters of `take` and
  `fill`), `class_least` (a parameter of a class question), `walking` and
  `kept` (one type-property question, one layout question).
- **What a part is asked under, parent to child**: the position (erased,
  in a type, counted with its `Standing`, held by the definition: today
  `Count`'s `erased`, `types`, `flows`, `held`, `definition`), whether a
  tracked or checked function is around (`tracked`, `checked`), the lambda
  around (`lambdas`), whether the part is the whole argument of a builder
  (`given_whole`, a test on the length of the log), the root of the
  question (`Recursion`'s `awaits_function`, `awaits_signature`), the
  labels open, the refinement in force, the blamed place.
- **What a part answers, child to parent**: its segment of the log of the
  count, in source order, with what the verdict of its calls is
  (`new_values`, `undecided`, `acted`, `leans`); the locals it captures
  (`captures`, today a test on the order locals were made in); the
  mentions of the cycle (`Recursion`'s `mentions`, `calls`, and `callee`,
  today "the mention typed last"); what may not end (`not_ending`); the
  reasons of actions; the faults met while walking.
- **The replay** reads the log in source order and already walks a tree
  of segments (`Splice`, `Spliced`, the elaborator's ~60 parts walked
  apart). It names things by the index of an event (`Bind.inside`,
  `Front.began`, `Closed.opens_at`, the ranges of `leans`), writes into the
  log, and the walk patches events after the fact: these become
  identities local to a segment, side tables, and segments built whole.
- **Hidden in the region**: a local's `Origin` is fixed when it is bound,
  from the ambient position; the type memo is used only where nothing is
  counted. A part answered again elsewhere needs locals of its own.
- **Order that matters**: the replay's (source order, at assembly); which
  fault is reported first (walk order, then the replay's): kept by
  splicing faults in source order.

## Open

- Whether a rule of computation fires in evaluation: the language says
  it does not, the checker reads it wherever a head is read, which gives
  equal values.
- Who checks that a rule of computation a block states ends and joins
  (`language/theory.md`, Rules of computation): the kernel of today
  leaves it to the proposer (`writer/rule_stands.rs`), which is no check.

- How the count reads records, paths and cells (`language/memory.md`):
  what a use of a path is in an answer, and what giving a part back is.
- How the kernel decides that two calls of one definition are one level
  (`language/theory.md`, Universes) from the ranks it is given.
- Whether the elaborator needs a priority key before it writes default
  instances.
