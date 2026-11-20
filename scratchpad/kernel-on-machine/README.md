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
- `luminus_checker` checks every construct of `language/`, one feature to
  a file of `features/`, each answer built through `features/answers.rs`
  and each comparison's facts about levels told through
  `features/conversion.rs`; one conversion, which reads the class of a
  type in place where two marks differ. A feature talks to another by its
  questions alone, which the CLI's structure test holds
  (`features/mod.rs`). It reads nothing the old kernel writes: the
  table of the block's levels is its own (`table.rs`). What the rules
  need of levels are facts of the engine, told in the block's try; the
  table is found in one rule once the members are checked, and the
  block, its table or its fault, is a fact read once the machine has run
  (`features/block.rs`). Two mentions whose levels a comparison relates
  are one by the block's choice, in a trial: every pair one at once
  first, then each in turn where that refuses, and two calls not one
  unfold (`features/levels.rs`). What it trusts of a block: of the names it states it
  knows, the laws of arithmetic and fractions and some properties of
  types (`features/known.rs`); that a rule of computation it states ends
  and joins (below).
- The measure: `LUMINUS_MEASURE=<file> cargo test -p luminus_cli --test
  programs -- net=programs` (or `net=oracle`, the mutants) writes a line
  for each block admitted, what the kernel and the checker said. With
  `LUMINUS_MEASURE_TABLE` set, a block the checker admits keeps the
  checker's table of levels, so the blocks after it, in both, read the
  checker's.
  - Programs, 29012 blocks (a few fewer in some runs, as the harness
    shares the library): 28952 admitted by both, 60 refused by both,
    none apart, with either table kept.
  - Mutants, 65734 blocks: 27589 admitted by both, 35322 refused by
    both, none admitted by the kernel alone. Refused by the kernel and
    admitted by the checker, 2823: 2803 shown the kernel with no budget
    (`Bound(Steps)`); 16 with a rank the oracle lowered, which the
    checker does not read; 4 keys of join points the language allows
    (`UndecidedPath`).
  - A program the elaborator refuses never reaches the kernel, so the
    checker's refusals are measured by the mutants alone.
  - The checker adds about 29 seconds of processor to the suite's run of
    134.
  - On the programs, every block opens one trial for its levels and
    none needs another but the 60 refused; 6 of those are refused for a
    mismatch where the kernel says LUS2006: two mentions of a `type` whose
    levels would close a cycle are not one.
- **Waiting** (`luminus_checker/src/waiting.rs`). Evaluation, conversion
  and layout are plain functions, and read an answer only as a reply
  their rule received. Each runs inside a step of its rule (`settled`),
  and only `waiting.rs` makes the `Work` a computation runs on, so no
  rule can run one and drop what it read: the compiler refuses it. A
  step of evaluation that reads a question with no reply stops in its
  value, which waits on it (`Head::Unanswered`); a comparison stops the
  way it was trying, kept where it stopped, the parts after a part that
  waits held back behind it (`convert.rs`, `Residual`). A step gives
  nothing back while a question is wanted: the first one is asked, its
  reply added, and the step taken again, a comparison from where it
  stands (`features/conversion.rs`, `Comparing`). The store's memos keep
  what a computation that wanted nothing gave, with the answers it read,
  which a reader reads again from its own replies; `Filled` shows no
  reader whether a key was filled. A way of comparing that holds after
  ways that wait waits on them. A layout walks its level as rules,
  asking each answer where it reads it (`layout.rs`).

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

- **A rule's copy may read what it moved.** rustc's clone of a
  coroutine clones a local borrowed once and then moved out, at every
  yield in its scope (`luminus_rules/CLAUDE.md`). The checker threads
  its state as `parts = place(asked, (parts, ...), world).await` at
  about 190 places: during that await `parts` is stale, and a copy there
  reads its old buffers. AddressSanitizer over the three nets finds none
  freed today. What would make it unwritable is a `Rule` that is `Copy`,
  its growing state held by handle in the world: 108 errors over 30
  files of the checker when the bound is changed.

- **A `type` met again at an argument equal by conversion to its own.**
  The key a `type` at its arguments is asked at reads its arguments as
  written (`features/properties/canonical.rs`), so `Tree(n)` holding
  `Tree(same(n))`, with `same(n) = n`, makes a new key at each step and
  its properties are read until the budget refuses. Reading each value
  of a key at its weak head normalizes the arguments whole, which runs
  until the budget refuses where a definition unfolds without end, and
  overflowed the stack of the suite's threads. The cycle is met by
  conversion of keys, not by their form: the engine's sameness declared
  for each question.
- **Steps still taken again.** A step of a rule that read a question
  with no reply is taken again once the reply is added (`waiting.rs`,
  `settled`): what evaluation kept is read again in one lookup, and
  what it decided is decided again. On the suite's programs, 121906
  steps are taken again: 91741 for `OneValue`, 26967 for a layout,
  3198 for a class. Most are the unification of a value taken apart and
  the reading of a decided hole, whose comparisons read `OneValue` of
  every pair that differs. A comparison keeps where it stands, and is
  taken up there, but where a way of it stopped at a step that decided
  by a part that waits (two join points, two casts, the binders of two
  types, two sequences taken apart, two linear forms): that way is taken
  again from its start. Waiting in place there is a continuation of each
  step as data, as a comparison keeps.
- **The words of a fault** are written with no reply (`waiting.rs`,
  `for_words`): a value in them that waits is written as it stands. No
  rule reads them; on the mutants, 3 faults wrote one.
- "Where nothing runs" is two facts: the count's `Standing` and the
  actions' share, which differ at a key's argument (counted nothing, yet
  rule 6 reads what it mentions).
- Whether a rule of computation fires in evaluation: the language says
  it does not, the checker reads it wherever a head is read, which gives
  equal values.
- Who checks that a rule of computation a block states ends and joins
  (`language/theory.md`, Rules of computation): neither the kernel nor
  the checker; the kernel leaves it to the proposer
  (`writer/rule_stands.rs`).
- Keys on join points: the checker allows them where the language does,
  the kernel refuses them all.
- Whether two mentions are one is chosen in the order of the places
  that wait on it, with the facts told by the time each trial settles:
  a fact told later that closes a cycle through a pair made one refuses
  the block. The language says a block's levels are the least that
  refuse no program, which reads as the facts of the whole block.
- The set of what was told of the levels is read where it is closed
  (`table.rs`), and is final there because nothing of the block tells
  after: the engine checks no such thing, and the closing breaks
  Design.v's `final_is_kept` (a closed set takes more). No join can
  refuse what is told after a close: a join that does is not
  associative, as a set told in parts joins a close in either order. A
  close that holds the law names the set it closes, which a rule cannot
  read before it is final; Design.v carries a set many rules add to up
  in answers instead (`told_is_forced`), which a check of a trial, made
  in the middle of the walk, cannot read.
- Whether the elaborator needs a priority key before it writes default
  instances.
