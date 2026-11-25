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
against the engine's channels. `costs.md` counts where the core's steps and bytes go and ranks the
changes that close the gap, with the patch that counts them
(`costs.patch`). `waiting-and-threads.md` is a design for
a decision: how a computation waits in place, and how the machine runs
on many threads, with the searches of its protocols in `threads/`.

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
  (`features/mod.rs`). Of the table of the block's levels it searches
  nothing: what its rules told, a fact of the engine read whole, is
  checked against the table the block states, by lookups (`table.rs`,
  `check`); the elaborator, which hands the block in, finds the ranks.
  What it trusts of a block: of the names it states it
  knows, the laws of arithmetic and fractions and some properties of
  types (`features/known.rs`); that a rule of computation it states ends
  and joins (below).
- The measure: `LUMINUS_MEASURE=<file> cargo test -p luminus_cli --test
  programs -- net=programs` (or `net=oracle`, the mutants) writes a line
  for each block admitted, what the kernel and the checker said; the
  checker checks the ranks the kernel wrote. With
  `LUMINUS_MEASURE_TABLE` set, a block the checker admits keeps the
  checker's table of levels, what its rules need at those ranks, so the
  blocks after it, in both, read the checker's. The checker writes a line of its own for each block it
  checks, what its work cost (`luminus_checker/src/measure.rs`).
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
- **Waiting** (`luminus_checker/src/waiting.rs`). Evaluation,
  conversion, unification, layouts, properties and every computation a
  rule runs are waiting functions (`#[waits]`, `luminus_rules::runs`),
  each call a coroutine on the frame stack of its thread. A computation
  reads an answer as a reply its rule received, or asks the question
  and waits there in place: the rule's driver (`driven`) hands the
  engine the verb, keeps the run as bytes in the world's `Kept`, and
  takes it up with the reply. Nothing runs twice. What a frame keeps
  across a wait is `Copy`, a list of the run (`Values`) or a value the
  run owns (`Owned`). Test builds take each pause up twice from copies,
  which must end alike. The store's memos keep what a computation that
  ended gave, with the answers it read, which a reader reads again from
  its own replies; `Filled` shows no reader whether a key was filled. A
  layout walks its level as rules, asking each answer where it reads
  it (`layout.rs`).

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
- **The words of a fault** are written once the rules ended, each type
  they compute a run of its own that no rule drives (`waiting.rs`,
  `for_words`): a run that would wait for an answer writes its part
  `?`. No rule reads them.
- **The token for holes.** The checker makes and fills no hole yet; the
  elaborator will. Nothing in a run runs twice, so a hole made in a
  computation is made once, but for the trials of test builds, which
  take each pause up twice from copies: what a run made after a pause
  must live in the copy (the run's state, an `Owned`), not in the world,
  or the trial makes it twice. A value the store keeps (`evaluate.rs`)
  is kept only from a run that made no hole, or another rule reading it
  would skip the making. The type goes where the elaborator's holes are
  made, named by their place.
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
- Two calls of one definition whose levels cannot be equal unfold
  (`language/theory.md`, Universes); the checker takes them as one and
  refuses the cycle. The old kernel never unfolded one in the suite. The
  choice is a search, the elaborator's: it will tell the kernel the
  pairs it unfolded.
- Whether the elaborator needs a priority key before it writes default
  instances.
