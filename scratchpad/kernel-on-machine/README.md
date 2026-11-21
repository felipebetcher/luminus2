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
  table of the block's levels is its own, found from what its rules
  told, a fact of the engine read whole (`table.rs`). What it trusts of a block: of the names it states it
  knows, the laws of arithmetic and fractions and some properties of
  types (`features/known.rs`); that a rule of computation it states ends
  and joins (below).
- The measure: `LUMINUS_MEASURE=<file> cargo test -p luminus_cli --test
  programs -- net=programs` (or `net=oracle`, the mutants) writes a line
  for each block admitted, what the kernel and the checker said. With
  `LUMINUS_MEASURE_TABLE` set, a block the checker admits keeps the
  checker's table of levels, so the blocks after it, in both, read the
  checker's. The checker writes a line of its own for each block it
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
- **Waiting** (`luminus_checker/src/waiting.rs`). Evaluation, conversion
  and layout are plain functions, and read an answer only as a reply
  their rule received. Each runs inside a step of its rule (`settled`),
  and only `waiting.rs` makes the `Work` a computation runs on, so no
  rule can run one and drop what it read: the compiler refuses it. A
  computation that reads a question with no reply stops there
  (`Wrong::Stopped`, unwound by `?`). A call of a resume point records
  what it gave, the answers it read and the needs it made: a comparison
  and each way of it, a closure evaluated, a head opened whole or one
  step, the type of a value found, and the step around them. A stop
  notes the frame of each it crosses, with what the calls its level made
  before the stop gave, frozen in one array of `Kept`. The rule asks the
  question, adds its reply, and takes the frames up, innermost first,
  each taking its level again from its start with what its calls gave
  handed back in order. The store's memos keep what a computation that
  ended gave, with the answers it read, which a reader reads again from
  its own replies; `Filled` shows no reader whether a key was filled. A
  layout walks its level as rules,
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
- **Steps still taken again.** A frame taken up runs again what lies
  between the calls of resume points its level made before the stop
  (`waiting.rs`, `settled`). On the suite's programs, 86828 steps of a
  rule are taken again that way, and 374734 steps of computation are
  run again: 246352 by the reading of a decided hole, whose walk keeps
  its atoms, unknowns and problem as it goes, so no call inside it can
  be handed back alone; the rest are a step or two of a level's own
  before the call it stopped in. Waiting in place there is a position
  inside each level, the walk's state kept in its frame. A resume point
  records on every call, 59 million on the suite, so one is worth adding
  only where it saves more than that.
- **The words of a fault** are written once the rules ended, each type
  they compute a run of its own with no reply (`waiting.rs`,
  `for_words`, through the one `run`): a run that stops writes its part
  `?`. No rule reads them.
- **The token for holes.** The checker makes and fills no hole yet; the
  elaborator will. A frame takes its level again from its start, so what
  lies between calls of resume points runs again, and a hole made or
  filled there would be made or filled twice. So making and filling a
  hole will be methods of a token, `Effect`, that only `waiting.rs`
  makes, and only inside the level of an effect point
  (`Work::effect_point`, beside `Work::resume_point`): a call of a resume
  point whose result, the hole's name or nothing, is recorded and handed
  back, so its level runs once in a computation. An effect point reads
  no answer, so it never stops and has no frame of its own. A value the
  store keeps (`evaluate.rs`) is kept only from a run that made no
  effect, or another rule reading it would skip the effect. The type
  goes where the elaborator's holes are made, named by their place.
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
