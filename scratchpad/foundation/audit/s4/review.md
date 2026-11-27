# The defects of the units: a review by cause

Read: the closing reports of units 1b, 9b, 10, 10b, 11b, 14, 15, 16, 16b,
17b, 18, 19, 21, 23, 24, 25, 25b, 27, 28, 29, 31, 37, 39 and 51a (Board,
sessions #982 to #1006), the research of units 20, 32 and 43, a note of
unit 20 on its rule of hypotheses, every item "From unit N" of
`audit/plan/plan.md` and its units 11c, 28b, 30b and 41b, and the code
each defect names. Paths are under `compiler/crates/` unless they start
otherwise. Each instance is marked **[code]** where the code was read
for it, **[report]** where it rests on a unit's report alone, and
**[read]** where this review found it by reading the code, with no
program run (nothing was built or run for this review).

Six causes account for every defect of the reports but a few of their
own (the last section of each list). The first is most of them. The
recurring kind the coordinator saw is one cause, confirmed: the
structure that keeps it whole exists already, inside the kernel's
region, and stops at its edge.

## 1. An answer does not carry what it read

**What is there.** An answer is computed under conditions: the
refinements in force, which unknowns are solved, the attempt it was made
in, whether a `type` it read has its last constructor, the place where
the walk stood, the instances in the table. The kernel's region keeps
this for its own answers, in three ways each written once:

- a memo of the region is truncated by length when the refinement it
  was made under ends (`rules/value.rs`, `InForce`, `lift`: `equal`,
  `types`, `neutral_types`, `through`, `stuck`, `walked`) and when an
  attempt is rolled back (`Region::checkpoint`, each field named, since
  unit 11b);
- a cell of a neutral is kept only where nothing read since its opening
  began rests on a refinement (`Since`, `Region::read_refined`,
  `keep_step`, `keep_weak_head`): a counter bumped by every read that
  rests on one, and the one way evaluation writes a cell takes it;
- an answer of the walk of a type that leaned on the assumption of a
  `type` further out, or read a former not whole, is provisional and not
  kept (`rules/walk.rs`, after rustc's search graph).

Outside the region nothing does. Every index and memo of the elaborator,
every answer a decider hands back, every value held in a Rust local
across an attempt, and the printer, each keeps its conditions by hand or
not at all. And no answer type tells "no" from "not yet": `Conversion`
has `Stuck(U)`, but `Different` is built in 82 places, and the
elaborator's answers above it (`Failure::Refuted`, `Quietly`,
`Proved::No`, `Same::Doubt`) carry nothing of what they read.

**The instances.** Grouped by the condition that was lost.

*A refinement.*
- Unit 18: the index of hypotheses reused a binder's fields read under
  one branch in the next; the kernel refused the certificate (LUS9003).
  Fixed by hand in the index: each entry holds the refinement it was
  read under, a prefix test, a list of entries whose type was stuck,
  numbers of entry so a dropped one is not read again
  (`luminus_elaborator/src/unify.rs`, `Hypotheses`, `enter_scope`,
  about 250 lines). **[code]**
- Units 18 and 15: a binder stuck before a `match` was never read again
  inside its branch. The `stuck` list above. **[code]**
- Unit 19 (#965): a `match` that waited where it was made was written
  back unchanged inside a branch where it computes (LUS2008); unit 25b
  then met that fix looping and narrowed it to where the weak head takes
  a branch. A case of quote (kernel `CLAUDE.md`, `writer/quote.rs`).
  **[report]**
- Unit 24: a branch of a proof by cases is written under the refinement
  it was searched under, a rule added to `writer/proof.rs`. **[report]**
- Unit 16: the search made decisions inside branches that contradict,
  where every decision holds, so it chose otherwise than in the branches
  beside them; three rules added to the search. **[report]**
- Unit 23, refined by 28: the closure's memo of what it read is not
  kept where the reading met a record being expanded: a counter of
  cuts, the same shape as `Since`, written a third time
  (`luminus_elaborator/src/equality.rs`, `intern_level`, `cuts`).
  **[code]**

*An unknown not solved yet: "no" said of what is still open.*
- Unit 25b: a default was written at once although it read an earlier
  field holding an unknown the end of the definition fixes; reported as
  "does not stand" (LUS2022). Now an equation that waits. **[report]**
- Unit 24's fix (found by 51a): a decider's failure where a hypothesis
  read an unsolved unknown was split by cases at once and never ended.
  Now the driver scans the goal and the hypotheses for an unknown after
  the failure (`deciders.rs`, `waiting_on`), in two places (`run` and
  `proved`). The scan is not what the decider read: a failure that read
  none of the unknown waits anyway, and one that read an unknown through
  a rule or the table of instances, not through a hypothesis, does not.
  **[code]**
- Unit 29: a call of a held definition (`#[unfolds_only_when_closed]`)
  against a number answered "different" where an argument held an
  unknown. Fixed by a check placed before the general path
  (`rules/convert.rs`, `held_against_number`, commit `cb737f32`); the
  general path still answers `Different` by default. **[code]**
- Unit 16b: `fill` refused a comparison that met an unknown where it had
  to keep it (`update`'s LUS2002). **[report]**
- Unit 25: a default and the holes of an instance met in an order the
  elaborator did not settle (LUS7001); the same as 25b's. **[report]**
- Found by reading. `deciders::quietly` answers `Open` where a goal
  waits on an unknown, and its callers read `Open` as no:
  `tokens/request.rs`, `prove`, maps it to `Proved::No`, which
  `tokens/moves.rs:69` turns into `part_short`, an error;
  `rows.rs:2266` reports LUS2002 (`CannotInfer`) at once where
  `hole_quietly` is open; `measure.rs:849`, `:1016` and `:1104` take an
  open measure goal as unproved; `casts.rs`, `decided_equation`, makes
  no cast; `contents.rs`, `proved`, gives none. And a quiet goal is
  never `Open` for a hypothesis that waits: unit 24's check that a
  failure reading an unsolved unknown waits, and is not split by cases,
  is asked only `When::Statement` (`deciders.rs`, `proved` and `run`), so
  a quiet goal splits a provisional failure by cases and answers it as
  final. `casts.rs`, `of_type`, answers yes where the type of a side is
  not known. Each says "no" or "yes" of something that may still change.
  **[read]** The programs below are what this review expects to show
  each. Unit 62 ran them on `78143195`: the three marked **run** show
  the defect, each with its control, the unknown known in time, passing;
  the others are marked as they stand. Each uses the shape of
  `tests/elaboration/waiting.lus`, `at_last`: `Sized(add(?n, 2))` against
  `Sized(add(k, 2))` waits, since the `match` of `add` looks at the
  unknown, and `?n` is solved only when the definition ends. Until then
  a hypothesis that reads `?n` reads as nothing; after, it is read
  as written at `k`.

  `tokens/moves.rs:69`, **run**: LUS4019 at `keep`, the part asked
  found short of the part held before `big` can be read; with
  `at_most(n = k, ...)` it passes. Correct: accepted.

  ```lus
  (Pointer, Access, Part) = std.memory;

  Sized = type (size: Natural) { Make };
  add = function (a: Natural, b: Natural) -> Natural {
      match a { .Zero { b } .Successor(p) { .Successor(self(p, b)) } }
  };
  half_of = function (n: Natural) -> Part { match n { .Zero { 1/2 } .Successor(m) { 1/2 } } };
  external at_most: function (n: Natural, sized: Sized(add(n, 2)), p: Part) -> half_of(n) <= p;
  external keep: function (at: Pointer(u64), v: ghost u64 = _, p: Part, h: Access(at, v, part = p) = _);

  late = function (at: Pointer(u64), v: ghost u64, k: Natural, sized: Sized(add(k, 2)), p: Part, h: Access(at, v, part = p))
      -> (left: Access(at, v, part = _), x: u64) {
      big = at_most(n = _, sized = sized, p = p);
      keep(at = at, p = 1/3);
      (left = _, x = 0)
  };
  ```

  `measure.rs`, no program. Each written for it fails its control too
  (LUS5005 with `?n` given as `k`, run by unit 62): the goal of the
  measure at the call does not have the fact of the test that leads to
  it (`.Yes = s <= count`, with `count✝` = 0 and `s` = 1 in its
  counterexample), so nothing there shows the open goal. That missing
  fact is a defect of its own, not yet traced; `loops/measure.lus`,
  `by_two`, has a test on a literal and passes.

  `rows.rs:2266`, **run**: LUS2002 at the `match`, since the proof that
  related values give one value is decided quietly while `T` is open;
  with the arguments swapped, `pair(first = high, second = match ...)`,
  `T` is known first and it passes: the answer follows the order. The
  unknown here is the type of a number, fixed by a later argument
  (`tests/literals/numbers.lus`, `waited`). Correct: accepted, once `T`
  is `u16` the branch at two related values is one value by the
  equation `Same` gives.

  ```lus
  Same = function (a: Natural, b: Natural) -> proposition Type { a == b };
  external tagged: function (T: free Type = _, n: Natural, x: T) -> T;
  pair = function (T: free Type = _, first: T, second: T) -> T { first };

  later = ghost function (objective: Objective(Natural), class: Quotient(Same), high: u16) -> u16 {
      pair(first = match class { .Class(value) { tagged(n = value, x = 1) } }, second = high)
  };
  ```

  `casts.rs`, `decided_equation`, **run**: LUS2001 at `x`: the
  hypothesis reads `?n` when the cast is asked, so the quiet goal fails
  and no cast is made; with `one(n = k, ...)` it passes. `pick(k)` is 1
  or 2 by `k`, so only the hypothesis proves `pick(k) == 1`. Correct:
  accepted, `x` cast along `same` once `?n` is `k`.

  ```lus
  Sized = type (size: Natural) { Make };
  add = function (a: Natural, b: Natural) -> Natural {
      match a { .Zero { b } .Successor(p) { .Successor(self(p, b)) } }
  };
  pick = function (n: Natural) -> Natural { match n { .Zero { 1 } .Successor(m) { 2 } } };
  Box = type (n: Natural) { Make };
  external one: function (n: Natural, sized: Sized(add(n, 2))) -> pick(n) == 1;

  late = ghost function (k: Natural, sized: Sized(add(k, 2)), x: Box(pick(k))) -> Box(1) {
      same = one(n = _, sized = sized);
      x
  };
  ```

  `contents.rs`, `proved` and `:360`: no program expected today. Each
  is asked inside a decider whose own goal holds the unknown its
  quiet goal waits on, so the driver's scan (`waiting_on`) makes the
  outer goal wait. Latent: it holds only while the unknown is in the
  outer goal.

  `casts.rs`, `of_type`, no program. It answers yes where `type_of`
  does not find the type of a side (a tuple type, a function type), so
  an equation can be stated at a type one side does not have, unit 27's
  defect by another side. The program written for it, a tuple type
  `(t: Type)` against `G(a)` of type `free Type`, is refused for its
  class before any equation is stated (LUS2019 at `x`, run by unit 62),
  so it shows nothing. A side with no head type, of the class of `of`
  but of another type, is what a program needs; none is known. Under
  this cause's change `of_type` answers "not known" there, not yes.

*An attempt given up.*
- Unit 18: five sites gave up an attempt and passed its stop on, losing
  the error reported inside (a statement failed with no diagnostic).
  One function now, `elaboration::stopped`. **[code]**
- Unit 28: three deciders gave up an attempt and returned its failure,
  which held values the attempt made; the checker crashed. One helper,
  `deciders::given_up`, drops `read` and `splits` (`Failure::given_up`).
  Nothing stops the next value held in a Rust local across `give_up`.
  **[code]**
- Unit 11b: the rollback left the count's stacks, the stacks of
  mentions, the refinements in force and `ran`; fixed at the mechanism,
  each struct now names every field. Rolling back level nodes then broke
  the admission, which holds them by index. **[report]** In the kernel a
  type refuses it again: a field added does not compile until it is
  named in the mark. The elaborator's `give_up` still clears
  `run.differ` and truncates `run.inversions` by hand (`elaboration.rs`,
  `1484d1e6`). **[code]**
- Unit 39: a field added to `Walking` has to be restored by length in a
  trial, by hand. **[report]**
- Unit 9b: a trial spanned the end of a block, which `logs.rs` forbids by
  an assertion; caught as a panic. **[report]**
- Found by reading: `give_up` clears `run.differ` and truncates
  `run.inversions` by hand, two fields outside `Logs`; `run.refined` is
  a copy of the kernel's refinement, kept equal by `sync_refinement` at
  each place that moves it (`elaboration.rs`). **[read]**

*The state of a memo, or the spelling of a producer, read as if it
were the answer.*
- Unit 28: a message named a value according to what an earlier step
  had opened, since the quote read the cells the openings left. Fixed in
  one place (`quote_settled`). The rule "a memo may save work, never
  change an answer" has a net for verdicts (`Shortcuts`, the runner with
  each off) and none for messages, since tests read no message.
  **[report]**
- Unit 29 (`903384ee`): a range the checker makes through a view printed
  as `view_of_fixed_integer().Range(natural(x))`, the type as its
  producer wrote it, a field of the instance as named, where the value
  computes to `natural(x) < power_of_two(bits(.Bits8))`. Fixed at that
  producer: `views.rs` now writes the type of each hypothesis over the
  instance opened to its fields (`ViewOf::opened`). **[code]** One case:
  `quote_settled` writes a value as it computes but leaves a field of a
  closed value as written, so the next producer that writes over a
  named instance or record shows the same. With unit 28 this is the
  second time a message followed something other than the value; the
  mechanism is `quote_settled`, which opens a projection of a value
  whose weak head is a constructor, as it already writes a closed sum
  as its literal.
- Unit 43 (`unit/43-76wwcx`, `858bdcd`): a word computed by a declared
  function was accepted by the checker and refused by the kernel
  (LUS7001): the elaborator's value held the literal its run had
  computed, and the kernel computed again from the term, where the
  reader of numbers did not ask the step a comparison takes
  (`compared_step`) and `operands_step` saw a call only at the top of a
  spine. What the checker's run had kept decided its verdict. The
  second half is cause 3 too: a reader that opens a neutral outside the
  one list of steps. **[report]**

*The mention or the place it was read at.*
- Unit 19: any instance with a decided premise was LUS2006: the table
  read the instance's type at one mention, unsited, and wrote the call
  at another. Now one mention, `member_applied`. **[report]**
- Unit 27: an equation's sides compared with their levels, where the
  kernel reads an equation levels aside (`converts_levels_aside`).
  **[report]**
- Unit 16: `decided_equation` mentioned `Equal` at the position of the
  statement in work (LUS4002); a cast in front walked its value where
  the statement stood, not as the value of the name it binds (LUS4001).
  **[report]**
- Unit 18: the driver had to be made to stand where the hole was made
  and under its refinement (`unify.rs`, `in_own_scope`, `stand_under`),
  since six deciders read the scope where the walk stood. **[code]**
- Unit 32 (`9f51b831` to `cd92bab8`): seven items of the deciders of
  contents had one cause: they read the scope where the walk stood, not
  their goal. Every question such a decider asks is now a part of its
  goal (`Goal::named_part`), and a part of function type is decided
  under its binders; `valid.rs` asks its parts the same way.
  **[report]**
- Open, unit 20's premises: a premise of an instance that is no
  judgment is asked by `deciders::quietly(check, premise, ..., None)`,
  from the hypotheses where the walk stands, inside a decider
  (`judgment.rs:89`, `cd92bab8`). **[code]** The same kind, a third
  time.

  `Goal::named_part` does not rule it out for a decider written
  tomorrow: a decider is a function of `&mut Ck` and `&Goal`, and `Ck`
  reaches the scope of the walk, the index of hypotheses and `quietly`,
  which reads that scope where no hypotheses are given. What rules it
  out is below, under the better structure.

*An answer given while what it reads is open, in the kernel's readings.*
- Unit 30 (`3de088bd` to `e49f4de3`): `equation.rs` read a result whose
  number type had an open sign, width or precision by
  `named_by_constructor`, counting 64 bits down a step at a time, 90 s
  before LUS2002. Now it waits. **[report]**
- Open, a row of unit 62: `operators::comparison` counts an operand
  whose type waits on an unknown as having no type (`untyped &&
  proposition`) and picks `Natural` early. **[report]**

*"Absent" said of what failed.*
- Unit 20 (`c1995a56`): the walk took an instance whose declaration in
  the library had failed as absent, where the table answers that the
  program rests on a failure (`InTable::RestsOn`). **[report]** A
  three-valued answer read as two.

*The table it read, or a key that leaves out what the answer read.*
- Unit 25: a lookup that finds no instance is not recorded as something
  the block depended on (open; unit 54). **[report]**
- Unit 11b (`1484d1e6`): the oracle mutated a block once by a print of
  its terms alone, so two blocks that differ in what they import or
  state of a member were one, and 297 blocks were never mutated. The
  print now reads the print of each block it names and what it states
  of each member. **[code]**, the commit. One case: the key was widened
  by hand to what the answer reads, which is the record of reads of
  unit 54 for a block.
- Unit 16b (open, unit 33): opening and meetings compare the heads of
  two chains by their key alone, so `F(x).Owned` and `F(y).Owned` share
  one. **[report]**

**What is wrong.** Every one of these is an answer that does not say
what it rested on, used where that no longer held, or a "no" given of
something that rested on what was still open. The principles name the
remedy ("an answer keeps what it depended on", "wait in place of doing
again"), and the kernel's region keeps it, but only for its tables. The
elaborator and the answers that cross between the kernel and the
elaborator each keep it by hand, so each new index, memo, decider or
stage is a new place to forget it. Each fix above repaired its index or
its path; the next index starts without it. Two copies of the `Since`
counter already exist outside the region (`cuts`; the `stuck` list),
and the scan in `waiting_on` re-derives after the fact what the decider
could have recorded as it read.

**The better structure.** One record of what an answer read, one store
that keeps answers by it, and answer types in which "no" is made only
from a record that holds no open unknown.

- **`Reads`**, the record. The region already notes each read that can
  change; it notes it into one value instead of a counter. A reading
  begins with `region.since()` and ends with `region.reads(since)`,
  which gives:
  - the deepest refinement read, or none. Those in force are one path,
    so the deepest one names them all: the answer holds wherever it is
    in force (`in_force`, O(the refinements in force)). Today the
    counter can only say "read one, keep nothing";
  - the unknowns met unsolved: Agda's `Blocker`. Where it is not empty
    the answer is not final;
  - the variables it was stuck on (Agda's `StuckOn`): an answer that a
    later refinement of one of them may change, the "stuck" entries of
    the index of hypotheses;
  - whether it leaned on a provisional assumption: a cycle of the walk,
    a record being expanded, a `type` of the block not whole (Agda's
    `MissingClauses` and `UnblockOnDef`).
  It is a few words: the refinement is an index, and the unknowns and
  variables are short lists, empty in nearly every answer. The kernel's
  own run has no unknown (`Never`), so that part costs nothing there.
- **`Kept<K, V>`**, the store. A table of the elaborator whose entries
  carry their `Reads`, registered with the region as its own memos are:
  an entry made under a refinement goes when the refinement ends, one
  made after a checkpoint goes at the rollback, by lengths, and one
  read under a refinement that refines a variable it was stuck on is not
  read. The index of hypotheses, the closure's memo, `Dependents`
  (`loops.rs`), the run's `differ` and `inversions`, and every index a
  later unit adds are `Kept`. `run.refined` goes: the kernel's
  refinement is read where it is needed.
- **Answers in three values.** `Conversion::Different`,
  `Failure::Refuted`, a quiet failure and every "no" of the search are
  made by one function of the `Reads` of the reading that found them,
  which gives the blocked answer where the record holds an unknown. The
  constructors are private to that function; `contents::failed`, which
  builds a `Failure::Refuted` by hand to carry a part's splits (unit
  32), goes through it too. So `held_against_number`
  is not needed, `waiting_on` goes, `quietly` gives
  `Blocked(blocker)` beside `Refuted`, and the four callers that read
  open as no do not compile until they say what they do with a blocked
  answer. This is rustc's `ProcessResult::{Changed, Unchanged, Error}`
  with `stalled_on`, and its new solver's `Certainty::Maybe` beside
  `NoSolution`.
- **A value made in an attempt does not leave it given up.** A region
  value is an index; one made since a checkpoint has an index at or past
  the checkpoint's length, which the region can tell in O(1). An attempt
  is a closure (`attempt(check, |check| ...)`) whose result, where it is
  given up, passes a check that it holds no young value. A failure
  writes its message before the attempt ends, as `Failure::given_up`
  does by hand today.
- **A decider reads its goal, never the walk.** The hypotheses of a
  question are reached through its `Goal` alone: the lookups of the
  index of hypotheses take a `&Goal`, which answers from what it holds
  (`Within`, the hypotheses a waiting hole kept) or from the scope it
  stands in, and `quietly` and `hole_quietly` refuse where a goal is in
  work (`run.searching` is some): inside a decider a question is a part
  of the goal (`Goal::part`, `named_part`). This is Lean's discipline
  that a tactic reads the local context of its goal
  (`withMainContext`), held here by the type and not by habit. Small,
  about 200 lines: `unify.rs` (the lookups), `deciders.rs`,
  `judgment.rs` (its premise as a part), `contents.rs`.
- **A message is a function of the value.** `quote_settled` opens a
  projection of a value with a constructor at its weak head, so how a
  producer spelled a value does not reach a message. The runner's net
  that checks each shortcut off compares the diagnostics, code, place
  and data, not only the verdict; and the test of meetings compares the
  data of each diagnostic of a rewrite with the program's, where a
  rewrite (behind a name, through a tuple) changes the spelling and not
  the value.

**Size and what it touches.** Large, about 2,500 lines touched and fewer
standing after. The kernel: `value.rs` (`Since` becomes `Reads`, the
region notes the unknowns and variables it already knows it met:
`Region::stuck`, `Conversion::Stuck`), `walk.rs` (provisional answers
through the record), `convert.rs` (82 `Different` through one
function, mechanical). The elaborator: `unify.rs` (the index of
hypotheses on `Kept`, its `stuck` list and its numbers gone),
`deciders.rs` (`Failure` carries its `Reads`, `waiting_on` goes),
`equality.rs` (`cuts` goes), `elaboration.rs` (`Attempt` as a closure,
`differ`, `inversions`, `refined`), `tokens/request.rs`,
`tokens/moves.rs`, `rows.rs`, `measure.rs`, `contents.rs` (blocked
answers), `loops.rs` (`Dependents`).

**How to know it is done.**
- No module but the one that makes answers can write `Different`,
  `Refuted` or a "no" of the search: the constructors are private, and
  `luminus_cli/tests/structure.rs` lists the one maker.
- A table of the elaborator that keeps answers across statements is a
  `Kept`; the structure test refuses a `HashMap` field of `Elaboration`
  or of `OfStatement` that holds a `Value` and is not one.
- Two nets of the runner, each over every program, must give the same
  diagnostics as the plain run: one with every `Kept` and every cell of
  the region off (nothing kept), one that takes up every wait only at
  the end of the definition and the woken ones in reverse order. The
  first shows an answer kept beyond its conditions; the second shows a
  "no" given of something open, or an order that decides an answer.

## 2. Goals and proofs are values no rule typed

**What is there.** `luminus_elaborator/CLAUDE.md` says the elaborator
writes no term: each part it hands a rule is a `Typed` a rule answered.
That holds for the walk of the source. It does not hold for the goals
the elaborator asks its deciders and the proofs they give back: these
are values made by `Check::member_at` (`writer/writes.rs:428`), which
applies a member of the library to values "as evaluation applies it",
with no argument checked against its binder, through
`contents::library_value`, `memory_value`, `expression::equal_of_role`
and `library_applied`: 53 calls. **[code]** A goal of the wrong type is
then decided, proved, written, and refused by the kernel far from where
it was made.

**The instances.**
- Unit 27: a cast asked `Equal(T, Boxed, Grid)` with the two sides of
  different types; the deciders proved it by a contradiction in scope
  and the kernel refused the motive with a bare mismatch. Fixed for
  equations alone: `casts::equation_goal` checks the sides first.
  **[code]**
- Unit 19: LUS2006 for an instance with a decided premise, the type read
  at one mention and the call written at another. **[report]**
- Unit 25b: a decided proof with a lambda among its hypotheses, which
  the kernel infers and cannot (LUS7001); fixed by stating the type of
  each hypothesis. **[report]**
- Unit 18, found by 51a: the proof of a function type returning
  `Not(...)` written as one function of too many binders (LUS2008).
  **[report]**
- Unit 19: LUS5001 where a decided term's hypothesis was written as a
  value inside its closed function. **[report]**
- Unit 24: `Goal::sub` still makes a hole, so a part of a goal under
  binders or in a branch is refused (open, unit 32). **[code]**, the
  header of `deciders.rs`.
- Unit 20 (`c1995a56`): an instance could narrow its former's binders
  (`T: free Type` at `Array`, whose `T` is `linear`) and was then
  applied to any argument of the former, unchecked. Now refused at the
  instance's admission (LUS1015): the check of an instance's shape
  reaches it, for instances. **[report]**

**What is wrong.** The kernel is the only judge of these values, and it
sees them only as part of a finished proof. Every new decider and every
new goal is a new place where a goal of the wrong shape, levels or
binders can be written, and the error comes as a kernel refusal at the
definition, with no word of the goal that was wrong.

**The better structure.** A goal and a proof are built by the rule of a
call, run over values: `Check::applied(target, values) ->
Result<Typed, Mismatched>`, the rule of `call` with each argument fitted
to its binder by conversion, the mention made where the rule makes one,
so the levels and the site are the rule's. `member_at` becomes private
to the kernel's writer. A goal is then a `Typed`, and a goal of the
wrong type is refused where it is made, with both sides, as unit 27's
`equation_goal` does for one case. This is Lean's `mkAppM` beside
`mkApp`: tactics build with the one that infers and checks the types of
the arguments, and keep the raw one for terms they already typed.

**Size and what it touches.** Medium, about 800 lines: one rule in the
kernel's writer, the 53 calls of the elaborator moved to it, `Goal`
holding a `Typed`, `Goal::sub` gone in favour of `Goal::part`. The cost
is one conversion per argument of a goal, against a decider's search.

**How to know it is done.** `member_at` is not public; the structure
test lists its callers, the writer alone. The programs of units 19, 25b
and 27 above fail where the goal is made, with its two sides, or pass.

## 3. One decision written twice

**What is there.** Several decisions are written once to propose and
again to check, or once per path that reaches them, and the copies
drift. The review `s2` named one (finding 3, the end of a statement
chains its deciders by hand). Unit 18 made one driver for the deciders;
the stages around them were not made one.

**The instances.**
- The chain of stages at the end of a statement is written three times
  in `unify.rs`: where a woken decision is taken up (`:581`, the table
  and then the deciders, no hypothesis), at the end of a statement and
  of the definition (`:836`), and at the end of a statement again
  (`:2086`, the table, a hypothesis, the deciders). **[code]** Unit 25
  found two of them asking a hypothesis or a decider before the table,
  and changed each; unit 25b's default is a stage of the same chain.
  **[report]**
- Unit 15: two places decided whether a term needs its type written
  beside it; quote and the kernel's typing each decided when a `match`
  is "on a variable". **[report]**
- Unit 9b: what is chosen at compile time was decided by the elaborator
  and by the kernel; now the kernel's rule alone
  (`chooses_at_compile_time`). **[report]**
- Units 37 and 16: `Check::spent` (the search's reading of the log) did
  not count a use through `b.one` that the replay sends to the field
  (`through_refined`); unit 16 added `fields_out_of` to the search.
  **[report]**
- Unit 10b: `has_levels` counted sites the elaborator stated, where the
  kernel's walk derives the right ones; now derived. **[report]**
- Unit 21: the excuse of an ended path read in two places, now
  `Paths::never_returns`. **[report]**
- Unit 27: a part met its expected type through `checked` and
  `fit_or_cast`; now one. **[report]**
- Unit 40: a local function's signature was read twice, for the
  lifted path and for the closure; now once (`functions.rs`,
  `Signature`). **[report]**
- Unit 20 (`c1995a56`): the table of instances read the head of a goal
  by its own walk, and unfolded a judgment defined as a function type
  (`Plain`), filing the instance under the wrong slot and writing it as
  one call with too many arguments. Fixed in that walk
  (`operators.rs`, a judgment read by `judgment_goal` before its
  definition unfolds, one call for each function type). **[code]** That
  fix was a third copy of a reading the driver of deciders (`at_head`)
  and the kernel's `judgment_goal` each held. Unit 20 then made one
  reader (`2d13d55`, in its landing): `Check::goal_head` (kernel
  `shape.rs`) reads a goal a step at a time, gives each function type on
  the way to the caller and stops at the head the caller names, and
  answers `GoalHead::{Stopped, Waits, Result}`; the loops of
  `judgment_goal`, `reading.rs` `goal_function`, the deciders' `opened`,
  `at_head` and `answers`, `decide::head`, `operators` `applied` and
  `state_instance` call it (`ddf2121f`). **[code]** The copies are one
  function, and nothing refuses a ninth: no line of `structure.rs`
  lists the question (see "What refuses each kind"). Four
  loops over function types are left in `operators.rs` (`field_member`,
  `gives_tuple`, `held_by` and one in between); they open a member's own
  type to its result, not a goal, and are not this question.
- Units 30 and 43, the same function fixed twice on two branches:
  `operands_step` (`rules/convert.rs`) found the computed call only
  where it was the neutral itself, so a call under a `match` or a
  projection kept its operands unopened (unit 30, `273f439a`, on
  `main`: `to_integer` of a float a declared function gave; unit 43,
  `858bdcd` on `unit/43-76wwcx`: a word `fixed_integer_sum` gave). Both
  fixes walk the spine down to the call, open its operands and eliminate
  again; unit 43 kept `main`'s, so there is one walk. **[code]** Unit 43
  also makes the reading of numbers (`reading.rs`, `read_number`), which
  opened a waiting value by evaluation alone, ask `compared_step` where
  evaluation does not open it (`837d7be`, landing with unit 43): a
  closed word a declared function computes, `(3 + 1).sum`, was an atom
  to the kernel and a literal to the checker (LUS7001). A reader of
  steps outside the one list. **[report]**

  What let it be written: `compared_step` is one list of six steps
  (`cast_step`, `held_step`, `match_step`, `equation_step`,
  `checked_call`, `operands_step`), but each step finds the bottom of
  the spine by its own loop and eliminates again by its own code, and
  so do `computation.rs`, `floats.rs` and `constant.rs`: about nine
  walks of one spine (`(node.of, node.elimination)`). A step that
  forgets the walk sees only the top, which is this defect; a reader
  that forgets the list sees no step, which is 43's other half. The
  list is one place for which steps exist, not for how a step is
  reached.
- Unit 32 (`97dd92da`): eight readers of the type a stuck `match` takes
  its scrutinee at each asked `type_of_waiting`, and none read an
  `Array(T, n)` as `List(Content(T))`, so a `match` of `length`,
  `rep_cells` or `AllFull` stuck on an array was LUS9003. Now one
  reader, `Check::matched_type`, with `Known::Former` of `Array` stating
  its companions. **[code]** The kernel's copies are one function, and
  nothing refuses another: one is already left in the elaborator: `cases.rs:233`
  reads the type of what a `match` waits on by `type_of_waiting` and
  splits it by its constructors, so a split of an array as its cells is
  not made there. **[read]**, no program.
- Open, unit 32 (`library/programs/filled_slice_kernel.lus`, traced by
  unit 63): `Check::is_closed` counts a local that has a value as a
  variable, and `quote_closed` writes it as its value, so the search
  reads `length(take(4, drop(natural(i), cells)))` as an atom, the
  kernel reads it closed, and the certificate does not fit (LUS7001).
  Two definitions of closed. **[report]**
- Open, unit 32: the kernel's `found_in_scope` (`rules/equality.rs`)
  takes only propositions and ghost externals, where the elaborator's
  index of hypotheses takes facts too: two readers of the hypotheses of
  a scope. **[report]**
- Open, unit 26: the search chooses a candidate by conversion of the
  fixed pieces, and the unifier decides when the token is written: two
  comparisons of one pair. **[report]**

**What is wrong.** Each pair is a rule with two texts. The principle is
"one implementation of each thing"; the reports show it broken in the
two places it is easiest to break: where the elaborator predicts what
the kernel will decide, and where several entry points each run a chain
by hand.

**The better structure.** For the stages: one list of stages, each a
function of an unknown to an answer of cause 1 (solved, failed, blocked
on), and one driver that runs the list in its order from the end of a
statement, from the end of the definition and from a wake, and keeps a
blocked answer as the wait. What differs between the three entry points
is the `When` already passed to the deciders, not the list. For the
rest: no new mechanism; each pair is merged in the unit that meets it,
and the plan lists the open ones (40, 32, 26).

For the steps of a rule that compares: `compared_step` walks the spine
of a neutral once, to its bottom, and offers each step the call there
(`fn(&mut Check, Call) -> Option<Value>`); what the step gives is
eliminated again by that one walk. `computation.rs`, `floats.rs` and
the reading of numbers ask `compared_step` and walk no spine of their
own. A step is then a function of the call alone, and cannot be written
to see only the top.

**Size and what it touches.** The driver of stages is small to medium,
about 400 lines of `unify.rs`, and depends on cause 1's answer type.
The one walk of the steps is small, about 300 lines of `convert.rs`,
`equation.rs`, `computation.rs` and `floats.rs`, fewer after.

**How to know it is done.** `from_table`, `hypothesis` and `decide` are
each called from the driver alone. No step of `compared_step` takes a
neutral, and the structure test lists the one loop over
`(node.of, node.elimination)` that finds the bottom of a spine for a
step. The second net of cause 1 (waits
taken up late and in reverse) runs through the one list.

## 4. A table of the compiler repeats the library

**What is there.** Known since `s1` finding 2, `s2` finding 1 and `s3`
findings 3, 4 and 7: roles and tables by name stand where the library
can state the fact. The units remove them one by one (19 `judged_former`
and 14 roles; 23 one role for an operation; 25 the 32 roles of
instances and the operator tables; 29 eleven fixed-integer lemmas; 31
fourteen roles and 300 lines of tables in `contents.rs`). **[report]**
257 roles remain in `roles.rs`, with the moves of `tokens/`, the cells
filled in `contents.rs` and `valid.rs`, and `HELD` in `operators.rs`.
**[code]**

**What recurs.** Each removal uncovers library lemmas that never stood:
unit 31's `take` and `drop` length rules and the `drop` content rule,
rules in one block never checked against each other; unit 19's `Name`
and `ThreadId`, objective only by class, and `rep_objective`; unit 25's
two decisions whose roles had no declaration and a ghost decision that
cannot fill a running field; unit 17b's forty role texts copied by
hand. **[report]** A table let the compiler use a lemma without the
check its general reader runs on every other lemma.

**The structure.** No new mechanism: the removals the plan already
holds. What follows from the instances is a rule for the order of work:
a role is checked by every reader it has (unit 17b's rule), and a unit
that removes a table budgets for the library lemmas it will find wrong.
Units 26 (moves), 32 (cells filled) and 48 (`Valid`) remove the rest.

## 5. The kernel admits a part it does not read

**What is there.** A form that carries evidence holds parts its rule may
not read. The oracle shows the kernel each mutant, and a mutant of a
part nobody reads is admitted: a defect of the oracle's measure and a
term that is not minimal.

**The instances.**
- Unit 51a: a hypothesis of a decided term the reading read as no fact
  was skipped, so poison in its place was admitted
  (`tests/equality/refuted_by_injectivity.lus`). Now refused.
  **[report]**, `rules/decided.rs` header **[code]**.
- Unit 25: a fact no step of the certificate uses still stood; proofs of
  `Objective`, `Splits` and `Capturable` admitted a hypothesis nothing
  reads; `check.sh`'s one mutant of each kind did not tell a needed
  hypothesis from an unused one. **[report]**
- Unit 51a: a block that failed termination still went to the kernel and
  was admitted with its definitions assumed. **[report]** A driver
  defect of the same family: what stood was not what was checked.
- Unit 20 (in the queue, `unit/20-d2qhvo`): a decided term's hypotheses
  are those a step of the certificate names (`Reading::named`, one
  function the kernel and the elaborator call), and a judgment's those
  a part of the walk asks. It reports what is left: steps of a
  certificate that derive a fact no later step uses; a judgment's fact
  counts as read where it was consulted, not needed; and a cast's proof,
  a quotient's `respects`, a branch's equations and a judgment's premise
  that is a fact each check their parts with no shared rule.
  **[report]**

**What is wrong.** Which parts a rule reads is decided rule by rule, so a
new form of evidence can forget it, and the oracle cannot tell a part
that matters from one that does not.

**The better structure.** Unit 20's proposal holds, and it is the same
idea as cause 1 applied to the kernel's evidence: a rule that checks
evidence returns the parts its answer read, and admission refuses a term
that holds a part outside them, one rule for `decided.rs`,
`certificate.rs`, a cast, `respects` and a branch's equations. Where the
parts can be derived from the evidence, they are not stated beside it:
the hypotheses of a decided term are those its certificate names, and
the steps of a certificate kept are those the last step reaches (a walk
of a graph, O(the steps)). A judgment that consults a fact the structure
also answers is left as unit 20 decided: the term need not be minimal
there, only every part of it read.

**Size and what it touches.** Small to medium, about 500 lines of the
kernel: `certificate.rs` (reach from the last step), `decided.rs`,
`cast.rs`, `matching.rs` (`respects`, the equations of a branch).

**How to know it is done.** Every mutant of a part of each evidence
form is refused, by its try in `check.sh` (which shows every mutant
since unit 11b) and whole under `tunings=all`, a mutant of a fact the
certificate does not need among them.

## 6. A thing named by where it sits

**What is there.** A part identified by its order, its position, its
name or a copy of a handle, where the structure could hold it as a value.

**The instances.**
- Unit 12 (open, 41b): the kernel decides which function is "the body
  awaited" by order, and lets the next function rule claim a join
  point's binders. **[report]**
- Unit 37 (open, 41b): `Telescope` is `Copy` and writes its frame in
  the region, so two copies given different values overwrite each
  other. **[code]**, `rules/typing.rs:105`.
- Unit 15 (`s3` finding 8): which part a block ends was told by the
  identity of the type it was checked against; now read from the node.
  **[report]**
- Unit 16b: the kernel's signal "the other arguments are done" was read
  as a binder at the fuel path. **[report]**
- Unit 11b: a copy took the tries inside it by occurrence numbers the
  change had shifted. **[report]**
- Unit 11b (`1484d1e6`): a run wrote other blocks from run to run. The
  standard hash maps iterate in the order of a hash seeded per process,
  which for a key holding an address changes with the allocator; and
  the hypotheses in scope stood in the order of the addresses of the
  blocks their heads name, so a decided hole wrote `many` in one run and
  `holds.0` in another. A lint refuses it again: every map and set is
  `luminus_structures::Map` or `Set`, which iterate in the order of
  insertion, `clippy.toml` refuses the standard ones, and the hypotheses
  stand in the order they were entered. **[code]** The kind is ruled out
  by structure. Keys still name a block by its address
  (`constructors::address`, `Arc::as_ptr` in `equality.rs`), which no
  longer orders anything.
- Unit 1b: an attribute was read by its place or the shape of its
  argument. **[report]**
- Units 17b, 25, 29: a role's expected type compared binder names; a
  call fills some binders by place and some by name. **[report]**

**What is wrong.** The principle "equal by its shape is the same object"
puts names, places and numberings beside the structure. Each instance
put one inside it, as the identity of a part.

**The better structure.** No one mechanism. Unit 41b holds the two that
are open: the awaited body is a value the rule is given, and a
telescope cannot be copied. A protocol value between the kernel and a
driver is a variant of an enum, never a sentinel in the range of
another.

## What refuses each kind

A fix is done when writing the defect again fails in the commit that
writes it: a type, a lint (`compiler/clippy.toml`) or a line of
`luminus_cli/tests/structure.rs` (`scratchpad/foundation/units.md`).
Read so, the fixes this review called "at the mechanism":

| Fix | What refuses the defect written again |
|---|---|
| Unit 11b, the kernel's rollback | A type: `Region::checkpoint`, `Count::mark`, `State::mark` and `Recursion::mark` take each struct apart with no `..`, so a field added does not compile until it is named. A field named `_` is not restored; that is in the diff, not refused. **[code]** |
| Unit 11b, the order of maps | A lint: `clippy.toml` refuses `HashMap` and `HashSet`. **[code]** |
| Unit 20, one reader of a goal's head (`goal_head`) | Nothing. No line of `DECIDERS`; a ninth loop to a goal's head compiles and passes. |
| Unit 32, one reader of a scrutinee's type (`matched_type`) | Nothing, and a second reader is already there (`cases.rs:233`). |
| Units 30 and 43, one walk in `operands_step` | Nothing; each step still walks the spine itself. |
| Unit 24, one budget for a question (`Searching`) | Nothing: `decide` takes a bare `&mut u64`. |
| Unit 20, an instance that narrows its former's binders | The kernel's rule refuses every such instance (LUS1015) and a program stands in `tests/`. A defect of a rule, refused by the rule; nothing to write again in the code. |
| Unit 18, `stopped`; unit 28, `deciders::given_up` | Nothing: another site can give up an attempt by hand. |

Each "nothing" above can be a line of `DECIDERS` today, in the commit
that reads it, before the structure of the cause it belongs to lands:
the pattern and the one function that may match it.

| Question | Pattern | The one place |
|---|---|---|
| The head of a goal | `FunctionType(_) = check.weak_head(` in the deciders, `decide.rs`, `operators.rs`, `definition.rs`; `judgment_goal` | `Check::goal_head`, and the four readers of a member's own type in `operators.rs`, each with why |
| The type a `match` takes its scrutinee at | `.type_of_waiting(` where constructors are read | `Check::matched_type`; `cases.rs:233` moves to it |
| The bottom of a spine, for a step | `(node.of, node.elimination)` in `convert.rs`, `equation.rs`, `computation.rs`, `floats.rs` | the one walk of `compared_step` (cause 3) |
| A question asked inside a decider | `quietly(` and `hole_quietly(` in a decider's module | none: a decider asks `Goal::part` (cause 1) |
| Giving an attempt up | `give_up(` | `elaboration::stopped`, `deciders::given_up`, and the attempts that keep nothing, each listed |
| A goal built by hand | `member_at(` in the elaborator | none once unit 63 lands (cause 2) |
| Closed | `.is_closed(` and `quote_closed` | one function both ask (cause 3, `filled_slice_kernel`) |

A pattern of text catches the next copy written the same way, not every
copy: a type is stronger where one can be written (cause 1's private
makers of "no", cause 2's `Typed` goal, cause 3's step of a call).

### Each principle, and what fails when it is broken

`CLAUDE.md`, How a design is judged. "Today" is what fails in the
commit that breaks it, read in the code; a principle with nothing there
is one whose defects will keep coming.

| Principle | What fails today | What could |
|---|---|---|
| The right structure, not tuning | Nothing | Nothing mechanical: a review |
| The least that is the most capable | Nothing | Nothing mechanical |
| The general case, nothing by the name of the library | `DECIDERS`: one lookup of a role (`.roles.get(`); a role the elaborator writes is checked against its text at its attribute (unit 17b) | Nothing refuses a new role or a table by name; the count of roles (257) is in no test |
| One place for each piece of information | Nothing in the elaborator; in the kernel, the region's memos are cut by its refinements and attempts | Cause 1's `Kept`: a memo of the elaborator that is not one fails the structure test; `run.refined` goes |
| One implementation of each thing | `DECIDERS` (17 questions by pattern); the elaborator names no builder of terms; the oracle and the rules name nothing of the writer | The lines above; cause 3's one walk of the steps |
| Equal by its shape is the same object | Nothing; terms are interned | A line refusing `Arc::as_ptr` as a key outside the places listed (`equality.rs`, `constructors::address`) |
| The cost follows what is read | Programs at a size and at twice it (`tests/elaborator.rs`), for the cases written | Nothing general |
| Only what was asked for exists | Nothing | Nothing mechanical |
| Whoever searches leaves evidence | The oracle and the rules name nothing of the writer; the kernel's run has no unknown (`Never`) | Holds |
| Wait in place of doing again | Nothing: `Conversion::Different` and `Failure::Refuted` are made anywhere | Cause 1: "no" made by one function, private constructors |
| An answer keeps what it depended on | The region's cells are written only through `keep_step` and `keep_weak_head` (`write_cell` private); rollback by type; `Logs` by its macro; the nets of tunings and shortcuts, on verdicts | Cause 1: `Reads` and `Kept`; the nets on diagnostics |
| A sequence is a loop over an array | `RECURSIONS`: every recursion passes a guard or is listed | Holds |
| What is finished does not change | Blocks are frozen; `Typed` is not `Send` | `Telescope` not `Copy` (41b) |
| The types carry what a test would guard | Nothing checks it | It is what this table asks of each of the others |
| A defect that recurs is a defect of the structure | `units.md`: a report names what refuses each defect; this file | A process, not a check |
| A limit only refuses | `CONSTANTS`: every integer constant said a bound or a tuning; the nets of tunings and shortcuts | The nets compare diagnostics, not only verdicts |

The kinds that keep coming are those of the rows where nothing fails:
one place for information, one implementation beyond the 17 listed
questions, waiting, what an answer read, and equal by shape. They are
the causes 1, 3 and 6 of this review.

## What was not one cause

- **A budget or an order local where it should be of the whole.** The
  budget instances were fixed where they were met: unit 24 made one
  budget for a goal and every goal asked under it (`Searching`; nothing
  refuses a search that makes a budget of its own, since
  `luminus_decide::decide` takes a bare `&mut u64`), and unit 18
  limited splitting to a goal `Empty` of its own. What is left in 30b
  (64 splits tight, a runaway ending on `unfoldings`, `gcd` not counted)
  is what a step counts, a measure of its own, not a recurring defect.
  The orders that changed answers are the chain of stages, cause 3.
  The others are decisions of the language, not defects: an instance
  counts from its statement on (25), a member's status is chosen by the
  rules of its file (31).
- **Watched, not yet a cause: what a join keeps.** Unit 43 holds two
  programs where facts are dropped at a meeting of paths whose inputs
  were all known: after a `match` with a side that leaves, the side that
  falls through keeps no facts; an inner loop carries a variable written
  only on a path that jumps to the outer loop. Unit 15's row reached on
  two paths was a meeting decided before its inputs were known, which is
  cause 1, not this. One unit's report so far; a second makes it a cause
  of `meetings.rs` and the loops of unit 41. **[report]**
- **Of their own:** unit 23's doubling cost (sharing, fixed at the
  mechanism); unit 10's growing copies (LUS6004); unit 39's audit row
  and first marker; unit 31's rules never checked against each other
  (fixed); unit 21's oracle mutants owed; unit 20's `bytes.lus`
  lemma, refused by unit 19's rule of captures on `main` too, since no
  test loads that module (unit 51 checks the library whole); unit 20's
  `Plain(Unaligned(T))`, which waits for `rep` at `Unaligned`; a lambda
  that captures a premise that is no judgment, judged failed, which only
  refuses.

## Every open item of the plan, by cause

| Item | Cause |
|---|---|
| 11b, from 25: `check.sh`'s sample does not tell a needed hypothesis from an unused one | Answered by 11b: `check.sh` shows every mutant by a try. What is left is 5: a mutant of a part the kernel does not read is admitted |
| 11c, operators the oracle lacks | Its own: moving a statement, swapping an address, changing a result type and mentioning another local are edits, not parts of a form |
| 20, from 21: `create` needs `NoMask` | Its own (a feature) |
| 20 and 26, from 10b: the first caller of `instance_at` adds its program | Done: unit 19 added the read of an instance to `tests/levels/stated_reads.lus` |
| 20, from 25: a fact no step uses stands; judgments admit unread hypotheses | 5; unit 20 closes the first part |
| 26, from 13: forgetting by the equation form | Its own |
| 26, from 16b: split and join always use `Access`'s moves | 4 |
| 26, from 16b: a fixed piece compared by conversion only | 3: the search and the unifier compare one pair twice |
| 28b, from 27: two calls differ at an argument whose cast does not compute | Its own (what the closure sees); no program yet |
| 28b, from 31: matching modulo the closure | Its own; no program yet |
| 29, all items | Done (29 landed; `fits_expected` no longer compares names, 6) |
| 30, from 21: an order passed through as a key | Its own |
| 30, from 10: `[0; n]` with `n` a key | Its own |
| 30b, from 24: a field of a case that reads an earlier proof field (OutOfScope) | 1, the place it was read at, inferred from the symptom: a part made under a case's binders written where they are not |
| 30b, from 24: the budget of 64 splits; a runaway on `unfoldings`; `gcd` not counted | Its own: what a step counts |
| 32, from 13: `found_in_scope` takes no fact | 3: two readers of the hypotheses of a scope |
| 32, from 18: `held` of an array parameter read through its cell | Its own |
| 32, from 24: `Goal::sub` makes a hole | 2 |
| 32, from 31: the `cells_filled` table | 4 |
| 32, from 31: `.Nil` at `u8` never matched | Its own (a key of the tree) |
| 32, from 31: a lemma stated as `Computes` infers its binders less well | Its own |
| 32, `filled_slice_kernel.lus` | 3: two definitions of closed (traced by unit 63) |
| 33, from 16b: heads compared by their key only (`F(x).Owned`, `F(y).Owned`) | 1: a key that omits what the answer depends on |
| 38, from 37: the mend's index equation | Its own |
| 38, from 14: an erased field in a cell | Its own (the text decides) |
| 40, from 9b: a signature read twice | 3 |
| 41, from 11: `Dependents` uses the prefix test of the index of hypotheses | 1: a `Kept` |
| 41, from 12: a binding that shadows a written variable | Its own, untested |
| 41, from 12: a call that comes back in a `tracked` function | Its own |
| 41, from 12 by 22: LUS2001 blamed at the `.Zero` end | Its own (41's walk with the parts as unknowns) |
| 41b, from 12: the awaited body by order | 6 |
| 41b, from 37: `Telescope` is `Copy` | 6 |
| 42, from 1: `log` | Its own |
| 43, from 10: a type that holds itself by value | Its own |
| 48, from 24: a stuck primitive scrutinee counts as waited on | 1: what a rule is stuck on is the `Reads` of its reading |
| 49, from 7: LUS6015 | Its own |
| 49, from 25b: an operator written with the instance's binders left out | Its own |
| 50, from 22: the printer's items | Its own |
| 50, from 17: `under-proof` writes `Equal` by name | 4 |
| 50, from 21: a call's fault at a part of the call | 1, the place it was read at: it takes the place in force after the arguments |
| 50, from 9b: `CopyFails` with no data | Its own |
| 51, from 16b and 25b | Its own |
| 54, from 7 and 2 | Its own |
| 54, from 17: `roles_read` read by nothing | 1: the record of what a block depended on |
| 54, from 25: an absent instance is not recorded | 1: a "no" depends on the table, as Lean's cache of instances keys by the local instances |
| 55, from 6 | Its own |
| 60, from 7, 21 and 10 | Its own (the table of instructions) |

## What follows for the plan

Three pieces of work by cause come before the units that would keep
meeting their kind. Each is a unit of its own, and none waits on a unit
of stage 2.

1. **What an answer read** (cause 1, with the driver of stages of cause
   3, which needs its answer type). L+, about 3,000 lines touched. Before
   26, 30, 32, 33 and 41: each adds an index, a stage or a search, and
   each would otherwise meet the kind again. It empties 41's item from
   unit 11 and 48's from unit 24, and gives 54 its record of reads
   (`roles_read`, the absent instance). 30b's OutOfScope is checked
   against it.
2. **Goals by the rule of a call** (cause 2). M, about 800 lines. Before
   32 and 26, whose deciders build goals. It takes `Goal::sub` out of
   32.
3. **Every part of evidence read** (cause 5). S to M, about 500 lines,
   after unit 20 lands. It is what 11c's
   mutants are measured by.

Cause 4 needs no unit: 26, 32 and 48 remove the rest of the tables, and
each should plan for library lemmas that never stood. Cause 6 is 41b as
it stands. 28b and 30b's items have no program, or are measures; they
wait until a program shows them, and 30b's OutOfScope moves to the
first piece. 11c stays a unit of its own after 11b.

## How established checkers hold the same thing

- **Lean 4.** `inferType` keeps an answer only where the term has no
  metavariable and the type found has none
  (`Lean/Meta/InferType.lean`, `checkInferTypeCache`: `e.hasMVar` and
  `type.hasMVar`), so its cache needs no rollback when an attempt
  restores the metavariable context. The cache of instances keys by the
  local instances in scope as well as the type, records the
  dependencies of each entry (`deps := entryDeps log`), and shares an
  entry across contexts only where it mentions no local, no
  metavariable and no universe parameter (`SynthInstance.lean`,
  `cacheResult`). What transfers: the key of a kept answer holds
  everything it read, or the answer is not kept outside its context;
  and a "has an unknown" bit on a term makes that question O(1), which
  Luminus values lack (`convert.rs` says so of the closed bit).
- **Agda.** Reduction answers `Blocked { theBlocker }` or `NotBlocked {
  blockingStatus }` (`Agda/Syntax/Internal/Blockers.hs`): a blocker says
  which metas, problems or definitions must change for the answer to
  change (`UnblockOnMeta`, `UnblockOnDef`, `UnblockOnAll`/`Any`), and
  `StuckOn` says it is stuck on a neutral that no solution unsticks.
  Conversion postpones a comparison that is blocked instead of failing.
  This is the type of cause 1's answers, and "stuck on a variable"
  that a refinement may unstick is the case Agda does not have, since it
  substitutes into the context where Luminus refines without
  substituting.
- **rustc.** A pending obligation records the inference variables it is
  stalled on and is not processed again until one changes
  (`rustc_trait_selection/src/traits/fulfill.rs`,
  `PendingPredicateObligation::stalled_on`), and processing answers
  `Changed`, `Unchanged` (not enough is known) or `Error`, three values.
  The search graph of the new solver keeps provisional results out of
  the global cache until the cycle head ends, which `walk.rs` already
  follows. The query system records what each query read and keeps its
  result keyed by that (the dependency graph), which is what unit 54
  builds for blocks and cause 1 builds inside one.
- **What does not transfer.** Lean and Agda give a branch new variables,
  so an answer about a term inside a branch is about another term and
  needs no key for the branch. Luminus defines the same variable for the
  extent of a branch (`value.rs`, Refinements), which is cheaper and is
  why the refinement has to be in the record.

## Defects reported after this review

The coordinator sends each closing report's defects. For each, this file
says which cause it is an instance of and which of a type, a lint or a
line of the structure test refuses it written again, or that none does, and a kind that has appeared twice with no
structure ruling it out becomes a cause here.
