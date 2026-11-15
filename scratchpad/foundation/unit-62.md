# Unit 62: what an answer read

Cause 1 of `audit/s4/review.md`, with the one driver of stages of cause 3.
The aim: after this unit, a new index, memo, decider or stage that forgets
what its answer read, or says "no" of something still open, does not
compile or fails a test of structure. Paths are under `compiler/crates/`.

## What was run first

The review found some instances by reading only. #1011 wrote a program
for each, and they were run on `main` 78143195. A control is the same
program with the unknown given in time.

| Instance | Today | Control | Verdict |
|---|---|---|---|
| `tokens/request.rs` `prove` read as no (`moves.rs`) | LUS4019 at `keep` | passes | a row |
| `rows.rs` `hole_quietly` open read as no | LUS2002 at the `match` | arguments swapped: passes | a row |
| `casts.rs` `decided_equation` open read as no | LUS2001 at `x` | `n = k`: passes | a row |
| `measure.rs` open read as unproved | LUS5005 | LUS5005 too | shows nothing: the measure does not split `k` |
| `casts.rs` `of_type` | LUS2019 before any goal | | withdrawn by #1011 |

All three rows have the same shape: an answer that follows the order in
which the unknowns are solved. After step 1, rows gets past the
quotient's proof, which it leaves to the stages, and stops at the type
of the literal in the copies of the branch, a second unknown the
quotient's rule reads (step 2 traces it).

## What the code holds today

The record exists in pieces, each kept by hand:

- `Check::rule_waits` (`rules/check.rs`) is an `Option<U>`: "a rule
  waited on this unknown". Eleven sites set it by hand (`layout.rs` five,
  `equation.rs` three, `computation.rs`, `floats.rs`). Three readers
  save and restore it by hand (`compare_pairs`, `waits_on`, `copies.rs`).
  `compare_pairs` turns a `Different` into `Stuck` where it is set. Unit
  29's held call is a reader that met an unknown and did not set it
  (`is_closed`); `630cd07` fixed that one case with a check before the
  general path.
- `Region::since`, `read_refined`, `keeps`: a counter of reads that rest
  on a refinement, for the cells. The same shape is written a second
  time as `cuts` in `equality.rs`, and a third time as the `stuck` list
  with entry numbers in `unify.rs` `Hypotheses`.
- `deciders::waiting_on` looks for an unknown after a failure, in the
  goal and the hypotheses, in two places, and only `When::Statement`.
  So a quiet goal splits a provisional failure by cases, which #1011
  found.
- `Conversion::Different` is a plain variant, built in 59 places of
  `convert.rs` and 10 elsewhere, one of them in the elaborator
  (`roles.rs`).
- `Failure::Refuted { .. }` is a struct literal in 9 deciders.
  `Quietly::Open` mixes "waits" with "no decider".

## How established checkers hold it (read in their code)

- **Agda.** `Blocked { theBlocker }` comes back with the value from
  reduction (`Syntax/Internal/Blockers.hs`). Conversion turns any
  `TypeError` raised under a head blocked on a meta into a postponement
  (`Reduce.hs`, `blockOnError`). That is a check at the catch site, so a
  "no" after an open read is hidden, never wrongly asserted.
  `NotBlocked` costs one tag.
- **rustc.** The old solver has `ProcessResult {Unchanged, Changed,
  Error}`. `stalled_on` is derived from the obligation's free variables,
  not from what selection read. The new solver has `Certainty::Maybe`
  beside `NoSolution`, in the type. The search graph keeps an entry out
  of the global cache while its `CycleHeads` are open. `probe` has no
  barrier against a value leaving it: `fudge_inference_if_ok` repairs
  that by hand.
- **Lean 4.** The synthesis cache keeps `RecordedDeps` as a side log
  merged into the parent query, checked on lookup, and rolled back by
  stamps. A read that was not recorded panics, and a debug mode
  recomputes on a hit and compares (`SynthInstance.lean`). Lean tried to
  track meta-independence for `isDefEq` answers and gave it up for a
  reset at each top-level call (`checkpointDefEq`). So the record has to
  be cheap where nothing is open, or it loses to a reset.

What is taken from them: the record is a side log in the region, not a
field of every answer (Lean). It is read only where a "no" is made
(Agda's catch site, made the one maker). The "no" and the "not yet" are
two values of the type (rustc's `Certainty`). A memo keeps entries with
the stamp of what they read and checks it on lookup (Lean's
`RecordedDeps`). A net turns every memo off and compares (Lean's
`checkHit`). None of the three keeps a value made in an attempt from
leaving it; here the types do.

## The design

### The record: a log in the region, read where an answer ends

The review proposes `Reads` on every answer. Conversion is the hottest
path, so this design keeps the record where the kernel already keeps
reads that can change: in the region, beside `dependent`.

- `Region::met: Vec<U>` holds each unknown that a read found unsolved
  where a rule reads its head. It is written in one place,
  `State::read`, where `weak_head`, `force` and `eliminate_value` give
  back a value whose head is an unsolved unknown. Every rule reads heads
  through them, so no rule notes anything by hand. Evaluating a term to
  an unknown reads nothing of it and notes nothing. Noting every exit of
  the machine made `waits_on` wait on an argument that merely is an
  unknown (`memory/filled.lus`). An unknown met again is noted again:
  dropping repeats in a row hid it from a reading that began between the
  two (`arithmetic/waits_before_cases.lus`). `rule_waits` goes with its
  eleven setters and three save-and-restore sites.
- A probe of a turn of conversion that only accepts or only ends the
  turn (`single`, `linear_one`, `array_as_cells`, `held_against_number`),
  and a comparison tried first and passed over (`passed_over`), take back
  what they read (`Region::unmet`): the answer comes of what follows.
  Agda takes its blocker from reducing the two sides alone (`reduceB` in
  `compareAtom`), which this follows. A probe that forgets leaves a
  difference stuck, never a wrong "no". A trial whose own answer is
  given (`atoms_compared`, the arguments of two mentions) keeps its
  reads.
- A reading begins with `Region::since() -> Since`, now the counter of
  refinement reads and the length of `met`, 8 bytes and `Copy`. It ends
  with `Region::reads(since) -> Reads`: whether it read a refinement,
  the deepest one in force it read, and the first unknown met since that
  is still unsolved. A `Since` is a value, so nested readings need no
  saving and restoring.
- A rollback leaves `met`: what an attempt given up read is what its
  answer, which leaves it, rests on (`waits_before_cases.lus`: the
  arithmetic runs in an attempt). The elaborator's `give_up` drops the
  unknowns the attempt made (`keep_met`), and the head of each top-level
  statement empties it, where no reading is open. The kernel's own run has no unknown, so it
  never writes `met`.

**Cost.** Where nothing is open, which is nearly always: a reading costs
two `u32` loads when it begins and one comparison when it ends. The
kernel's run pays that and nothing else: the write into `met` is on a
branch that is dead by type there (`Never`). Where something is open:
one `u32` pushed per meeting, at most the meetings of one statement.
Reading the record is O(the entries since), each one lookup of a
solution.

### One maker of each "no"

- `Conversion::Different(No)`, where `No` is a struct with a private
  field in `convert.rs`. Its one maker is `Check::different()`. That
  maker reads the reading of the innermost step of conversion in work
  (`Check::comparing`, set by each turn of `compare_pairs`, the one
  place that saves and restores it). Where that reading met an unsolved
  unknown, the maker gives `Stuck(unknown)` (not in `AsWritten` mode, as
  today). A reading is one turn of the loop, so a difference found in a
  later pair, which read nothing open, stays final: `(?a, 1)` against
  `(2, 3)` is different. A site outside conversion
  (`computation.rs`, `reading.rs`, `class.rs`, `equality.rs`,
  `rule_stands.rs`, and `roles.rs` in the elaborator) calls
  `Check::different_since(since)` with the reading it began.
- `Failure::Refuted(Refutation)`. Its fields are private to
  `deciders.rs`, and a decider makes one by `Failure::refuted(..)`. The
  driver begins a reading where it asks a decider, a contradiction and
  cases (`asked`, `proved`). Where the reading met an unsolved unknown
  other than the hole, it turns `Fails` into `Waits(unknown)`, for every
  `When`. `waiting_on` goes.
- `Quietly::{Proved, Failed, Blocked(Unknown), NoAnswer}` replaces
  `Open`. The callers of `quietly` and `hole_quietly` have to say what
  they do with `Blocked`. Each waits (step 2).

### One driver of stages (cause 3)

What `main` holds: the stages are run by hand in four places of
`unify.rs`: `settle` (the end of a statement, and of the definition with
`at_last`), `settle_hypotheses` (a scope that closes before its
statement ends), and `drain_since` (a woken `Waits::Decision`, which
asks the table and the deciders and no hypothesis). Each runs its own
subset in its own order, and the end of a statement runs them unknown by
unknown, so the default of one unknown is given before the decider of
the next one is asked.

- **The list.** `Stage::{Token, OneValue, Table, Hypothesis, Deciders,
  Default}`, in that order, one array. Each is a function of the open
  unknown (`Open`: the unknown, its type, place, role and refinement,
  read once from its entry) and the `Ending`, to
  `Staged::{Solved, Waits(Unknown), NotMine}`. A failure is an error,
  reported by the stage where its `When` says so.
- **The endings.** `Ending::{Scope, Statement, Woken, Definition}`: a
  scope that closes before its statement ends, the end of a statement,
  a wake, the end of the definition. One function says which stages each
  runs and with which `When` the deciders are asked; nothing else
  differs. `Scope` runs the table, a hypothesis and the deciders, since
  a default given before the statement ends fixes what the statement
  would. `Definition` runs no default, since the statement gave it.
- **The order is stage by stage, not unknown by unknown.** Over the
  unknowns of a statement, every unknown takes a stage before any takes
  the next, so every default comes after every other stage of the
  statement. This is Rust's fallback, which runs only once no obligation
  can be selected; with the waits it is what makes an answer not follow
  the order of the unknowns: a decider that reads an unknown a later
  default fixes is blocked, waits, and is woken by the default.
  `propositions_with_unknowns`, which answers several holes together, is
  the joint form of `Hypothesis` and stays after the list.
- **The wait is kept by the driver.** A stage that answers `Waits(on)`
  is kept as `Waits::Stages(unknown)` on `on`, and a wake runs the list
  again with `Ending::Woken`. `Waits::Decision` goes; the deciders keep
  only the hypotheses of the scope (`kept_decisions`).
- `from_table`, `hypothesis` and `decide` are called from the stages
  alone: a line of `DECIDERS` each (row 4).

**The second net (row 3).** A field of `Tuning` (`luminus_kernel`,
`run.rs`), `woken: Woken::{InTurn, LastReversed}`: with `LastReversed`
nothing woken is taken up until the definition ends, and then in the
reverse order of the wakes. `tunings` runs every program so, as any
tuning, and the diagnostics must be the same.

**The quiet callers.**

- `rows.rs` already leaves a blocked proof to the stages (step 1). What
  is left is the literal in the copies of the branch, traced in the
  step.
- `casts.rs`, `decided_equation`: where the quiet goal is blocked, the
  cast is written with its proof a hole the stages decide. The entry of
  that hole says what its failure is reported as: LUS2001 with both
  types, the error the cast stood for (`Purpose::Hole`, a field read by
  `deciders::reported`).
- `tokens/request.rs`, `measure.rs`: see "Moved out" below.
- `contents.rs` asks only parts of its goal since step 1; nothing.

**Inside a decider.** `quietly` and `hole_quietly` refuse where a goal
is in work (`run.searching` is some), and the two asked from inside a
decider today, `decided::from_given` (the closure of `equality.rs`) and
`judgment.rs`'s premise if any is left, become parts of the goal
(`Goal::part`). A line of `DECIDERS` lists who may call `quietly(`.
The budget of a search (`Searching`) is made only by the driver's
`run`: `decided.rs`, `searched`, takes the question in work's and never
a fresh one of the limits.

**`operators.rs`, `comparison`**: an operand whose type waits makes the
comparison wait on it, and picks no `Natural`.

### Moved out of step 2

- **The moves program** (`tokens/`). A blocked request has no right
  answer within its statement: the moves it would write go in front of
  its call, and every later request at its address reads the tokens
  those moves leave. Waiting there needs the request's moves reserved
  in front (`Check::reserve`) and every later request at the same
  address waiting on it, a sequencing of the search the search does not
  have. That is the search's design (unit 26 rewrites every move over a
  trait), and too large to carry here. In step 2 a blocked request is
  no "no": it stops, with LUS2002 at the unknown it read ("cannot infer
  `n`; write `n = ...`"), so the program says what to write instead of
  a part it does not lack.
- **The measure** (`measure.rs`): a column blocked at a call is not
  "not decided there". With no program that shows it, step 2 gives the
  measure's search a third answer, and a measure that found no column
  because one was blocked says LUS2002 at the unknown, as the moves do.

### One store of kept answers

- `Kept<K, V>` (elaborator, `kept.rs`) is a table whose entries carry a
  `Stamp` made from a `Reads`: the refinement in force that it read, and
  whether it read a value stuck where a later refinement or solution may
  move it (`Region::settled`, as `Region::stuck` uses). A lookup checks
  the stamp, O(the refinements in force), as the prefix test of
  `Hypotheses` does today. Its entries are a `Log` (`logs.rs`), so an
  attempt given up drops them by length.
- On `Kept`: the index of hypotheses, which loses its `stuck` list and
  entry numbers; `Dependents` (`loops.rs`); the closure's memo, whose
  `cuts` become the stamp; `held`; `premises`. `inversions` and `differ`
  are logs. `run.refined` and `sync_refinement` go: the refinement is
  read from the kernel where it is needed.
- `luminus_cli/tests/structure.rs` refuses a map field of `Elaboration`
  or `OfStatement` that holds a `Value` and is not a `Kept`.

### A value made in an attempt does not leave it given up

`attempt(check, |check| ..) -> Attempted<T>`. Giving it up returns only
a `T: Leaves`, a trait implemented only by types that hold no value of
the region (`Code`, `Message`, `String`, `Unknown` older than the mark,
`Budget`). `Failure` given up becomes `GivenUp {code, message, values}`
by type, not by `Failure::given_up` dropping fields by hand. This is
checked when the code compiles, which none of the three checkers does.

### A message is a function of the value

`quote_settled` writes a field of a closed value as what it computes
to, so unit 29's case (`903384e`) is held by the rule and not by one
writer. The runner's shortcut net compares the data of each diagnostic,
its code and its place, not only the verdict.

### What the window of a reading covers, and what guards the rest

A reading covers what was read between its start and its "no".
`Check::different()` reads from the start of the innermost turn of
`compare_pairs`. The driver of deciders begins its reading before it
asks the decider. A value is an index into the region, not a copy, so a
rule that reads a value held in a Rust local reads it again through
`force`. That notes the unknown at its head again, however early the
value was made. The window does not cover an answer computed before it
and kept as a Rust `bool` or enum, or an entry of an index. Each
instance of the review is guarded at one step:

| Instance of the review | Guarded by | Step |
|---|---|---|
| Unit 29 held call, `is_closed` | the note in `force`, and the maker | 1 |
| Unit 24 `waiting_on` scans after the fact | the driver's reading | 1 |
| A quiet goal splits a provisional failure | the reading, for every `When` | 1 |
| The three quiet callers read open as no | `Quietly::Blocked`, then each waits | 1 (type), 2 (wait) |
| Unit 25b, 25: a default and the holes met in an unsettled order | the one list of stages | 2 |
| The stages written three times | the driver of stages | 2 |
| An order that decides an answer | the net of late waits, in reverse | 2 |
| Unit 18, 15: the index of hypotheses under a branch, `stuck` | `Kept` and its stamp | 3 |
| Unit 23, 28: `cuts` of the closure | `Kept` and its stamp | 3 |
| Unit 28: three deciders return values of an attempt given up | `Leaves` on giving up | 3 |
| `give_up` clears `differ` and `inversions` by hand; `run.refined` | logs, and `refined` gone | 3 |
| Unit 28, 29: a message reads the cells | `quote_settled`, and the net over data | 3 |
| Unit 43: the checker's kept value decides a verdict | the net with every memo off | 3 |
| A Rust-local answer computed before a window | the two nets over every program | 2, 3 |

Until step 3, an index keeps what it keeps today. Step 1 makes nothing
worse there.

## Rows

1. `luminus_cli/tests/structure.rs`: `No(())` appears once, in
   `Check::different`. A `Refutation` is made only in `deciders.rs`.
2. The structure test refuses a map field of `Elaboration` or
   `OfStatement` that holds a `Value` and is not a `Kept`.
3. Two nets of the runner give the plain run's diagnostics over every
   program. The first runs with every `Kept`, and every cell and memo of
   the region, off. The second takes up each wait only at the end of the
   definition, the woken ones in reverse order.
4. `from_table`, `hypothesis` and `decide` are called from the driver
   of stages alone (structure test).
5. The three programs above, under `tests/` (`tokens/`, `matching/`,
   `equality/`), accepted, with the order of the arguments swapped too.
6. The items the unit closes:
   - `Dependents` on `Kept`;
   - a variable given to a stuck `rep(value)`, which comes from the
     record's stuck reads;
   - the OutOfScope field of a case, checked once `Kept` stands;
   - `F(x).Owned` and `F(y).Owned`, a key that holds what it read;
   - a call's fault at a part, the place read in the stamp;
   - `roles_read`, and an absent instance recorded as a read of the
     table for unit 54.

   Each is first shown by a program, or reported as shown by none.

## How it lands: three steps

The coordinator allows steps here. Each step lands whole and passing.

1. **One maker of each "no".** The log in the region, `Since` and
   `Reads`; `rule_waits` gone; `Conversion::Different(No)` and its
   maker; `Refutation` and the driver's reading; `waiting_on` gone;
   `Quietly::Blocked`, with each caller doing today's thing explicitly
   until step 2. A pattern is `Conversion::Different(_)`, and a site
   that builds one calls the maker. Rows 1 and part of 4. It is on
   `main`.
2. **The driver of stages, and the quiet callers wait.** Rows 4 and 5,
   and the second net of row 3.
3. **`Kept`, the attempt, the message.** Rows 2, the first net of 3,
   and 6.

## Handed to steps 2 and 3

- Step 2: a question asked inside a decider: `quietly` and
  `hole_quietly` refuse while a goal is decided, and a lookup of
  hypotheses takes the `&Goal` (review, "What refuses each kind"; agreed
  with #494, #1013 changes what a `Goal` holds).
- Step 2: one budget of the search made only by the driver
  (`decided.rs:295` runs on `check.limits()` by value, a fresh budget
  outside `Searching`; traced by unit 64).
- Step 2: `operators.rs`, a comparison takes an operand whose type
  waits as having none and picks `Natural` (from unit 30:
  `g = ghost function () -> Type { y = _; y < 3 };`).
- Step 3: `is_closed` and `closed_as_they_stand` read a binding through,
  refined or not, and `unfold_compared` keeps a cell only where nothing
  refined was read (from unit 63:
  `audit/library/programs/filled_slice_kernel.lus`, LUS7001).
- Step 3: an instance looked up as absent where the table holds a failure
  or is still being filled answers through a "no" with its record (from
  unit 20, c1995a56).

## What other units meet

- `Conversion::Different` takes `(_)` in a pattern, and is built only
  by `Check::different` or `different_since`. `rule_waits` is gone: a
  rule that waits needs to do nothing. A step of `convert.rs` that tries
  something first and goes on where it fails takes back what it read
  (`Region::unmet`).
- A decider builds a failure with `Failure::refuted(..)`, never with a
  struct literal. A failure that read an unsolved unknown waits, by the
  driver.
- `Quietly` gains `Blocked`; `Open` becomes `NoAnswer`.
- Step 2: `Waits::Decision` becomes `Waits::Stages`. A new stage is an
  entry of the list in `unify.rs`, not a pass of its own (units 30, 32).
- Step 3: an index that keeps values across statements is a `Kept`
  (units 26, 33, 40, 41). `run.refined` is gone.

## Mechanisms on `main` this stands on

`Region::since` and `keep_step` (`rules/value.rs`), `Check::checkpoint`
(`rules/check.rs`), `walk.rs` provisional answers, `deciders.rs` (one
driver, `When`, `Searching`), `cases.rs`, `unknowns.rs` (waits and the
trail), `logs.rs` (`Log`), `unify.rs` (`settle_statement`, `settle`,
`drain`, `finish`, `Hypotheses`), and the runner's shortcut nets
(`luminus_cli/tests/runner`).
