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

### One driver of stages (cause 3): step 2, on its branch

- **The list.** `Stage::{Token, OneValue, Table, Hypothesis, Deciders,
  Default}`, one array, and one driver, `unify.rs`, `stages`, over an
  `Over` (the unknowns a statement made, those made since an index, or
  one). `Ending::{Scope, Statement, Woken, Definition}` says where it
  runs from; `takes(ending, stage, role)` is the one place that says
  which stage takes which unknown, and `Ending::when` how the deciders
  are asked. `settle`, `settle_token` and the chain of
  `settle_hypotheses` and of `drain_since` are gone.
- **Stage by stage.** Every unknown of a statement takes a stage before
  any takes the next, so every default comes last (Rust's fallback). An
  unknown a stage makes is offered the list once those before it are
  through. Every program passed unchanged.
- **The wait is the driver's.** `Waits::Stages(unknown)` replaces
  `Waits::Decision`; the deciders keep only the hypotheses of a hole
  that waits (`kept_decisions`). `Decision::Waits` carries the unknown.
- **Row 4.** `from_table`, `hypothesis` and `decide` take a
  `ByStages`, which `staged` alone makes (a type; `DECIDERS` lists its
  one maker).

**Row 3, the second net, as built.** `Tuning::woken`
(`luminus_kernel`, `Woken::{LastFirst, FirstFirst}`): every program is
checked again with what a solution wakes taken up the first woken first,
and all pass. The net as the review states it, nothing taken up until
the definition ends, is not built. Held to the end of the definition, it
breaks a signature, which must be whole before its body is read, as Lean
and Agda finish a header before the body. Held to the end of each
statement, 21 programs fail, all by one cause: a rule refuses
`Refusal::Stuck` where it could wait, and a drain in the middle of a
statement hides it. The smallest:

```lus
f = function (steps: u64) -> u64 { match 0 < steps { .No { 0 } .Yes { 1 } } };
```

With the literal still open when the `match` reads `0 < steps`, a
branch's block refuses `Stuck` (LUS2002), where it should wait as a
walk. `expression.rs`, `checked`, drains (7ed882b9), so the literal is
solved first. A rule cannot be paused in the middle, since no part is
walked twice. So making every such rule wait means every step that can
meet an unknown reads the head it needs before it walks anything, as
`match_on` does with the type of its scrutinee. That is the structure
of the walk, larger than this step: step 3 or a unit of its own.

**The quiet callers, as built.**

- `hole_quietly` makes its hole itself, one the stages decide
  (`Purpose::Hole`), and gives it up where it is neither proved nor
  blocked. `Quietly::Blocked` carries the unknown. Step 1 left a blocked
  quotient proof to the stages as a `Made` hole, which no stage decides;
  `hole_of` cannot be handed to it any more.
- A hole a part leaves to the stages says the part's own error where it
  fails: `deciders::Failing`, one table (`Logs::hole_fails`), which
  replaces `literal_fits`: a literal's LUS2015, a cast's LUS2001, the
  quotient's LUS2002.
- `casts.rs`: a pair whose decided proof is blocked is written with a
  hole the stages decide (`waiting_proof`), once the cast is planned
  whole. `tests/equality/casts_waiting.lus`. `loops/telescope.lus`,
  `early`: the cast in the branch that writes `witness` before `i`
  waits for its proof now, so LUS2001 is said at that branch.
- `rows.rs`: `tests/equality/quotients_waiting.lus`, a quotient whose
  branch reads a literal that the next statement types (LUS2002 on
  `main`). The review's program, the `match` an argument of `pair`
  whose `T` is given last, still fails (LUS2019, the class of the
  stand-in of `T`): the literal in the copies waits past the call, and
  the proof decided at the end of the statement reads the variable that
  stood for `T` while the call was walked. On `main` the control with
  the arguments swapped fails too (LUS2002). It moves to step 3.
- `tokens/` and `measure.rs` read a blocked answer as not decided, and
  stop with LUS2002 at what it read (`Refusal::Stuck`) only where they
  would end in an error: the part asked found short (`moves.rs`,
  `part_taken`, `Proved::Waits`), a mend whose fact does not hold
  (`pieces.rs`), no column going down (`measure.rs`, `NotBelow::Waits`).
  Stopping at once broke rewrites of `tokens/fixed_part.lus` and
  `termination/order.lus`, where the next question answered. The moves
  program says LUS2002 at the call, not LUS4019. The message names the
  first unknown the reading met, a `_` of `keep`, not `n`.

**Inside a decider, as built.** `quietly` and `hole_quietly` refuse
(`Wrong::Malformed`) where a question is in work, but a goal whose
hypotheses are given (`decided::from_given`, the closure's arithmetic,
which reads no scope). `DECIDERS` lists who may ask them. The budget of
a search is made in one place (`deciders::searching`), which `run` and
`contradicted` take, and is spent through the goal (`deciders::budget`).
Three readers each answered otherwise where none was made: the
arithmetic took a fresh budget, the rules with a condition spent
nothing, cases asked no question. `contradicted` built a goal outside
the driver and now has the budget. The lookups of hypotheses taking a
`&Goal` is left to step 3, with `Kept`, whose index they read.

**`operators.rs`, as built.** Where no operand has a type known and one
waits on an unknown, an order waits as a walk (`Step::Compare`) and is
read once the type is solved; at the end of the definition it compares
numbers, as a literal is decided. `tests/operators/orders_waiting.lus`.
An equation still picks at once: `_ == _` in a role's type is fitted to
its declaration by unification, which the early choice lets go on.
Stating an equation at an unknown type with only its instance waiting
(Lean's `BEq ?α`) is the structure for it.

### The moves program, and why the call cannot wait

A call that waits is kept as a walk before its rule begins: the walk
holds the step and the parts walked, and goes on from the step
(`walk.rs`), with a statement reserved in front where it may give a new
value (`front::reserved`). A request is asked inside the call's rule,
after the other arguments are walked (`Argument::Last`): their uses are
counted and their terms written. A rule is a Rust function and cannot be
paused there, and a walk never walks a part twice. So the call cannot be
what waits. What could wait is the request alone: its moves a statement
reserved in front of the call, whose part is walked once the request is
answered. But every later request at that address reads the tokens in
scope through the count's log (`Check::spent`), and the reserved part is
not in the log until it is walked: a later request would take `h` again.
So every later request at that address would have to wait on the first.
The search has no such sequencing. This is unit 26's (`audit/plan/plan.md`).

### Step 3, in parts

Step 3 lands in five parts, each whole and passing, in this order:

1. **What an answer read, kept.** The region notes which refinement
   each read rests on (`refined_reads`), and a reading tells the deepest
   in force (`Check::read_under`, `ReadUnder`). The index of hypotheses
   stamps each binder with it, in place of the refinement in force when
   it was entered (on the branch: `a_long_body_and_a_wide_match` 19 s to
   1.4 s). Then `Kept<K, V>` for the other memos across statements
   (`held`), the structure row (2), and the first net (row 3, every
   `Kept` and every memo of the region off).
2. **The walk waits where a rule meets an unknown** (from #494: this
   unit's, no other). Done when every program passes with wakes held to
   the end of each statement, and the drain in `checked` is judged
   again.
3. **An attempt given up lets nothing young leave** (`Leaves`).
4. **A message is a function of the value** (`quote_settled`, and the
   net of shortcuts on the data of each diagnostic).
5. **What was handed on**: the rows program with `T` given last,
   `is_closed` (unit 63), an absent instance recorded (units 20, 54),
   the lookups of hypotheses through the `&Goal`, and the items of row 6,
   each first shown by a program.

**Part 2, as built.** `Woken::AtStatementEnd` holds what a solution
wakes until the end of the statement around it, outside an attempt, and
every program passes so. An end takes up what was held: a statement, a
scope that closes inside it, the definition, a binding by a pattern
(`pattern_asks`: the rest of its block reads what it takes apart), and
a part that meets its type (`checked`, `part_ends`). The drain in
`checked` keeps a reason of its own: without it 12 programs fail in the
plain order, since a `match` that read an operand still open waits, and
taken up after the loop around it went on it no longer stands in that
loop (`loops/in_an_expression.lus`, `mutable c = c + match 0 < m { .No
{ again.break(c) } .Yes { ...; 1 } }`). That a `match` with breaks and
writes cannot wait inside its loop is a limit of the walk, open.
`match_on` asks for the head of the scrutinee's value as well as its
type, since the rows probe each constructor against the value.
`blame` makes a `Stuck` before the definition ends LUS9003, so a step
written later that does not ask first fails at the first program that
reaches it; no program of the suite reaches it. The search for tokens,
a mend and the measure, which cannot wait yet, say LUS9004 at the
unknown they read (`unify::waits_not_yet`).

**Part 3, as built.** `elaboration::attempt(check, |check| ...)`
answers `Tried::Kept(T)` or `Tried::GivenUp(L)` with `L: Leaves`, one
list in `elaboration.rs` of types that hold no value of the region.
Every attempt of the elaborator is one but the stack of choices of
`answer_all`, listed. A failure out of an attempt given up is a
`GivenUp` by type, and an answer an `Unproved`; `Failure::given_up` and
`deciders::given_up` no longer drop fields by hand. Two attempts were
left open where an error returned early through `?`
(`statements::refuted_body`, `tokens/facts.rs`), and the table's
instance (`operators::from_table`): the closure keeps or gives up on
every path.

**Part 4, as built.** `quote_settled` writes a field of a value with a
constructor or a tuple at its weak head as the value of that field, and
`views.rs` no longer writes the type of a hypothesis over the view
opened: unit 29's message is held by the rule. The nets of the tunings
compare whole diagnostics already (`Diagnostic` is equal by its code,
place, message, data, notes and edits). The test of meetings compares
the data of each message where the codes agree, for every rewrite but
`type-named`, whose type a message may call by the name it was given
(`Expectation::SameCodes`).

**Part 5, as built so far.** A decider reads the hypotheses of its goal
through the goal: `Goal::function_facts` reads what a branch or a part
holds before the scope, as `facts_of_head` does, and
`judgment::depth_bounds` takes the goal; `Goal::own` is gone, and only
the driver and the stages make an `Own` (`in_own_scope`, `DECIDERS`).
`depth_bounds` read the walk's scope for a part: found by reading, no
program shows it. `filled_slice_kernel.lus` is still LUS7001: `is_closed`
reading a binding through, as `closed_as_they_stand` does, does not
change it, so unit 63's trace is not the whole cause; without `full`
the call checks, and the checker may read `cells` as the content of the
access in scope, a variable, where the kernel reads the list.

**The walk: keep the step before its rule, not where it stopped.** A
rule is a Rust function on the thread's stack. By the time it meets an
unknown it cannot read, it has written terms in front, counted uses,
bound names and solved unknowns: the 21 programs fail inside a block's
sequence, after statements of the branch were walked. Keeping the step
where it stopped needs the rule to be a continuation that can be stored.
None of the rules is one, and the replay of the count stands each event
where the walk stood. Lean re-elaborates a postponed term from its
syntax, which here would walk and count a part twice (`walk.rs`). So the
step waits before its rule begins: each step that can meet an unknown
asks first for the head it reads (`waits_on`), as `match_on` asks the
type of its scrutinee. What the 21 programs need read first is traced in
part 2.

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

## Handed to step 3

- A lookup of hypotheses takes the `&Goal` (review, "What refuses each
  kind"; #1013 changes what a `Goal` holds), with `Kept`.
- The review's rows program (`pair`, `T` given last): the proof decided
  at the end of the statement reads the variable that stood for `T`.
- `is_closed` and `closed_as_they_stand` read a binding through,
  refined or not, and `unfold_compared` keeps a cell only where nothing
  refined was read (from unit 63:
  `audit/library/programs/filled_slice_kernel.lus`, LUS7001).
- An instance looked up as absent where the table holds a failure
  or is still being filled answers through a "no" with its record (from
  unit 20, c1995a56).
- To weigh: the second net as the review states it (wakes held to the
  end of each statement) and the rules that refuse `Stuck` where they
  could wait, above; an equation stated at an unknown type.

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
- `Waits::Decision` is `Waits::Stages`. A new stage is an entry of
  `STAGES` in `unify.rs` with its line in `takes`, not a pass of its
  own (units 30, 32). A decider asks a question as a part of its goal:
  `quietly` and `hole_quietly` refuse inside one. A search spends the
  budget of the goal it holds (`deciders::budget`).
- A part that leaves a hole to the stages says what the hole reports
  where it fails (`deciders::Failing`).
- Step 3: an index that keeps values across statements is a `Kept`
  (units 26, 33, 40, 41). `run.refined` is gone.

## Mechanisms on `main` this stands on

`Region::since` and `keep_step` (`rules/value.rs`), `Check::checkpoint`
(`rules/check.rs`), `walk.rs` provisional answers, `deciders.rs` (one
driver, `When`, `Searching`), `cases.rs`, `unknowns.rs` (waits and the
trail), `logs.rs` (`Log`), `unify.rs` (`settle_statement`, `settle`,
`drain`, `finish`, `Hypotheses`), and the runner's shortcut nets
(`luminus_cli/tests/runner`).
