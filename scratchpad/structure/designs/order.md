# The order: no answer depends on how a check runs

Read on `origin/main` at `0915bb080`, 7 December. No code of the compiler
changed. The programs of this design are in `scratchpad/structure/order/`.
A program there runs under every tuning once it is copied into `tests/`:
`cargo test -p luminus_cli --test programs -- tunings=all NAME`. The three
orders of `Woken` are the default `LastFirst`, `FirstFirst` and
`AtStatementEnd` (`luminus_rules_block_in_work`, `run.rs`).

## Bottom line

- An answer follows the order in two ways. A reading stands before the
  knowledge it needs: the 21 places, and 8 of the 17 fixes. Or the walk
  reads in another sequence than the text: the other 9 fixes. No order
  of `Woken` reaches the second kind.
- Of the 21 places, 15 are a real dependence and 6 only look so. The one
  dependence a run shows is in neither list. At `array_list.lus` 806, two
  requests at one token are answered in the order their steps are taken
  up. The second then compares a count by its written form.
- The rule the five checkers read hold in common: a reader waits. Only
  one loop reads a value as it stands, at a boundary the text names, when
  nothing else can go on. Here that loop is `pressed`. Among what waits,
  the order is the order of the text, never the order of waking.
- A type can then refuse a wait read as an answer: with `answered_now`
  gone, only `pressed` turns a wait into an answer, at a `Boundary` that
  only the text's constructors make. No type refuses three things: a
  rule's reader that says "no" of an unknown, an answer read off a term's
  written form, and the walk's sequence.
- The two orders of `Woken` are enough as a net. The first of the 6
  moves takes up the steps one solution wakes in the order they waited,
  under every order. It closes the two programs (Order 1).

## 0. What was read

**The sources.** "Read" means I read the code or the text this time.
"Recalled" means I did not.

- **Lean 4** (read). `Elab/SyntheticMVars.lean`:
  - `synthesizeSyntheticMVars` steps to a fixed point while progress is
    made.
  - When none is made, and postponing is not allowed, it runs the
    postponed elaborators again with postponing off (`withoutPostponing`).
    The comment says this gives up "the opportunity of learning `x`s
    type". Then it gives the default instances. Then it runs again with
    errors on, then the tactics. What is still stuck is reported.
  - It takes the pending problems in the order they were made
    (`filterRevM`), and says another order "would not be incorrect".
  - It gives the default instances one at a time, by priority, in the
    order of creation, and loops after each. In `Term/TermElabM.lean`,
    `tryPostpone` throws only while `mayPostpone` holds, and
    `withoutPostponing` clears it.
  - In `Elab/Match.lean`, `waitExpectedType` postpones a `match` while
    its expected type is an unknown, though not where the type only
    holds one. `tryPostponeIfHasMVars` postpones on any unknown inside.
- **GHC** (read).
  - `Tc/Solver.hs`, `simplifyTopWanteds`, solves, then calls
    `tryDefaulting`.
  - `Tc/Solver/Default.hs`, Note [Top-level Defaulting Plan], took
    defaulting out of the solver loop. Defaulting inside an implication
    "plainly did not work", since the variable is untouchable there.
    `tryDefaulting` runs the type-variable, constraint and class
    defaulting once at the top. `solveAgainIf` solves again after a
    default.
  - `Tc/Solver/InertSet.hs`, Notes [WorkList priorities], [Extending the
    inert equalities] and [KK3: completeness of solving]: a constraint is
    kicked out of the inert set and worked again once a solution can
    rewrite it. The note on (WF1) says it "guarantees confluence", and
    then that the argument "isn't quite" precise.
  - The note at line 2186 says that relying on the order of the work
    list "is very fragile", and that a level check is used instead.
- **rustc** (read).
  - `hir_typeck/src/fallback.rs`, `type_inference_fallback`, runs once
    per body (`lib.rs:244`). It selects what it can, then falls back:
    an integer to `i32`, a float to `f64`. If a fallback happened, it
    selects again.
  - `structurally_resolve_type` (`fn_ctxt/_impl.rs:1605`) first resolves
    with the pending obligations. Where the type is still a variable, it
    reports E0282 ("type must be known at this point"). It never reads a
    variable as some other type.
  - The comment on `fallback_if_possible` I recall, not read.
- **Agda** (read).
  - `TypeChecking/Constraints.hs`: `noConstraints` fails where its
    computation left a blocking constraint. `wakeupConstraints` wakes
    those blocked on a meta and solves what is awake.
  - `TypeChecking/InstanceArguments.hs`: `findInstance m Nothing`
    postpones where the target of the instance is not known yet
    ("Can't figure out target of instance goal").
  - An instance whose head is not known where it is declared
    (`OutputTypeNameNotYetKnown`) is kept as an unknown instance, and
    `ResolveInstanceHead` waits on its blocker. `getInstanceDefs` blocks
    any search while such an instance is pending.
  - `TypeChecking/Abstract.hs`: an occurrence whose type would leave a
    constraint (`noConstraints $ equalType`) is skipped, not abstracted.
- **Idris 2** (read).
  - `TTImp/Elab/Delayed.idr`: `delayOnFailure` turns a failure that
    matches into a delayed hole. `retryDelayed` retries every delayed
    elaborator while one makes progress, then once more with all errors.
  - `TTImp/Elab.idr` sorts the delayed elaborators by `DelayReason`
    before the final retry. `Core/UnifyState.idr` says that order is
    "chosen to give the most likely useful error messages first".
  - `TTImp/Elab/Case.idr` runs every delay of a scrutinee
    (`runDelays (const True)`) before its `case` goes on.
- **The papers** (`reference/papers`).
  - The notes on OutsideIn(X) (`outsidein-x.md`) and on de Moura et al.
    (`demoura-elaboration.md`). I read the notes, not the papers.
  - The note on OutsideIn(X) records that the paper's principal-type
    result leaves defaulting outside its guarantee.
  - No paper here states confluence of an elaborator with defaults and
    instances. GHC's own note says its argument is not precise.
- **Not found.** I found no source that answers by the order of its work
  list on purpose. Each one does three things. It wakes what a solution
  unblocks. It moves every guess (a default, a fallback, a reading as it
  stands) to one place, after nothing else can go on. And it orders those
  guesses by something written: priority and creation in Lean,
  `DelayReason` in Idris 2.

**The code** (read whole):

- the 12 places with no later check, the 4 readers, and the 5 with a
  later check (their reasons and the lines around them);
- `pressed`, `press`, `decided_for_the_block` and `Boundary` in
  `waits/stages.rs`, and the 6 callers of `stages::pressed`:
  - `termination/order.rs:82`, the measure;
  - `loops/entry.rs:404`, the class of a join point;
  - `meetings/meeting.rs:656`, where paths meet, called from
    `loop_heads.rs:31` and `meeting.rs:676`;
  - `stages.rs:792`, what a statement decides for its block;
  - `search.rs:589`, a request where paths meet;
  - `search.rs:773`, a claim read.
- `unknowns::drain_since` and `next_ready`, and `Woken`;
- the 17 diffs.

## 1. The three drains, and what `Woken` changes

The three drains are:

- `asking/woken.rs`, the comparisons and kinds (`TakenUpBy::Asking`);
- `tokens/waits/stages.rs`, the stages of an unknown (`Tokens`);
- `checker/walk/steps.rs`, a walk (`Walk`).

All three call `unknowns::drain_since(mark, by)`. That function takes
`next_ready` until no step is left. Each crate has its own queue of woken
steps. A drain by `by` takes from its own queue and the queues below it.

- `LastFirst` takes the step woken last, across those queues. A step
  taken up nests under the one that woke it.
- `FirstFirst` takes the first woken since `mark`. It changes the order
  between two steps woken in one drain.
- `AtStatementEnd` takes nothing outside an attempt until the statement
  ends (`holds_woken`), then takes the first woken first. It changes
  when a step runs: a reader in the walk sees fewer solutions than under
  `LastFirst`.

So `FirstFirst` finds an answer that follows the order of two woken
steps. `AtStatementEnd` finds a reading placed before a solution a woken
step would bring. Neither moves the walk itself, so neither finds the 9
fixes of the walk's sequence.

## 2. The 21 places

The kinds:

- **R**: a real dependence. A solution that comes later in the same
  reach changes the answer, and nothing reads it again.
- **L**: it only looks so. Nothing later can change it, or it is read
  again, or both answers are the same.

The boundaries are those of `designs/waits.md` §3. "Wait on" names the
unknown the place should wait on. "Run" says what the programs here
showed. "Reached" is how many times the place met a wait, on the quick
run, then on `tunings=all` of `library/` and `examples/` (Order 0, by
the patch `scratchpad/structure/order/count.patch`, at `0ec660d61`; the
two lists are `count_quick.txt` and `count_all.txt` beside it). It counts
times, not programs. A reader of the rules (r1 to r4) counts the value
it reads when that value is an unknown.

| # | Place | Answers now | Answers otherwise where | Wait on | Boundary where it may read as it stands | Kind | Run | Reached |
|---|---|---|---|---|---|---|---|---|
| 3 | `hole` | a `_` whose class waits is a `Hole` | the class comes out tracked: a request to the search (the shape of `207b952e2`) | the class of its type | none the code can take yet: kept as a step, the `_` that ends a branch of a `match` is read by the branch's block where it stands, which waits and nothing keeps (LUS9003 in 33 pairs of `memory/valid.lus`). It stays answered now (Order 2) | R | not written | 2 / 8 |
| 7 | `state_instance` | a head that waits is "no trait", LUS1015 | a woken step fixes the head before the statement ends | the head of the declared type | the definition's end: open there is LUS2002, not LUS1015 | L: a wrong code, not a wrong verdict | `instance_head.lus`: `shown: _ = Shown(Fixed).(…)` passes under all 3 orders, since the value fixes `_` before the attribute is read | 0 / 0 |
| 8 | `number_expected` | an unknown type expected is no number | the type comes out `Natural`: the word is read as a number | the head of the type expected | the statement's end | R | `number_expected.lus` and `number_entry.lus` pass in both text orders and all 3 orders: a write waits on the local's type, and an entry is not read against an open binder there | 979 / 5,267 |
| 9 | `check_inferred` | an unknown type expected is no some-type; the form's type fixes it | the type comes out a some-type: the value is packed | the head of the type expected | the statement's end | R | as row 8 | 979 / 5,267 |
| 10 | `warn_defaults` | LUS2053 is not said | no stage answers the binder | the stages of the binder | the definition's end | L for every verdict, R for the warning | not written | 11 / 32 |
| 12 | `decided_unless_carried` | a join point whose class waits carries nothing used once, so the meeting is decided early | the class comes out tracked: the meeting waits for its ends | the class of the join point's result | none the code can take: the meeting is decided before the join point's body, whose calls read it where they stand; leaving it to the ends made 26 programs fault (LUS9003), and the place is no boundary the text names. It stays answered now (Order 2) | R | not written | 65 / 8 |
| 13 | `decided_if_read` | an unknown in the type expected holds no occurrence of the scrutinee | a solution puts the scrutinee there | the head of the type expected | the `match`, as written (§3) | R | not written | 1 / 0 |
| 21 | `servers::decided` | a probe that waits is "no server turn", so the measure must go down | a solution makes it a turn | the probe's unknown | the call of the loop, where paths meet (`calls.rs`, `turn_at_call`): the probe decides what the call carries, so it is read where the call is walked, not where the measure is decided | R: it can only refuse | not written | 0 / 0 |
| 22 | `waits::named` | a probe that waits is "not named" | the same, for a signal | the probe's unknown | as row 21 (`waits.rs`, `named_where_paths_meet`) | R: it can only refuse | not written | 0 / 0 |
| 26 | `from_table` | the table gives way where the slot waits | a hypothesis would answer what the table would have | the slot | the statement's end | L: a hypothesis whose fit waits does not fit (row 76), so the giving way answers nothing before the end | `table_slot.lus`: passes in both text orders and all 3 orders; the hypothesis `s: Shown(Fixed)` does not take the binder | 21 / 8 |
| 55 | `edge_of_token` | an edge not decided is cut as not the token's | the edge is the token's | the decision of the edge | the request's answer, which already waits on the same decision (row 65) | R | the cut beside it is the 806 dependence (§4) | 0 / 6 |
| 62 | `motive_read_off` | the motive is constant | a solution puts the scrutinee in the type expected | the head of the type expected | the `match`, as written | R | not written | 102 / 132 |
| r1 | `roles.rs`, `played_call` | an unknown is no call of a role's member | a solution makes it one | the head | none named: it waits | R | not written | 3,219 / 14,659 |
| r2 | `constructors.rs`, `fields_of` | an unknown declared type is `Wrong::FieldCount` | a solution gives a function type | the declared type | none named: it waits | R | not written | 0 / 0 |
| r3 | `questions.rs`, `occurs_as` | an unknown is no occurrence | a solution makes it one | as row 13 | as row 13 | R | not written | 538 / 2,173 |
| r4 | `pieces.rs`, `record_of_cell` | an unknown record type gives no mend | a solution gives a record | the type of the cell | the request's answer (statement's end) | R | not written | 0 / 0 |
| 11 | `invariant_erased` | accepted now | — | — | the rules judge the class once it is known | L | — | 0 / 0 |
| 20 | `step_at` | the unknown is dropped | a column that did not wait would have gone down under the solution | the column's unknown | where the measure is decided | R: pressed only where a column waited too | — | 0 / 0 |
| 41 | `written` (`Stop::Waits`) | a proof refused for a wait is not written; the decider of the head is asked instead | the proof would have answered | the proof's unknown | the end of the search's statement | R: the decider may answer otherwise | — | 0 / 0 |
| 48 | `left_out` | a binder whose class waits is left out | — | — | its type is read again where its statement ends (`ValueOpen`) | L | — | 339 / 1,474 |
| 49 | `one_token` | not given last | — | — | the search asks it where its statement ends | L | — | 1 / 8 |

**The count.** 15 R: 3, 8, 9, 12, 13, 21, 22, 55, 62, the 4 readers, 20
and 41. 6 L: 7, 10, 26, 11, 48 and 49.

**What the runs reach.** 8 places meet no wait in either run: 7, 21, 22,
r2, r4, 11, 20 and 41. Row 13 meets one, once, on the quick run. Their
moves change code no program runs with an unknown open, and say so.
Rows 8 and 9 meet a wait at the same place every time, 979 and 5,267
times: `check_inferred` asks `fields`, then `number_expected`. Row 55 is
met only under the tunings, 6 times. Beside the 21, row 79 of
`designs/waits.md` (`one_value`, later checked) meets a wait 283 and 446
times.

**What the programs show.** The 4 programs pass under all three orders
and in both text orders. In the shapes I wrote, the walk did not reach
the place with the unknown open: a write and an entry waited first. A
real dependence on `Woken` needs the reader inside a step taken up from a
queue, or a woken step that solves the unknown before the reader under
one order and after it under another. Such a program needs two steps
woken in one statement, and I did not write one. No program of `tests/`
or the library shows one of the 21 under `Woken` either: the whole run
fails under it only at 806.

**The 17 fixes, read by their diffs.**

- **The walk read in another sequence than the text (9).**
  - `b669fbba9`: rows pressed the scrutinee's type where no row splits.
  - `a5fae532d`: a label read the meeting before its ends.
  - `4309497cf`: the scrutinee settles as a statement of its own.
  - `befd8479c`: the scrutinee is walked before the meeting begins.
  - `bd871d228`: a call meets its result before its entries.
  - `b94fb364b`: the written names are in binding order, not
    first-written.
  - `cb028415d`: a call is announced before its instance is written.
  - `f128cd92f`: a refutation is logged where its end stands.
  - `18fe70873`: a role is checked where the body is given, not at the
    declaration's end.
  - Each puts the walk in the order a sentence of the text names. No
    order of `Woken` changes these, and no type refuses them.
- **A reading or a press placed before, or after, its boundary (8).**
  - Answered now, where it now waits: `005ad2a72` (a move's proof),
    `b040044db` (code read before the type was found), `2a90e07c9` and
    `7fbaf7e1c` (an entry read in its turn before its type was known,
    now given last).
  - Pressed at a place the text does not name: `364cd50be` (a part's
    end in place of the statement's end), `1e4de4959` (an unknown
    pressed before the unknowns its type holds).
  - Closed in the wrong place: `436770761` (an environment closed at
    the body's end, before the result was met), `41fde6750` (a local
    function closed only at the top-level statement's end).
  - The rule of §5 refuses the first four by type, and the next two by
    `Boundary`, which has no constructor for a part's end. The last two
    are where a close is placed, which no type decides.

## 3. The six places the text does not settle

Each is decided by what the sources do. The rule is said in the text's
terms, with where it would go. The text is not changed here.

- **Row 7.** Agda keeps an instance whose head is not known as an
  unknown instance, and a search waits while one is pending. Rule: "The
  slot of an instance is read where its definition ends. A head not
  known there is LUS2002 for the unknown, as any unknown left there."
  It goes in `tokens.md`, The table of instances.
- **Row 13.** Lean postpones a `match` whose expected type is an
  unknown (`waitExpectedType`). Lean (`kabstract`) and Agda (`abstract`
  with `noConstraints`) read no occurrence in an unknown inside it.
  Rule: "Where the expected type of a `match` is an unknown, the `match`
  waits for it. An unknown inside it holds no occurrence of the
  scrutinee." It goes in `syntax.md`, `match`, Refinement.
- **Row 62.** The same rule as row 13: the motive is read from that
  same type. Same place.
- **Row 26.** Lean leaves a class problem that is stuck on an unknown
  pending, and gives a default only when nothing moves. Agda postpones a
  search whose target is not known. Rule: "A stage that cannot read its
  question yet waits, and no stage after it answers before it. Where the
  statement ends, each stage reads its question as it stands, in order."
  It goes in `syntax.md`, What is left out.
- **Row 61.** rustc reports E0282 where a type must be known, and GHC
  defaults only at the top. Neither reads an open question as "no".
  Rule: "A decision that waits where paths meet is pressed there, as a
  request is. Where its unknown stays open, it is LUS2002." It goes in
  `syntax.md`, Where paths meet, beside the sentence of `tokens.md` that
  presses a request there.
- **Row 64.** The same rule as row 61. Same place.

## 4. The two programs under `Woken`

**The finding.** `library/array_list.lus`, in `lend`, at 806
(`trade.make(…)`), is LUS4008 under `FirstFirst` and under
`AtStatementEnd`:

> the range asked ends where the one held does, at a count that is not
> the one held as written: the two are not of one type

**Where it is said.** `moves/sliced.rs`, `cut_by`. Its second
`edge_of_token(count, rest.count)` answers `SameNumber::ByArithmetic`.

**What a probe showed.** A temporary print beside that line, since
removed, gave the following.

- When the error is said, neither count holds an unknown. The counts
  are `truncated_difference(truncated_difference(natural(held.self.1),
  natural(index)), 1)` and `truncated_difference(natural(held.self.1),
  .Successor(natural(index)))`. They are equal by arithmetic, not as
  written.
- **Under `LastFirst`**, the request of the cell (node #309, one cell at
  `index`) is answered first. It cuts the block at `index`, then at 1.
  The request of the rest after the cell (#276) then meets the piece
  `at_offset(at_offset(buf, index), 1)`, whose count is written as it
  asks: `AsWritten`.
- **Under the other two orders**, #276 is answered first. It meets a
  piece cut at `.Successor(natural(index))`, whose count is written the
  other way: `ByArithmetic`, so LUS4008.

**The cause.** The requests of one statement are answered in the order
their steps are taken up from the queue. `tokens.md`, A request that
waits, says: "the requests at one token are answered in the order they
are written". The claims (`blocking`, `claims_wait`) keep that order only
where an earlier request already claimed the token.

**The steps, read in Order 1.** The requests at 806 are five kept moves
(`Waits::Tokens`, steps 3 to 7), in the walk's queue, not stages. Three
wait on one unknown and two on another. The list of the steps on an
unknown holds the last to wait first, and `wake` queued it in that
order. `LastFirst` took the last queued, so the first to wait: steps
3, 4, 5, then 6, 7. `FirstFirst` took the first queued, so the last to
wait: 5, 4, 3, then 7, and LUS4008. The step's number is not the order
written in general either: a stage that waits again is a new step
(`wait_new`).

**Its place.** It is neither one of the 21 nor a wait read now. It
stands beside row 55, in the same function, and beside row 60
(`compare`), where another token that answers first drops a wait. It is
a third kind: an answer read off a term's written form, a form fixed by
which request cut first.

**`examples/lend.lus`.** It reaches `lend` of `array_list.lus`, and says
the same error at the same line. It is the same cause.

## 5. What a type or the tidy can refuse

**The structure.**

- A reader waits: it returns the wait, and a keeper holds its step.
- `pressed` is the only function that reads a value as it stands. It
  runs only at a `Boundary`, whose field is private and whose
  constructors are the boundaries the text names.
- The steps one solution wakes are taken in the order they waited, under
  every order of the run, as Lean takes its pending problems in the order
  they were made.

**What a type refuses.**

- Delete `Waited::answered_now`. A wait can then become an answer only
  inside `pressed`. The 12 places and the 2 O+ that answer in part must
  wait or move under a boundary to compile.
- `Boundary` already has no public constructor. A press at a part's end
  (`364cd50be`) cannot be written.

**What the tidy refuses.** A hand match of `Stop::Waits(_)`, or
`refused_as_none` on a wait. Rust cannot hide an enum variant's field,
so no type can. The tidy's `waits` and `waits carried` rules already
count each such item. With `answered_now` gone, the count of the question
`answered_now` goes to 0 and the question refuses any new one.

**What nothing refuses.**

- A reader in the rules that answers "no" on an unknown (`as_it_stands`,
  106 marks). Rows r1 to r3 are three of them. Only a review against
  the mark's reason finds the next.
- An answer read off a term's written form (806): a comparison as
  written, where another order of the same work writes the same value
  another way.
- The walk's sequence against the text's (9 of the 17).

## 6. The net

**What finds an answer that follows the order.**

- The runner already checks each program under the three orders and
  compares each report with the marks.
- `FirstFirst` finds a dependence between two woken steps.
  `AtStatementEnd` finds a reading placed before a solution.
- Together they found the one dependence the run holds (806).
- `woken_left` (Waits 5) finds a step left woken where its statement
  ends.

**Whether more orders are needed.** No, for the dependences known.
`LastFirst` against `FirstFirst` covers the order of two steps.
`AtStatementEnd` covers the time of a reading. A seeded shuffle of the
ready queue would also reach a chain of three steps or more. It costs one
check of every program per seed. I found no dependence that the two
miss, so I would not add one until one escapes them.

**What it misses.** The walk's sequence. Only the test of meetings
reaches that: its rewrites move a statement behind a name, through a
tuple or under a `match`.

**A count to add.** Each of the 21 places counts the times it reads a
wait, and the run writes the counts at its end, beside its costs. A
place that no program reaches with an unknown open is then known, and a
change that makes one reach it shows. This is counts, not time, so the
load of the machine does not move it.

**The cost, in the tiers of `tests/CLAUDE.md`.**

- The quick run checks as written: no change.
- The whole run already holds the two orders, in the two tunings that
  join fields. No change.
- The closing run checks each order alone: no change.
- One seed of a shuffle, if one is ever added, is one more check of
  every program in the closing run. Under `Woken` a check costs 1 to 1.4
  times one as written (`array_list.lus`: 10.7 s against 7.6 s, in a run
  beside another session's).

## 7. The moves

Each move stands whole by itself. The sizes are estimates from the code
read.

1. **The steps one solution wakes, taken in the order they waited.**
   Done (Order 1).
   - The change: `wake` queues the steps of one unknown under one number,
     in the order they waited. `next_ready` orders the wakes as the run
     says, and takes the steps of one wake first to wait first. Lean
     takes its pending problems in the order they were made.
   - The design said the stages' queue, by the number of the step. The
     code said otherwise: the requests are kept moves in the walk's
     queue, and a step's number is not the order it waited.
   - Size: `unknowns.rs`, 40 lines; no signature.
   - It moves `array_list.lus` and `lend.lus` under both orders: 2
     programs. No other program moved.
   - It leaves the order between wakes to the run, and the reading of a
     count as written (rows 55 and 60).
2. **The places with a boundary read under `pressed`: rows 7, 10, 21,
   22, 20 and 41.** Done (Order 2), but rows 3 and 12.
   - The change: each keeps its wait. Rows 7 and 10 are
     owed to the statement's end (`members_owed.rs`), read after the
     definition ended (`ends.rs`, `finish`): open there is LUS2002, said
     by the end. Rows 21 and 22 pass the wait up to the call of the loop,
     read there under `pressed` where paths meet. Row 20 passes it up to
     `decide`. Row 41 waits as the hole of row 40 does. A probe's wait on
     an unknown its own attempt made answers no (`none_where_made_since`).
   - The design said where the measure is decided for 21 and 22. The
     code said otherwise: the probe decides what the call carries, so it
     is read where the call is walked, a call of a loop, which the text
     names among the places paths meet.
   - Row 3 is not moved. Kept as a `Step::Check`, a `_` that ends a
     branch of a `match` is read by the branch's block where it stands:
     that read waits on the step's own unknown, and nothing keeps it.
     The quick run passed; `pairs.sh memory` found 33 pairs of
     `memory/valid.lus` that fault (LUS9003), and the move was taken
     back.
   - Row 12 is not moved. Its call stands before the join point's body,
     whose calls read the meeting where they stand: leaving the meeting
     to its ends made 26 programs fault (LUS9003), and pressing there
     would force a default at a place the text does not name.
   - `Later::ColumnPressed` and `Later::DeciderOfHead` went with their
     readers.
   - Size: 10 files, about 130 lines; no program changes its answer.
     Rows 7, 20, 21, 22 and 41 are reached by no program, so no run tests
     them.
   - It leaves rows 3, 8 and 9, 12, 13 and 62, 55, and the readers.
3. **Rows 55 and r4 wait on the decision, as row 65 does.** Done
   (Order 3).
   - Row 55: an edge reads `same_number` and passes its wait up, as the
     request does; `edge_of_token` was only that call, and went.
     Row r4: `record_of_cell` reads the record's head through
     `settled_head`, so a head that waits passes up.
   - Size: `sliced.rs` and `pieces.rs`, about 30 lines, no signature.
   - It moves 2 R to K. Row r4 is reached by no program, so no run
     tests it.
4. **Rows 8 and 9 wait on the head of the type expected, where the form
   reads two ways.**
   - Lean postpones an anonymous constructor on an expected type that
     is an unknown. Where the statement ends, the form takes its own
     type.
   - Size: `forms.rs` and `steps.rs`, about 60 lines, a new `Step`
     variant.
   - It moves 2 R to K. No program known moves.
   - Stopped (Order 4), on the branch `refactor/order-4`. `check_inferred`
     kept the wait as `Step::Inferred`, and the end of the statement chose
     the form's own type. The quick run: 471 of 876 fail, and 7 programs
     fault with LUS9003, a wait nothing keeps. The shortest is
     `tests/matching/refined_sum_occurrence.lus`, said at the whole of
     `zeroed`, whose type holds a `match` compared with `0`:

     ```
     zeroed = function (b: Natural) -> match pick(b) { .Zero { Natural.Zero } .Successor(_) { Natural.Zero } } == 0 { … }
     ```

     The others: `loops/after_a_jump.lus` and `loops/measure.lus`, at a
     `loop`; `memory/allocations_apart.lus`, `rep.lus`,
     `repeated_cells.lus` and `strings.lus`, at `library/memory.lus`
     2170, the `value` given to `Frozen`. A form kept with its type open
     is read where it stands by a step that cannot wait, as the `_` of
     row 3 is by a branch's block (Order 2).
5. **After the text decides §3: rows 13, 62, r3 (one rule), 26, 61 and
   64, and the readers r1 and r2.**
   - Size: `decided_early.rs`, `motives.rs`, `questions.rs`,
     `stages.rs`, `contradiction.rs`, `request.rs`, `roles.rs` and
     `constructors.rs`: 8 files, about 120 lines.
   - Each reader returns `Refusal::Stuck` in place of "no".
   - It moves the last 5 R, and the 3 B rows of `waits.md` that the text
     did not settle.
   - Done in part (Order 5). The text took the six rules in one commit.
     Row 26 waits on the slot before its statement ends, and reads it as
     it stands after. Rows 13, 62 and r3 read an unknown as no
     occurrence, which the text now says (`ForGood::NoOccurrenceInAnUnknown`).
   - The code said otherwise for rows 61 and 64: pressed where paths
     meet, they made 21 programs the compiler accepts fail with LUS2002,
     the library among them. The text was corrected to what they do: a
     decision that waits there is not proved, so a part opens and a path
     is reached.
   - Row r1 made to wait made 650 of 876 programs fail, with LUS9003: its
     callers keep no wait. It is not moved. Row r2 is not moved either:
     it would change the error of a method of the rules' trait, and no
     program reaches it.
   - A `match` whose expected type is an unknown does not wait for it yet
     (`failing.md`): that is the step Order 4 could not keep.
6. **`answered_now` deleted.**
   - Size: `waited.rs` loses about 20 lines; the tidy's count of
     `answered_now` goes to 0.
   - It moves nothing by itself. From then on, a wait read as an answer
     outside `pressed` does not compile.
   - It leaves the hand matches the tidy counts, the `as_it_stands`
     readers of the rules, and the form of a term.

## 8. What I did not read, and what could make this wrong

**Not read.**

- The papers themselves (OutsideIn(X), de Moura et al., Norell and
  Coquand). I read their notes in `reference/papers`.
- GHC beyond the solver's top level, the inert set's notes and
  defaulting.
- rustc's `fallback_if_possible` comment, recalled only.
- Agda's instance search past `findInstance` and the table.
- Each O+ check followed to the stage that reads again. I read their
  reasons and the lines around them.
- Which step holds node #276 and which #309 in the source of 806. I
  read them off what each request asks: one cell at `index`, and the
  range after it.

**Not run.**

- A program for rows 3, 12, 13, 21, 22, 55, 62 and the readers. Each
  needs a type whose class, or whose head, a later step of the same
  statement fixes. I did not get one in a few lines.
- No move here was tried.

**What could make it wrong.**

- **The kinds are readings.** An L whose later check does not read the
  same unknown is an R. Rows 48 and 49 rest on the stages reading the
  type again where the statement ends.
- **Move 1 rests on one thing.** It assumes the steps on one unknown
  wait in the order their requests are written. A request given last or
  bound in front waits where it is asked, so later than one written
  after it. No program showed that order yet.
- **Move 4 adds a step to the walk of a form.** A form that waits holds
  its part. If a rule read past it as a probe does, that is the shape of
  the 8 waits nothing kept.
- **The six decisions follow the sources, not the text.** If the text
  takes another rule for row 26, a hypothesis that fits once its slot is
  read, the giving way is right, and row 26 moves to B.

# Part two: the six places that could not wait

Read on `main` at `5f95ef98c`. No code of the compiler changed; the
probe and its outputs were taken off. Rows 3, 8, 9 and 12, and the
readers r1 and r2. Making each wait was refuted by runs for five of them
(r2 was not tried). This part says what
reads them where they stand, whether their answer depends on an order,
and what the sources do.

## Bottom line

- **Seven readers cannot wait, not the 35 walks.** A run with a probe
  (each wait recorded where it is made, printed where it is said as a
  fault) finds one reader for row 3, one for row 12, one for r1, and four
  for rows 8 and 9. Each reads, where it stands, the type of a part kept
  with its type open.
- **Three of the five depend on the order of the work too (Order 7).**
  Rows 8, 9 and r1 are also reached inside a step taken up on a wake,
  and there the answer follows the order between two wakes, which is the
  run's: `woken_two.lus` and `woken_content.lus` swap their verdicts
  between `LastFirst` and the other two orders. Rows 3 and 12 are
  reached only where the walk stands in the order written. Where the
  walk stands so, each place follows the order written: rows 8 and 9
  are shown by a program written two ways, the others are argued. That
  is the rule the sources keep. Lean, GHC and rustc read a part against
  its expected type as that type stands. The first part read fixes an
  unknown, and a second reading, a coercion or a pack, is tried only
  against a type known there. None of them waits.
- **The rule is one sentence of the text.** A part is read against its
  expected type as that type stands where the part is read, in the order
  written. The five places then answer by the text, with a reason in
  place of `answered_now`. After that, `answered_now` has no caller, and
  Order 6 can close.
- **r2 is not shown either way.** No program reaches it.
- **Rows 61 and 64 follow the order written too.** The text's reading,
  "not proved there", is the answer at the place the text names, and a
  later solution does not reach back.

## 9. The readers that cannot wait

The probe: `checker::waits` recorded, for each unknown, the stack where
its last wait was made. `blame_ended` printed that stack where it said a
wait as a fault (LUS9003). Each move was applied again on its own, run
on the programs it faulted, and taken off.

| Row | Faults read | Distinct readers | The reader |
|---|---|---|---|
| 8, 9 (Order 4) | 6, in 7 programs | 4 | `construction/some.rs`, `packs`, through `pieces::fields`, in `places/cells.rs`, `initialized`. `call/checked.rs`, `cells_where_array`, in `checked`. `function_drivers.rs`, `function_type_driven`, where the rule of a function type reads its result's type. `termination/fuel.rs`, `gap`, the numeric type of a measure's candidate |
| 3 | 1, a `_` that ends a branch of a `match`, the shape of `memory/valid.lus` | 1 | `unify.rs`, `head_of`, through `entered_scope`, where the block of the branch enters its scope and reads the heads of what is in it |
| 12 | 8, in 8 programs | 1 | `call.rs`, `given_last`, the rules' `Typing::given_last`, at a call of the join point (`writes.rs`, `patterns/tree.rs`, `loops/calls.rs`) |
| r1 | 984 printed; 652 programs fail, with 7,356 reports of LUS9003 | 1 | `places/cells.rs`, `initialized`: `former_call(…, Content)` of the type expected, which asks whether a part is made `.Initialized` |
| r2 | not tried | — | — |

So seven readers in all. Each reads the type of a part kept with its type
open: the step's placeholder has the open type expected, and the next
rule that types the form around it reads that type where it stands.
Making the readers wait would move the wall one rule further out each
time. Each of the seven is itself a rule that writes as it reads.

## 10. Why 471 programs fail and do not fault under Order 4

The guess holds. 467 of the 471 fail on the same three lines of the
library, which every program checks:

- `library/prelude.lus` 2916, `Self(.Initialized(value))` in `Full`.
- `library/bytes.lus` 516, `filled: Filled(value)`.
- `library/bytes.lus` 539, `Exact(…, filled: Filled(value), …)`.

In each, `value` is a name checked against `?T`, the implicit type
parameter of `.Initialized` or `Filled`. Kept as `Step::Inferred`, it
leaves `?T` open. Where the statement ends, `settled_statement` runs the
stages first: `?T` is a binder `T: Type = _`, and no stage answers it.
The default `= _` leaves it, and it is LUS2002 ("cannot infer `T`",
1,418 reports). Only after that do the walks that chose take up the
form, with its own type (`ends.rs`, `settled_statement`: the stages, then
`chooses`). Taking the form's own type at the end is too late: the
stages, which stand between, read the unknown first. The other four
fail first with LUS9003 (`matching/refined_sum_occurrence.lus`,
`memory/repeated_cells.lus`, §9), LUS2045 (`propositions/rule_four.lus`)
and LUS2001 (`elaboration/messages.lus`).

## 11. Whether each is a dependence

A dependence on the order of the work (an order of `Woken`) needs the
place to be read inside a step taken up on a wake. Order 7 counted it,
by a patch not landed (`scratchpad/structure/order/order7_count.patch`,
the counts in `order7_count.txt`). A stack in `Unknowns` holds what the
walk stands inside: a step a drain takes up (`drain_since`, by its
`TakenUpBy`), or a walk taken up by its choice at an end
(`take_up_chosen`). Each place prints, where it meets an unknown, the
order of `Woken` and the top of that stack.

| Row | Quick run (`LastFirst`): written / inside a step taken up / chosen | `library/` and `examples/`, `LastFirst` | `FirstFirst` | `AtStatementEnd` |
|---|---|---|---|---|
| 3 | 2 / 0 / 0 | 6 / 0 | 1 / 0 | 1 / 0 |
| 8 | 978 / 1 (walk) / 0 | 3,925 / 0 | 671 / 0 | 671 / 0 |
| 9 | 978 / 1 (walk) / 0 | 3,925 / 0 | 671 / 0 | 671 / 0 |
| 12 | 65 / 0 / 0 | 6 / 0 | 1 / 0 | 1 / 0 |
| r1 | 3,173 / 35 (walk 19, stages 16) / 11 | 10,801 / 96 (stages) | 1,865 / 16 (stages) | 1,865 / 16 (stages) |

The library run checks each file once as written and once under each
tuning, so `LastFirst` counts several checks. Rows 8 and 9 inside a
step: `matching/scrutinee_fixed_later.lus`, `by_constructors`, the
branches of a `match` that waited on its scrutinee. r1: in `main` of
examples, in `literals/lists.lus`, `elaboration/numbers_that_wait.lus`
and the lambdas of `tokens/lambda_environment.lus`.

**The finding: rows 8 and r1 depend on the order of the work.**
`scratchpad/structure/order/woken_two.lus` (now `tests/elaboration/woken_two.lus`): two `match`es wait on `y1`
and `y2`, their results are one type (`same(a = c1, b = c2)`), and one
comparison, `r: (first: Natural, second: Natural) = q`, fixes both
scrutinees, so both steps wake in one drain. The first taken up fixes
the result type by its own branch, and the second meets it.

- `two_wakes` (c1 gives a word, c2 a `Natural`): accepted under
  `LastFirst`, where c2 is taken first and c1's word is read as a
  number; LUS2001 under `FirstFirst` and `AtStatementEnd`, where c1
  fixes `u64` and c2's `Natural` is no `u64`.
- `number_first` (the two branches swapped): the reverse.
- `woken_content.lus` is the same for r1, with a `u64` and a
  `Content(u64)`: `.Initialized` is made or not by which `match` is
  taken up first.

The order written reads c1 first, so it gives what `FirstFirst` gives.
The cause is one, and is Order 1's: the steps one solution wakes are
taken in the order they waited, but the order between two wakes stays
the run's. Lean takes all its pending problems in the order they were
made. A move that takes the steps of one drain in the order they waited,
across wakes, under every order, makes these programs follow the order
written (`failing.md`).

**What else the count shows.** A step whose reader waits does not show
it: `woken_branch.lus`, `one_statement`, gives one answer under every
order, since the entry `b = c` waits for the type of `c`. Its other two
functions show the order written: `type_first`, which fixes the result
type before the scrutinee, is LUS2001 at `f: u64 = c`, and
`scrutinee_first` is accepted.

A dependence on the order written exists, and is shown:

- **Row 9.** `tests/elaboration/read_where_it_stands.lus` and `read_where_it_stands_refused.lus`:
  `same(a = x, b = y)`, with `x: Counted(count = .Zero)` and `y` of the
  some-type `Counted`, is LUS2001. The first entry fixes `T` to the full
  type, and the some-type is then no value of it. `same(a = y, b = x)` is
  accepted: `T` is the some-type, and `x` is packed. The same under every
  tuning.
- **Row 8.** `two_entries.lus`, a word and a `Natural` at one `T` of a
  ghost function, is accepted written either way, under every tuning. I
  did not read why the second entry is accepted in both. So no program
  is shown for row 8. It is reached at the same place as row 9
  (`check_inferred`, §2), and the same rule covers it.
- **Row 3.** A `_` whose class a later entry fixes to `tracked` is a hole
  where it is read, and would be a request after. Argued, not written.
- **Row 12.** A join point whose class a later statement fixes is
  decided early. Argued, not written.
- **r1.** A part whose expected type a later entry fixes to `Content(T)`
  is not made `.Initialized`. It is the same question as rows 8 and 9:
  which reading of a part the expected type's head asks for.
- **r2.** `fields_of` reads the declared type of a constructor. No
  program reaches it with an unknown (Order 0). Not shown either way.

## 12. What the sources do

Read in `reference/repos`, unless marked recalled.

- **A literal (row 8's neighbour).**
  - Lean, `Elab/BuiltinTerm.lean`, `elabNumLit`: the type is the
    expected type, or a new synthetic unknown, and an `OfNat type n`
    instance unknown is made at once. A default instance closes it at
    the end (`synthesizeSyntheticMVars`). It does not wait.
  - rustc, `fn_ctxt/checks.rs`, an unsuffixed integer: the expected
    integer type, or the expected `IntVar`, or a new one. `fallback.rs`:
    "unconstrained ints are replaced with `i32`". It does not wait.
  - GHC, `Tc/Solver/Default.hs`, `applyDefaultingRules`: defaulting at
    the top, after solving. It does not wait.
  - The code here does the same for a literal (`Choice::Number` where
    the definition ends). Row 8 is not a literal: it is a word read as a
    number, a coercion.
- **A coercion or a pack (rows 8, 9, r1).**
  - Lean, `Term/TermElabM.lean`, `mkCoe`: a coercion is tried only after
    the types fail to unify. An expected type that is an unknown unifies,
    so the value's own type fixes it, and no coercion is tried.
    `.undef` postpones only a coercion whose types are both there but
    undetermined.
  - Lean, `elabAnonymousCtor`: `tryPostponeIfNoneOrMVar`. It postpones,
    since an anonymous constructor has no type of its own to give. The
    forms of rows 8 and 9 have one.
  - Agda, `Rules/Term.hs`, `postponeTypeCheckingProblem_` for a lambda
    and for an expression whose type is blocked: read, for those forms
    only.
- **A `_` of unknown class (row 3).**
  - Lean, `elabHole`: a natural unknown of the expected type at once.
    There is no class to read.
  - Idris 2, a hole takes the multiplicity of where it stands: recalled.
- **A join point (row 12).** Lean's `do` gives a join point the type of
  the `do` block, read where it is made. GHC's join points are made in
  Core, after inference. Both recalled.
- **A member of a role (r1).**
  - Lean, `Elab/App.lean`, `resolveLValLoop`: `tryPostponeIfMVar`, then
    default instances "to unblock it", then a refusal.
  - rustc, `fn_ctxt/_impl.rs`, `structurally_resolve_type`: a type still
    a variable is E0282, "type must be known at this point".
  - Neither reads an unknown as "not a member". Lean postpones where it
    can. Here, r1 is reached in the same place as rows 8 and 9, a part
    against its expected type, and Lean does not postpone that (`mkCoe`).

## 13. The rule, in the text's terms

"A part is read against its expected type as that type stands where the
part is read, and the parts of a statement are read in the order
written. Where the expected type is not known there, the part's own type
fixes it. A value is packed, a word read as a number, a value made
`.Initialized`, and a `_` made a request only against an expected type
known there. A join point's class is read where the join point is made."

It goes in `syntax.md`, Application, after One order. Some value of a
type (`syntax.md`), A cell and its content (`memory.md`), the words of
`values.md` and Holes then each point to it.

## 14. The move

- The text, one commit: the sentences of §13, and a line in each of the
  four places that point to it.
- A reason in `waited.rs`: the expected type as it stands where the part
  is read, in the order written (`ForGood` or `Juncture`).
- The places: rows 3 (`entries.rs`), 8 and 9 (`forms.rs`, two), 12
  (`decided_early.rs`), and r1 (`roles.rs`, its `as_it_stands` mark).
  Each changes its way and its mark, with no change of answer.
- Order 6 then: `answered_now` has no caller, and is deleted.
- Size: 2 files of the text and 6 of the code; about 40 lines, so
  120 to 160 by the record of this step. No program changes its answer;
  the quick run and `pairs.sh memory`.
- r2 stays as it is, a reader of the rules marked `as_it_stands`: no
  program reaches it, and moving it would change the error of a method
  of the rules' trait (§7, move 5).

## 15. Rows 61 and 64

The text: a decision that waits where paths meet is not proved there.
The meeting is read where the paths meet, a point of the walk in the
order written. A solution later in the same statement, a later entry of
the call that holds the `match`, could make the part the same or the
path contradict. The meeting has been read by then, and does not see it.
So the answer follows the order written, as for the five above. It does
not follow the order of the work: the meeting is read at its own point,
and a `Meet` step taken up on a wake reads after the solution. That is
the only way a wake reaches it, and no program shows it (none faulted
or changed under the two orders of `Woken`).

A rule that would not follow the order written: the meeting's decision
waits to the end of its statement. What follows the meeting in the
statement reads the token it leaves, where it stands. That is the wall
of §9 again, and the 21 programs of Order 5 meet it. No program was
written for a later entry that changes the meeting; this is argued.

# Part three: Order 8, the steps of a drain in the order written

Read on `main` at `bced371ab`: `unknowns.rs` whole (`wake`,
`ready_push`, `woken_new`, `wait`, `wait_new`, `next_ready`,
`drain_since`, the floor of an attempt, `clear_ready`); the three drains
(`woken.rs` of the askers, `stages.rs` of the stages, `walk/steps.rs` of
the walk, with `take_up_alone` and `take_up_chosen`); the walk's points
of a drain (`entries.rs`, `infer_meeting` and `check_against`, each
draining what woke since its part began, `part_ends`; `drain` from 0 at
the ends of a definition, a function, a meeting, a measure); the marks of
`woken_so_far` (`heads.rs`, `checked.rs`, `loop_heads.rs`,
`definition.rs`); `Woken` (`run.rs`) and the runner's tunings.

## How a drain takes its steps now

- A step is made by `wait_new` or `woken_new`, and its number is its
  place in `steps`, the order it was made in its statement. A step that
  waits again keeps its number (`wait`), as a walk kept on what it still
  reads does (`TakenUp::Kept`). A stage that waits again, and a
  comparison handed back, are new steps.
- `wake` moves an unknown's list into the queue of each crate, all under
  one wake number (`woke`), turned to the order they waited (Order 1).
  `woken_new` queues one step under a wake of its own.
- A drain of crate `by` takes from its own queue and the ones below,
  above the floor of the innermost attempt, and only wakes since its
  mark. `LastFirst` takes the last wake, so a step woken by a step taken
  up is taken next: it nests under it. `FirstFirst` takes the first wake
  since the mark.
- **What rests on the nesting.** The mark, the floor and the cost.
  - The mark keeps a drain at a part's end (`part_ends`) to what woke
    inside the part: that is a filter, by wake, and holds under any
    order among what passes it.
  - The floor keeps an attempt from taking what woke before it: also a
    filter, by place in the queue.
  - The cost: `LastFirst` finds its step in O(the steps of the last
    wake). `FirstFirst` finds it by a binary search, and both remove it
    from a `Vec`, O(the steps after it).
  - Nothing reads which order took a step: no mark, no attempt and no
    answer is kept by the nesting. The default is `LastFirst` because it
    is the one that nests, as a recursive elaborator would: not for a
    rule.

## The three answers

1. **The key is the place of the step in the order written: its number,
   under the step that was being taken up where it was made.** A step
   made where the walk stands outside every step taken up is made in the
   walk's order, which is the order written, and its number says it. A
   part given last is the rule's own order (`given_last`), and its step is
   made where the rule reads it: the number keeps that. A step made while
   another is taken up (a walk that waits again inside, a stage or a
   comparison its rules make) is written inside that step, so it comes
   before every step written after the one taken up. Its key is the
   chain of the steps being taken up where it was made, then its number,
   compared from the outermost. A walk taken up by its choice at an end
   (`take_up_chosen`) is a step taken up too, and what it makes is under
   it. A stage that waits again and a comparison handed back are new
   steps, under whatever was taken up where they were made: their
   number is where the work stood, which is the order written of what
   made them.
2. **One order across the three queues, within what a drain may take.**
   A drain takes, among the steps it may take (its own and below, since
   its mark, above the floor), the one with the least key, whichever
   queue holds it. It cannot take a step of a crate above: an asker
   cannot run a walk. So a walk woken earlier waits for the next drain of
   the walk, and a step taken while a step with a lesser key waits
   elsewhere is taken out of its turn. That is what the way checks
   (below), not what the order hides.
3. **What is left for `Woken`.** Once this is in, `LastFirst` and
   `FirstFirst` take the same steps in the same order, so one goes:
   `Woken` keeps `AtOnce` (each drain takes what it may, at once) and
   `AtStatementEnd`. `AtStatementEnd` changes when a step is taken, not
   which first: held, a step taken up after its statement sees what the
   rest of the statement fixed. `woken_two.lus` and `woken_content.lus`
   wake their two `match`es in the last part of their statement, so
   under `AtStatementEnd` they are taken at its end in the same order:
   one verdict, the order written's.

## The check of the way after it

`answered_in_order_written` faults today inside any step taken up. After
the move a step taken up in its turn is read in the order written, so
the reason it checks becomes: every step being taken up around the walk
was taken in its turn, no step waiting in any queue having a lesser key
where it was taken. A stack in `Unknowns` holds the steps being taken up
(their keys come from it) and how many of them were taken out of their
turn; a wait met by the way where that count is not 0 is LUS9003 at its
place. The count of Order 7 run again says how many reaches stand inside
a step taken up, and how many inside one taken out of its turn.

## The move, and its cost

- `unknowns.rs`: a field `under` on each step, the step being taken up
  where it was made; a stack of the steps being taken up, with the count
  of those out of their turn; `next_ready` takes the least key among
  what the drain may take, and says whether it was the least of all;
  `wake` no longer turns the list around, since the key orders it.
- `run.rs`: `Woken` loses `FirstFirst`, and `LastFirst` is `AtOnce`.
- The runner: the tunings lose the check under `FirstFirst`.
- `take_up_chosen` pushes its step on the stack.
- Cost: a pick scans what the drain may take, and compares keys, O(the
  steps of the chains) each: O(the steps waiting × the depth of steps
  taken up) for a pick, where `LastFirst` was O(the steps of a wake).
  The queues hold the steps of one statement. The quick run's
  instructions say what it costs.

## The count after the move, and rows 8, 9 and r1

The count of Order 7 again, with the move in and the five places on the
way of the order written (`scratchpad/structure/order/order8_count.patch`,
not landed; the counts in `order8_count.txt`). Where a reach meets a
wait it prints its place, the order of `Woken`, whether it stands inside
a step taken up and whether one of those was taken out of its turn.

| Place | Quick run: written / in a step in its turn / out of its turn | Library, `AtOnce` | `AtStatementEnd` |
|---|---|---|---|
| 3 | 2 / 0 / 0 | 6 / 0 / 0 | 1 / 0 / 0 |
| 8 | 982 / 5 / 0 | 3,925 / 0 / 0 | 671 / 0 / 0 |
| 9 | 982 / 5 / 0 | 3,925 / 0 / 0 | 671 / 0 / 0 |
| 12 | 65 / 0 / 0 | 6 / 0 / 0 | 1 / 0 / 0 |
| r1 | 3,177 / 53 / 1 | 10,801 / 96 / 0 | 1,865 / 16 / 0 |

No two orders differ on a program: the whole run passes under both, and
the library under every tuning fails only at the two budgets of
`failing.md`.

**What the way checks now.** That every step being taken up around the
walk was taken in its turn: where it was taken, no step waiting in any
queue had a lesser key. Inside a step taken in its turn, a part is read
in the order written, and the way answers. Inside one taken out of its
turn, a wait it meets is LUS9003 at its place.

**Rows 8 and 9 take the way**: 0 reaches out of their turn.

**r1 does not.** Its one reach out of its turn is in
`memory/array_cut.lus`, the `0` of `contents([0; 2])` at 24:80, and the
way faults there. The drain at the end of a part takes only what woke
since the part began (`part_ends`, by the mark). Step 1, woken inside
the part, was taken while step 0, a walk woken before the part began,
still waited. That mark is the nesting `LastFirst` had. The move that
closes it takes every step woken at a part's end, in its turn. It
changes which steps every program takes at the end of each part, so it
is not part of this one (`failing.md`). `played_call` keeps its mark of
`as_it_stands`, and `call_read` reads an unknown as no call.

# Part four: Order 9, a part's end takes every step woken

The walk's `part_ends` (`walk/steps.rs`) drains only what woke since the
part began. Its callers take that mark (`woken_so_far`) as the part
opens: `infer_meeting` and `check_against` in `entries.rs`, a loop's
head in `loop_heads.rs`, and a definition's value in `definition.rs`.
In `memory/array_cut.lus` that mark leaves step 0 waiting while step 1
is taken, and r1 is reached out of its turn.

## What rests on the mark

**An attempt.** No. `next_ready` takes from `max(floor, mark)` in each
queue. The floor is the length of each queue when the innermost attempt
opened, and giving the attempt up truncates the queues back to it. With
no mark the drain still takes nothing below the floor. A step woken
before the part but inside the same attempt is in the attempt's own
record (`Undo::Answered`, the queues past the floor), so giving the
attempt up takes it back with the rest.

**An unknown made inside the part.** No. A part no rule takes is given
up (`Typing::given_up`), and only its events are placed nowhere. An
unknown its walk made stays one of the statement. A step taken up is
resumed where it stood (`Typing::resumed`), in its own position of the
count, so its events go to its own place and not to the part's record.
This is already so for a step made before the part and woken inside it,
which the drain takes today.

**The door of the part (Waits 3).** No. A step taken in a drain says a
wait it meets at its own place (`wait_said` with the step's `place`), so
no wait of it leaves the part's door. A wait that does leave the door is
still the part's.

**The drain itself.** The mark is already dropped after any walk taken
up (`TakenUp::Walk` sets it to 0). Then the drain reads on from the
first woken. So most parts that take a walk already take what woke
before them. The mark only decides which step goes first, and the key
of Order 8 already decides that.

## The answer and the key

A step woken before the part can be taken at its end without leaving
the part's attempt. The floor bounds it, as it bounds every drain.

The key of Order 8 alone is not enough. Drained from 0, the part's end
changed what two programs say: `elaboration/woken_two.lus` and
`woken_content.lus` said LUS2001 at c1 in place of c2. A comparison wakes
both `match`es, steps 0 and 1. While step 0, c1, is taken up, a part
inside its rows ends and takes step 1, c2, inside step 0. c2 then fixes
the type of both results before c1's rows are read. The mark had kept
step 1 out, since it woke before that inner part. `in_turn` did not see
it: it compares with the steps waiting, and step 0, being taken up, is
on the stack and in no queue.

So the key is the order written, measured from where the walk stands.
Inside a step being taken up, a drain takes a step only where it stands
before that step or was made inside it (`stands_here`). One written
after it waits until the step is done, and the drain that took the step
takes it next. Outside every step, nothing bounds it. The mark then
keeps nothing that this bound and the floor do not keep.

## The move

`part_ends` drains from 0, and its four callers take no mark.
`next_ready` takes only a step that `stands_here`. The marks of the
lower crates' part ends (`stages.rs`, `woken.rs`) stay. They take only
their own queues and those below, and Order 8's count finds no reach
out of turn there.

Then r1 takes the way of the order written: in `call_read`, a value that
reads through to an unknown is no call of the member where the walk
reads it in its turn, and a wait met out of turn is LUS9003. No program
changes what it says. The quick run is 880, 0 failed, 1,405.18 G
instructions (1,406.02 G before). The whole run passes; `pairs.sh memory`
is the same 120 as `main`; the pins 69 held.
