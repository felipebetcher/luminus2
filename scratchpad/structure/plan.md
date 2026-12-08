# The plan of the organising

This phase makes the compiler's code easier to maintain, easier to add a
feature to, and harder to break the same way twice. The code is organised
first. The rules and the language are worked on after, in organised code.
Speed is not an aim of this phase.

Whoever coordinates reads this file first, and after every break. The
steps run in this order.

## What a task must say

- The step below it advances, and the number of that step it moves.
- A task outside the steps is started for two reasons only: it blocks a
  step, or the owner asked for it.
- A cost, a slow program or a wrong verdict found on the way is written in
  `scratchpad/specification/failing.md` and waits for step 6, unless it
  blocks a step.
- A task that moves code must make an access narrower, by a number. A move
  that leaves every access as it was is not a result.

## The steps

Measured on `6a2e9b345` (2026-12-07); the files over 1,500 lines, the
modules in a cycle and the `pub` items on `ebf415b7c`.

### 0. Three small fixes. Done.

### 1. The ground. Done.

The lists of `structure.rs` are marks beside the code (`luminus_tidy`:
1208 marks, 0 refused). The unused dependencies and re-exports are gone.
The measures are pinned (`tools/structure/pins.py`: 63 held).

### 2. Folders and files by concept. Done.

23 files of the sources are still over 1,500 lines. Each is split with
the step that organises its concept, not before.

### 3. State by its owner, and views in place of the ring of layers. Done.

Done: the layers of work, conversion, the count, typing and the writer
are each a part and a view, and forward nothing. Every attempt is a
bracket. The check holds the parts side by side, a rule names the part
or the view it takes, and the marks of an attempt are one function over
the parts (3a). The checker is parts side by side, lent by views of
the parts each crate of it keeps, and its marks are one function over
the parts (3b). The region of the values is seven parts, each the
owner of its fields (3c). What conversion, typing and the count keep is
private to its owner (3d). The walk's own state is parts beside the
checker's, each with private fields in the module of its concept (3e).

| What | Now | Aim |
|---|---|---|
| a. The flat check: the rules stand side by side, and a rule names the parts it takes | Done: 0 `evaluating(\|` closures (88 before), 0 `Deref` impls of the rules' layers (10 before; 12 left in the workspace, the checker's layers and types that are no layer), the marks of an attempt one function over the parts (6 `CheckpointPart` impls before) | 0, 0, one function over the parts |
| b. `CheckerState` by owner, and the checker's views | Done: the checker is 9 parts side by side (`Checker`, 33 fields and 16 visible to the crate before; 2 left visible, `dependents` and `standing_at`, which only the state crate reads), the askers', the search's and the tokens' parts beside it in the walk's root, each with private fields and its own mark; the views `Asking`, `Searching`, `Tokens` lend those parts, 0 `Deref` impls of the ring (4 written, 10 instantiated before) and no `layer!`, `OwnFields` or `Reaches*`; a function takes the part or the narrowest view it reads (336 functions in 107 files lent the whole state before; now 561 the root, 312 `Tokens`, 295 `Asking`, 209 `Searching`, 220 `Checker`, and 227 one part); the marks one function over the parts (`Checker::mark`); the state's modules in a cycle 10, cut 35 (53 before) | parts with private fields |
| c. `Region` of the values by owner | Done: 7 parts, each with private fields (42 fields, 41 visible to the crate before); each part written from its own module only (the nodes from their tables and the collection under them; 8 files wrote them before); the functions that change several parts take each by name (`Readings::lift`, `enforce`, `refine`, `Collection::collect`), and the region's mark, rollback and clear name every part | 7 parts with private fields |
| d. What the ports left wide | Done: 0 fields visible to the crate in `ConversionKept` (4 before), `TypingKept` (6) and `CountKept` (30 of 50); the count is its log (44 fields), the faults (`Faults`), what the replay leaves (`Replayed`) and where the walk stands (`WalkPosition`), each written from its own module only; the replay blames a place of its own, so 0 places are set by hand (22 before); `log.rs` is 1,450 lines and 5 files of `log/` (4,817 before), and 1 file of the count is over 1,500 lines (`replay.rs`; 2 before) | each field private to its owner |
| e. The walk's own state by owner | Done: the root's own state (12 fields, 11 visible to the crate, before) is 13 parts, each with private fields and its own mark in the module of its concept (`StatementWalk`, `WalksKept`, `LocalMembers`, `ShapesApart`, `ConstructorsWritten`, `RoleRead`, `StatementsOpened`, `FieldsWritten`, `Cells`, `StatementOwed`, `BlockOwed`, the meetings, the frames); each field written from its own module only (up to 3 files wrote one before: the shapes, the closed parts, the bodies owed, what is defined); the root's 17 fields stay visible to the crate, since they are the parts the walk lends apart (`lend!`); a function takes the root where it recurses into the walk, hands a function of the walk on or reads a setting of the root: 471 take the root (556 before), 299 `Tokens` (312), 193 `Searching` (209); functions that take one part, methods counted, 412 (300); the checker's knot 279 and its modules in a cycle 76, as before | parts with private fields |

### 4. The map of the crates. Done.

| What | Now | Aim |
|---|---|---|
| The search of proofs | Done: four crates, lowest first: the goals 3,104 lines, the decided theories 7,569, the propositions 3,577, the driver 2,765 (16,753 in one before); knots 3, 11, 4 and 7 (11 in one before); modules in a cycle 4, 11, 2 and 2 (28 in one before) | four crates (goals, decided theories, the library's propositions, the driver), a knot of 11 |
| The layout | Done: `luminus_rules_layout`, above conversion, reached through `Externals` | a crate of its own |
| The reading of paths | Done: the index of the log is the count's (`luminus_rules_use_count`, `paths/index.rs`); the checker keeps where the search stands and passes each question on (`path_index.rs`, 167 lines) | in `luminus_rules_use_count`, one version |
| The knots of items | checker 279, tokens 17 (102 before the door; what is left is the search through its mends, the theory's recursion), typing 39 | cut where the edge is not the theory's recursion |
| The names of the crates | Done: by concept; the crates of the rules say they are the rules' (`luminus_rules_typing`, ...), and 9 renamed in all (the table of old names to new is `designs/CLAUDE.md`) | by concept |

### 5. One place for each question, and types that refuse the mistake. Done.

Done: only the rules build `Expected` and `Comparison`; one reading of a
statement's paths, checked by the replay in every check; one reader of
which unknowns are open; one lookup of the member playing a role, and
one comparison of a value with it (`played_call`, `plays`), the only
one that can be written; one meaning of an escape, one reader of a
goal's head, one policy of a drain, and the constant standing the
engine entered read by its analyses from the engine. The
fields of `Typed` and `Made` are private to `typed.rs`, and each way a
rule makes or changes a typed term is a function there; the field of
`Admitted` is private to `admitted.rs`, and its makers to `admission/`.
The form of a value is private to `value.rs`: above values, a value's
head is read through `Settled` or `Value::as_it_stands`, and the tidy
lists every reader of the second, in every crate above values, with
its reason; five have none yet (`failing.md`, Readers of a value as it
stands with no reason yet). A `match` over the forms decides for each
form; a pick of one is an `if let`, a `matches!` or the view of its
enum.

What step 5 left is in `failing.md`: the five readers of a value as it
stands with no reason yet, for the step on the waits.

### 6. Three defects of structure: the waits, the order, the second account of the count. Under way.

The owner asked for these three on 7 December, each researched before it
is designed and designed before it is built. They are the kinds of
defect the fixes of 29 November to 5 December kept repeating
(`history.md`) and that steps 0 to 5 did not reach.

| Kind | What it is | Fixes of that kind | Stands at |
|---|---|---|---|
| The waits | a step that meets an unknown not solved yet keeps its work and is taken up later | 26: 17 answered where they should wait, 8 passed a wait up where no place keeps it (LUS9003), 1 the reverse | 69 places of the checker name `Stop::Waits`, 5 `Refusal::Stuck`, 6 `Escape::Waits` (the tidy's `waits`): some ten keep the work, the others read the wait as an answer and say why. One place says a wait nothing kept, as a fault of the compiler, where the statement ends |
| The order | an answer that follows the order the work was done in | 17: 9 the walk read in another sequence than the text, 8 a reading or a press placed before its boundary | 21 places answer before what could change them: 15 a real dependence, 6 only look so (`designs/order.md`); `pressed` is the one reader at a boundary; `library/array_list.lus` and `examples/lend.lus` answer otherwise under two orders of waking (`Woken`), since two requests at one token are answered in the order their steps are taken up |
| The second account of the count | the search reads what a path spent from an index of the log (`luminus_rules_use_count`, `paths/index.rs`, 1,355 lines) and the count judges the finished statement by its replay (`replay.rs`, 1,775 lines); they share the fold of `skeleton.rs` and no more | 15: 8 of the index, 7 of a token held twice or dropped by the lists of live tokens the loops and the meetings keep | 235 checks of the closing run where the two part (LUS9003), in 19 programs; 6 questions of the index no replay checks |

What other checkers do, read in `reference/repos` on 7 December:

- **One door keeps a wait.** Lean 4 catches `Exception.postpone` in one
  function, `elabUsingElabFnsAux` (`Elab/Term/TermElabM.lean`), which
  takes back the state and leaves a hole with the saved context on one
  list. Agda has `catchConstraint` and `postponeTypeCheckingProblem`;
  Idris 2 has `delayElab` and `delayOnFailure` (`TTImp/Elab/Delayed.idr`).
  None lets each caller decide what a wait means.
- **Where a step may not wait is said, and what stays open is the
  program's error.** Lean's context says it (`mayPostpone`,
  `withoutPostponing`), Agda's `noConstraints` runs an action as a
  problem and refuses what it left open, rustc's
  `structurally_resolve_type` says E0282 where a type "must be known at
  this point". Each names the place; none is a fault of the compiler.
- **A blocked term is read past by a named way.** Agda's `ifBlocked` and
  `abortIfBlocked` (`TypeChecking/Reduce.hs`).
- **One loop takes up what waited, in stages.** Lean's
  `synthesizeSyntheticMVars` goes around while a step made progress,
  then with postponing off, then the defaults, then the tactics, and
  only then reports what is stuck (`Elab/SyntheticMVars.lean`). Idris's
  `retryDelayed` is the same loop. A default is given by that loop and
  by nothing else.
- **A step that rests on earlier work waits on that work by name.**
  Agda's `newProblem` gives the constraints an action makes one number,
  and `guardConstraint` keeps a check until that problem is solved
  (`TypeChecking/Constraints.hs`).
- **The solver's state does not keep the order it was filled in.** GHC
  solves from a work list into an inert set and kicks out what a new
  equality can rewrite (`GHC/Tc/Solver/InertSet.hs`, The KickOut
  Criteria; KK3 is there for completeness). rustc holds each obligation
  with the variables it is stalled on (`traits/fulfill.rs`, `stalled_on`)
  and each kind of late check on a list of its own
  (`rustc_hir_typeck`, `typeck_root_ctxt.rs`, seven `deferred_*`).
- **Lean takes a postponed term up from the start**, with the state
  restored. Here a step is kept where it stopped (`CLAUDE.md`, Wait in
  place of doing again): what Lean does is no model for that part.
- **Derived data.** The index already says what it is valid for by the
  stamps of the log, as Lean checks a cache. What no source has is two
  readings of one log: the question is whether one fold can answer the
  search inside a statement and judge it when it ends.

Each kind is a design first, then the moves the design sizes. A design
is one session's: it reads the code and the sources, counts, and writes
`scratchpad/structure/designs/<name>.md` with its moves, each with a
number before and after and a size. No code changes in a design. Its
moves become rows of the table below before any is started.

| Task | Size | Ends when |
|---|---|---|
| Design: the second account (`designs/one-account.md`) | Done: the 235 have three causes, each with a program of a few lines (`scratchpad/structure/one_account/`). A, 145 checks: the certificate checks an answer that waits for a part placed nowhere at the member's end; the search is right; one line, tried, takes the 235 to 90. B, 84: a `match` the moves put in front begins in one record and ends in another, and the index folds each record alone; the count is right. C, 6: the index orders a mark and a use by their numbers in the log, not by where the mark is placed; the count is right. B and C are one defect, the index guessing the order the count reads in, and were read off traces, not proved by a fix. One reading is possible: the replay's engine (`Paths`, `Uses`, the fold of `skeleton.rs`) with a second driver for the search, on a trail. Three things only the search's driver reads stay, and the certificate holds them | the causes, the readings side by side, the lists of live tokens, the moves |
| Account 1: the certificate reads a part placed nowhere as empty | Done: 1 line of `replay.rs`, `tests/matching/an_address_matched_in_each_row.lus`. The 19 programs fail 90 checks under `pairs=all` (235), in 15 programs, 6 each: B 84, C 6 (`failing.md`). `pairs=all` fails `matching/` 0 (76), `memory/` 120 (189), `tokens/` 38 (38). The quick run passes, 1,406.50G instructions (1,406.26G) | the 235 are 90 |
| Account 3: the cost of going back to a mark, counted | Done (`designs/one-account.md`, move 3): each mark is taken up once; after a mark, a median of 11 events on the quick run (most 1,270; 83,182 in all, 1,739 take-ups), 7 to 13 on the three folders under `pairs=all`. 92% of the search's 214,823 questions come where the engine does not run today (an entry open, or an attempt). The count is `one_account/account3.patch`, taken off | the design says how many times a part walked later is taken up and how many events follow its mark |
| Account 2: every question is checked | Not landed: branch `feat/every-question-certified` (`3b8a67f03`). On the quick run 43 programs part in 532 answers: `path_spent_through_field` 514 (273 the index says spent, 241 the replay does), `path_spent_before` 10, `path_bound_at` 8; `path_spent` and `path_opened_into_names` none. Each is a copy in the index of a rule of the count (`designs/one-account.md`, Account 2); it lands after Account 4 | the questions no replay checks are 2 (6) |
| Account 4, sized: what it undoes | Done (`designs/one-account.md`, Account 4, sized): 22 kinds of change of `Paths` and `Uses`, one undo each, only `Skeleton`'s written. The driver goes back on the trail: twice the events after a mark, 166,364 on the quick run against the 232,397 the index reads, about 1.7 times; keeping the state at each mark copies some seven times as much. One engine needs first that `Paths` and `Uses` ask a class where a use reads it: 72% of the questions come where an entry is open. Five commits | the design lists each kind of change of `Paths` and `Uses` with its undo, and says whether the driver goes back or keeps the state at each mark |
| Account 4.1: a position asks its class where a use reads it | Done, no code (`designs/one-account.md`, Account 4.1): 105,250 of the 145,140 questions asked where an entry is open (73%) meet a class that waits in a read that cannot move, one that decides which positions are entered (an entry's erasure, a constant, a result, a function's kind, the end of a binding). Moving the three that can move (a binder's, a subject's, a callee's) frees none. rustc and Iris both decide the class where a resource comes in. The search's driver would take the walk's choice there, as the index does | no answer of the final count changes, instructions within 1%; it counts how many of the search's questions asked where an entry is open would meet a class that waits |
| Account 4.2: what the search's driver reads where a class waits | Done (`designs/one-account.md`, Account 4.2): of the five, three have the walk's choice to read (an entry counted and held alone, a constant computed, a function's body counted) and two have none (a result read as held alone; a binding read as not ending, as `unsure` does). The driver keeps the first entry whose class waited, asks it again at each question, as the index asks `unsure`, and reads the log again from it once it comes out | the classes stay asked where a resource comes in, as rustc and Iris do; one table of five rows, each with the walk's choice and the going back |
| Account 4.3: an undo for each change of the paths and the uses | Done: each change of `Paths` and `Uses` is made by a method that keeps its undo on a `Trail` (`PathsUndo`, 23 undos; `UsesUndo`, 18: the 22 kinds of the table, a kind with a push and a pop having one for each), and the positions by how they stood before one change (`PositionsBefore`). A trail keeps a change only while marked (`Engine::mark`, `back`); nothing marks yet, so the final run keeps nothing. About 580 lines and 290 of tests: two tests of the crate make each change past a mark and go back to an equal state, each alone and all under one mark. The tidy 0 refused; the quick run 876, 0 failed, 1,406.5 G to 1,402.75 G instructions | every kind of change has its undo (22 of 22; 1 had) |
| Account 4.4: the search's driver, beside the index | Done, on the branch `feat/search-driver-beside-index`, not landed (`designs/one-account.md`, Account 4.4): about 600 lines of driver and 530 changed. On the quick run (876, 0 failed with it on): 1. the driver and the index differ in 600 of 212,957 answers, and the driver does not stand there in 4,823; 2. of the index's 532 partings from the final count, the driver has 8; 3. the driver's own 2,180: 2,172 not reached (a part placed elsewhere), 8 by a class the walk chose, 0 by a cut; 4. events 396,874 against 232,596. On the 15 programs under `pairs=all` (90 failed as before): 8,387 differ, the index's 8,290 partings (654 behind the 90 checks) the driver has none of, and parts in none; events 9.3M against 3.9M. Instructions: 1,403.43 G off; 2,055.13 G with the driver's answers used, and `loops/written_cell.lus` fails there (90 `before` answers no count checks). The driver reads under the walk's refinements: ending one and putting it in force again changed two verdicts (`failing.md`) | three counts: the answers where the driver and the index differ; of the index's partings from the final count (90 checks, 532 answers), how many the driver has; the driver's own partings, each with its cause (a class the walk chose, a part placed elsewhere, a cut). And the events the driver reads |
| Account 4.5: the driver stands at every point, every answer is checked, and its cost is counted alone | on the branch of 4.4, not landed: the 2,172 answers and the 4,823 questions where the driver does not reach the point, read where the final run places the part; the checks of `feat/every-question-certified` brought in, so `before` is checked and `loops/written_cell.lus` is explained; the instructions of the quick run with the driver alone answering, the index's reading not run and nothing printed | the driver parts from the final count in 8 answers or fewer (2,180), stands at every question (4,823 not stood), no program changes what it says with the driver's answers used (1 does), the questions no replay checks are 2 (6); one number for the cost against `main` |
| Account 4.6: the questions read the driver, and the index's own reading goes | lands where 4.5's four ends hold and the quick run's instructions are within 3% of `main`; about 1,000 lines fewer in `paths/index.rs` (1,357 to about 300); `pairs.sh` on `matching`, `tokens`, `memory`, written again | the 90 are 0; where control gets and what is spent are each read by one code |
| Account 5: the live tokens are the count's | about 170 lines out of `unify.rs`, 18 callers keep their signatures; `pairs=all` on `loops/`, `memory/`, `tokens/`; after Account 4 | no reading of what is live outside the count |
| Design: the waits (`designs/waits.md`) | Done: the 80 places are 21 that keep the work, 11 that pass the wait up, 15 that answer for a reason later knowledge cannot change (8 of them "the way taken waits too", which nothing checks), 10 at a boundary the text names, 17 that answer now where a later solution could answer otherwise (5 with a later check, 12 with none) and 6 the wait itself. Beside them 103 lines read the wait variant of 12 other enums, which the tidy does not count. 5 of the 8 waits nothing kept were a probe that read less than its rule; no type refuses that, and none refuses a wait read as an answer (17 of the 26 fixes). A part's door can hold no wait, by its type | the kinds, the fixes against them, the text, the moves |
| Waits 0: a `Refused` holds no wait | Done: a `Refused` holds a `Rejection` (`Wrong` or `Differs`), which has no wait to hold, so the three arms that read a wait in a `Refused` as malformed are gone (`Refused::wrong`, `blame`, `solved_with`); the places that name a wait 80 to 77 (`refusal_stuck` 5 to 2). Wider: `Differ` is re-exported by `luminus_rules`, which the checker's state now names. 8 files, the 8 readers of `.refusal()` match `Rejection` | the places that name a wait are 77 (80) |
| Waits 1: the ways (`waited.rs`) | Done: `waited.rs`, 320 lines (most of it the reasons), and 70 places in 46 files of 8 crates. A place reads a wait by a way: `keeping` (27 places), `passing_wait_up` (5), `none_where_made_since` (1), `answered_for_good` (5), `read_again_by` (8), `answered_at` (7), `owed` (6), `answered_now` (12). By kind, against the design: K 27 (21), P 7 (11), F 14 (15), B 8 (10), O+ 6 (5), O− 12 (12); eight rows changed kind, each corrected in `designs/waits.md`. What is left of an error once its wait is apart holds none by its type (`Ended`, `Unwritten`, `Refused`). The places that name a wait 77 to 9 (`stop_waits` 7, `refusal_stuck` 1, `escape_waits` 1): the three reads in `waited.rs`, the maker, `failing`, `stop_ends`, `Leaves for Stop` (written `Self::Waits`, which the tidy did not see), `blame`, `blame_ended`. `waits answered_now` counts 12; the four readers with no reason name their solution in their `as_it_stands` mark; the eight `read_again_by` claims are in `failing.md`. Beside it: a token answered at its statement's end handed a bound passed on as a give-up; it passes up now. The quick run 876, 0 failed, 1,403.79 G to 1,403.77 G instructions; `pairs=all` the same failures as `main`: `memory/` 120, `matching/` 0, `tokens/` 38; the whole run passes, the pins 69 held | the places that name a wait are 9 (77); `answered_now` 12 |
| Waits 2: a woken step answers at its place | Done: each step taken up where it woke says a wait it meets at its own place (`wait_said`, as where a statement ends), the walk's, the askers' and the stages'; each drain says it where it takes the step up, and the drains end in `Ending`, an error with no wait (`unknowns::drain_since` in any such error, so the state names no `waited`). 11 signatures in 4 files, and 6 callers that handed a drain's result on as a `Stopping`; the pins hold. The quick run 876, 0 failed, 1,403.77 G to 1,403.65 G instructions | no drain passes a wait out (3 did) |
| Waits 3: a part's door holds no wait | Done: `infer`, `infer_meeting` and `check_against` end in `Ending`; what leaves the door is blamed at the part, and a wait is said there (`part_failed`, `wait_said`). rustc flagged 22 places in 19 files, each a caller that handed the part's result on as a `Stopping` (an arm, a tail, a closure); none read a part's wait. `failing` keeps its arm while the three custom walks under it return `Stopping`. The quick run 876, 0 failed, 1,403.65 G to 1,404.42 G instructions | a wait that leaves a part is refused there, named at the part; rustc flagged 22 hand-ons and 0 readers |
| Waits 5: nothing woken is left | Done: where a definition ends, a step not answered that is left in a queue of what is woken, or on the list of an unknown of the definition given its value, is LUS9003 at its place (`woken_left`). An entry of a kind is not read: its kind may be the least so far, owed to the block's end, and a driver cannot tell it from a final one (`failing.md`). Leaving every woken walk in its queue, the check finds them (13 in `elaboration/function_fields.lus`). The quick run 876, 0 failed, 1,404.42 G to 1,403.82 G instructions | a step kept whose unknown is solved is a fault at its place where the definition ends; none is found |
| Waits 6: the carried waits are counted | Done: the tidy's question `waits carried` reads the wait variant of the 12 enums of `keeps_wait`, 110 lines in 66 items, each marked with what it does and why: 9 keep the wait as a step, 41 pass it up (most as another carrier of it), 16 answer past it: 4 at a boundary (the block's end 2, the last 2), 6 for good (the goal's own hole 4, an unknown the attempt made, a share), 4 now (an order, a bound, a condition, a token in a field), 1 where a part failed, 1 a decision left open and asked again. No code of the compiler | the tidy counts `waits carried` 66: keep 9, pass 41, answer 16 |
| Waits 4: the statement's door holds no wait | Not done. Counted (`designs/waits.md`, Waits 4's count): rustc flags 57 places, 16 hand-ons, 6 readers at a statement's end, and 35 walks of a statement form, each of which opens the layer under it: the whole checker typed, which the design refuses. The line the types hold is the part's door (Waits 3); a wait that leaves a statement outside every part is still a fault said at the statement, and a step left woken is found where its definition ends (Waits 5). What is left is in `failing.md`, A wait that leaves a statement outside every part | `blame_ended` keeps its arm for a wait: 1 |
| Design: the order (`designs/order.md`), after the waits | Done. An answer follows the order two ways: a reading before the knowledge it needs (the 21 places, 8 fixes), or the walk's sequence against the text's (9 fixes, which no order of `Woken` reaches). Of the 21, 15 are real and 6 only look so; 4 programs (`scratchpad/structure/order/`) pass under all three orders. The failure at `array_list.lus` 806 is neither: two requests at one token are answered in the order their steps are taken up, and the second compares a count as written. The rule of Lean, GHC, rustc, Agda and Idris 2: a reader waits, and only `pressed` reads as it stands, at a boundary the text names; among what waits, the order made. With `answered_now` deleted, a type refuses a wait read as an answer; nothing refuses a rule's reader that says no of an unknown, an answer read off a written form, or the walk's sequence. The two orders are enough as a net. Six moves, the first, the order made for the requests of a statement, about 30 lines | it counts the places an answer can follow the order of the work, and the moves say what each waits on |
| Order 0: how often each place reads a wait | Done: the patch `scratchpad/structure/order/count.patch`, not landed. 8 of the 21 meet no wait on the quick run nor on `tunings=all` of `library/` and `examples/` (7, 21, 22, r2, r4, 11, 20, 41), row 13 once; rows 8 and 9 979 and 5,267 times, r1 3,219 and 14,659, r3 538 and 2,173, row 48 339 and 1,474; row 55 only under the tunings, 6 | the design's table of the 21 places says, for each, how many times a program reaches it with an unknown open |
| Order 1: the requests of a statement are answered in the order they were made | Done: the requests of 806 are five kept moves in the walk's queue, on two unknowns, and the list of an unknown's steps holds the last to wait first, so `FirstFirst` took them in the reverse of the order they waited. `wake` now queues one unknown's steps under one number in the order they waited, and every order of `Woken` takes them so; the order between wakes stays the run's. 40 lines of `unknowns.rs`; the whole run and `pairs.sh` say the same; 1,403.55 G (1,402.48 G) | the programs that fail under an order of `Woken` are 0 (2); no other program moves |
| Order 2: six places read under `pressed` | Done, but rows 3 and 12: rows 7, 10, 21, 22, 20 and 41 keep their wait and the boundary reads it; 21 and 22 at the call of the loop, not at the measure. Row 12 stays answered now: leaving its meeting to the ends made 26 programs fault (LUS9003). Row 3 was moved and taken back: the quick run passed, but a `_` kept as a step at the end of a branch made 33 pairs of `memory/valid.lus` fault. Rows 7, 20, 21, 22 and 41 are reached by no program. 10 files; the quick run 876, 0 failed | `answered_now` 8 (12) |
| Order 3: rows 55 and r4 wait on the decision | Done: an edge passes its wait up as the request does, and `record_of_cell` reads the record's head through `settled_head`. Row r4 is reached by no program. `sliced.rs`, `pieces.rs`, about 30 lines, no signature; the quick run, `pairs.sh tokens` and `memory` | `answered_now` 7 (8); the readers with no reason 3 (4) |
| Order 4: rows 8 and 9 wait on the head of the type expected | Stopped, on the branch `refactor/order-4`: kept as `Step::Inferred`, the form waits; the quick run 471 of 876 fail, 7 with LUS9003, the shortest `matching/refined_sum_occurrence.lus` (the design, move 4) | `answered_now` 7, as before |
| Order 5: the six rules in the text, then their places | Done in part. The text, one commit; the rule of paths that meet corrected after rows 61 and 64, pressed there, made 21 accepted programs fail. Row 26 waits on its slot; rows 13, 62 and r3 answer by the text. Rows r1 (650 programs fail with it), r2, 61 and 64 are not moved. The quick run 876, 0 failed | `answered_now` 4 (7); the readers with no reason 2 (3) |
| Design: the six places that could not wait (`designs/order.md`, a second part) | Done. Seven readers cannot wait, not the 35 walks: four for rows 8 and 9 (`some.rs` `packs`, `checked.rs` `cells_where_array`, `function_drivers.rs` `function_type_driven`, `fuel.rs` `gap`), one for row 3 (`unify.rs` `head_of`, a branch's block entering its scope), one for row 12 (`call.rs` `given_last`, a call of the join point), one for r1 (`cells.rs` `initialized`, 984 faults). Each reads the type of a part kept open, where it stands. No dependence on the order of the work for any of the six, because each is read once where the walk reaches it in the order written, and no wake takes it up. Rows 8, 9, 3, 12 and r1 follow the order written: row 9 shown by `elaboration/read_where_it_stands.lus` (LUS2001 one way, accepted the other), the others argued; r2 is reached by no program and stays. Lean (`mkCoe`, `elabNumLit`, `elabHole`), rustc and GHC read a part against its expected type as it stands, and none waits. The 471 of Order 4 fail at three lines of the library, where the stages default `T = _` before the form takes its own type. The rule: a part is read against its expected type as it stands where it is read, in the order written, in `syntax.md`, Application. The move: that sentence, a reason in `waited.rs`, and the five places re-marked (6 files of code, 2 of the text, about 40 lines, so 120 to 160); then `answered_now` goes. Rows 61 and 64 follow the order written, not the order of the work; a rule free of it waits to the statement's end and meets the same wall, the 21 programs | each of the six is either shown to be no dependence, with its reason checked, or has a move sized; the count of readers that cannot wait |
| Order 7: a part is read against its expected type as it stands, in the order written | Done in part. The count (`order7_count.patch`, not landed; the design, §11): rows 3 and 12 are reached inside a step taken up 0 times, on the quick run and on `library/` and `examples/` under each order of `Woken`. Rows 8 and 9 are reached so once (`matching/scrutinee_fixed_later.lus`), and r1 46 times on the quick run and 96, 16 and 16 on the library under the three orders. There rows 8 and r1 follow the order between two wakes, which is the run's: `woken_two.lus` and `woken_content.lus` swap their verdicts between `LastFirst` and the other two orders (`failing.md`). The text, one commit: Read where it stands, in `syntax.md`, Application, four places that point to it, and `elaboration/read_where_it_stands.lus` and its refused twin. The way `answered_in_order_written`, whose reason is checked: a wait met inside a step a drain takes up is LUS9003 at its place. Rows 3 and 12 take it, and the tidy's question `waits in_order_written` names the text at each. Rows 8 and 9 stay on `answered_now`, and r1 as it stands. The quick run 878, 0 failed, 1,403.92 G instructions (1,403.55 G at Order 1); `pairs.sh memory` the same as `main`; the whole run passes | `answered_now` 0 (4); the reaches inside a step taken up are 0, or each is a program named in the design; the readers with no reason 1 (2), r2, which no program reaches |
| Order 8: the steps of a drain are taken in the order they waited, across wakes | Done (the design, part three). A drain takes, among the steps it may take, the one of least key: its place in the order written, its number under the steps being taken up where it was made; one taken while a lesser waits elsewhere is out of its turn, and the way of the order written faults inside one. `Woken` keeps `AtOnce` and `AtStatementEnd`: `FirstFirst` took the same steps as `LastFirst` once the key decides. `elaboration/woken_two.lus` and `woken_content.lus` pass under every tuning with the marks the order written gives. No other program moved: the quick run 880, 0 failed, 1,405.69 G instructions (1,403.92 G); `pairs.sh` `matching` 0, `tokens` 38, `memory` 120, as `main`; `tunings=all` on `library/` and `examples/` 7 min 30 s, the two budgets of `failing.md`; the whole run passes; the pins 69 held. Rows 8 and 9 take the way of the order written: Order 8's count (`order8_count.txt`) finds them out of their turn 0 times. r1 is reached so once, in `memory/array_cut.lus`, since a drain at a part's end takes only what woke inside the part (`failing.md`), and stays as it stands. The quick run 880, 0 failed, 1,406.02 G; `pairs.sh memory` as `main`; the whole run passes | the two programs say the same under every order of `Woken` (they swap); `answered_now` 0 (2); the readers with no reason 1 (2); the orders of `Woken` that still differ, counted |
| Order 6: `answered_now` is deleted | Done: `Waited::answered_now` is deleted, after rows 8 and 9 took the way of the order written; the tidy's question `waits answered_now` stays counted at 0, so one written again is refused. A wait read as an answer has a reason of `waited.rs` or is pressed at a boundary. The readers as they stand with no reason: `fields_of` (r2, reached by no program), `played_call` (r1, out of its turn once, `failing.md`) and `waits_on_constant`. The build and the tidy | a wait read as an answer outside `pressed` or a way with a checked reason does not compile |
| A closing run after the waits and the order | Done on `97a47a796`, 32 minutes: `programs: 880 programs, 2 failed`, the two budgets; `meetings: 793 programs, 108385 checks, 158 failed`, the 68 older with the same codes and the 90 of the certificate. Against `ed180db69` (4 programs, 303 meetings), 145 meetings of LUS9003 left in 4 programs at `f1db30c30` (an answer read from a part placed nowhere is checked at its point), and `library/array_list.lus` and `examples/lend.lus` pass since `d1522a90c` (Order 1). Each was checked on the commit and the one before it. No meeting fails that passed; nothing to fix (`failing.md`, Where the certificate parts) | the programs that fail are the 2 budgets of `failing.md`, the meetings that fail are the 68 older and the 90 of the certificate, and each other difference is named with its cause |
| Order 9: a part's end takes every step woken, in its turn | `walk/steps.rs`, `part_ends`, and `unknowns.rs`, read whole first: what rests on the mark of a part's end (an attempt, an unknown made inside the part). It stops where a program changes what it says. Then r1 takes the way of the order written | the reaches out of their turn are 0 (1, `memory/array_cut.lus`); the readers with no reason 2 (3) |

How a move of this step is checked: the tidy and the quick run before
each push; once, when the move is whole, `scratchpad/structure/pairs.sh`
on the folders it reaches, which compares with the failures of `main`
held in `scratchpad/structure/pairs/`. No run of `main` is made to
compare with, and none is repeated after a rebase.

What is not in this step, and waits in `failing.md`: the 68 older
failures of the meetings, the 4 programs that fail under a tuning, and
the costs.

## The tasks left, each with its size

A task ends at what its last column says. What it leaves wide is written
in `failing.md` and is no new task of its own: a step closes with the
tasks listed here. A task is sized before it starts, by what it moves and
what it touches.

| Task | Step | Size | Ends when |
|---|---|---|---|
| `Typed` is built in one module | 5 | Done: 0 fields of `Typed` and `Made` visible outside `typed.rs` (10 before), the literal there alone; 3 makers `pub` (`again`, `holding_as`, `taken_up`), each called by the checker | the literal is private to `typed.rs` |
| The search: its recursion through one door, in one crate still | 4 | Done: 0 calls from a decider up to the driver (4 before); they go through `DriverAbove` (`goal.rs`), two function pointers the driver sets in the search's part. The knot is 11 items (82 before), equality's interning; files over 1,500 lines 0 (3 before): `deciders.rs` is `answer.rs`, `goal.rs`, `table.rs`, `driver.rs`, `report.rs`, `one_constructor.rs`, `contradiction.rs`; `equality.rs` and `valid.rs` are folders along their sections. Every module of the crate is still in one cycle (28 of 28; 13 of 13 before): the search's part names the driver's types and holds the door. A decider is a module, a line of `TABLE` and a line of `lib.rs`, as before, and now names `goal.rs` and `answer.rs` and no item of the driver. Instructions: the quick run 1,411.6 G to 1,412.7 G, `equality/deep_rows.lus` 58.15 G to 58.15 G | the knot is 11 items |
| The search: four crates | 4 | Done: `luminus_checker_goals` (the goal and its door, the answer and the messages a failure makes late, the part and its view, the case readers, the lemmas, the questions in work), `luminus_checker_theories`, `luminus_checker_propositions` and `luminus_checker_search` (the driver, its table, cases, contradiction, one constructor, the report), with 0 pairs up (16 proposed before the goals took their types: what a decider's answer names, `said.rs`; what it reads of cases, `case_readers.rs`, and of the questions in work, `in_work.rs`; the part made by the driver, `driver::search_kept`). Items `pub` in the four 181 (56 in one before): 111 named by one other crate only (33 before). Whoever is above the goals may now build a `Within`, a `DriverAbove`, a `Proof` and a `SearchKept` with a door of its own; none is a verdict, since what they carry is proposed and the rules check the proof written. The budget of a question and a refutation's reads and splits are behind methods, and the part's fields stay private. Knots and modules in a cycle: the goals 3 and 4 (the part holds the door, whose functions take the view), the theories 11 and 11 (equality's interning; every theory reads equality's exchange), the propositions 4 and 2 (the reading of a value in memory), the driver 7 and 2 (the driver and cases, the search's own recursion). Instructions: the quick run 1,412.4 G to 1,411.3 G, `equality/deep_rows.lus` 57.77–57.79 G to 57.76 G, `propositions/cases.lus` 27.52 G to 27.52 G | no cycle of crates |
| The tokens: two edges of recursion cut, the modules by concept | 4 | Done: 0 calls up from the call driver and the driver of stages to the search (2 before, `steps` to `search_call`, `staged` to `token`); they go through `SearchAbove` (`view.rs`), two function pointers the search sets in the crate's part, and the stage of the search for a token is the search's (`search/stage.rs`). The knot is 17 items (102 before), the search through its mends (`find`, `chosen`, `by_address`, `moves/mend/`), the theory's recursion. `lib.rs` holds the doc and the modules, 0 items (52 before) and 184 lines (1,889); the modules are in `call/`, `search/`, `moves/` (with `mend/`) and `waits/`, and `in_front.rs` and `view.rs` stand at the root; files over 1,500 lines 0 (2 before). Every module but `lib.rs` is in one cycle (28; 24 before, `lib.rs` now five modules of it): each takes the view, and the waits write the moves they found. 299 functions take `Tokens`, as before. Instructions: the quick run 1,413.3 G to 1,412.4 G, `memory/an_address_moved_back_to_its_own_number.lus` 92.52–92.59 G to 92.49–92.66 G | the knot is 17 items |
| The layout leaves conversion | 4 | Done: `luminus_rules_layout` (2,639 lines: `layout.rs`, `records.rs`, `layout_node.rs`, `rep.rs`) sits between conversion and the count; conversion (30,513 lines to 28,123) names no item of it and calls `layout` and `rep` through `Externals`, two function pointers in `ConversionKept` that the check is made with. Conversion's knot is 222 items (258 before): the layout's 30 left (`in_program` among them, now the class's and outside the knot), and 6 of conversion that were in it only through the layout (`constructors_laid`, `constructors_built`, `needs_tag`, `read_fact`, `relation`, `negated`); the layout's own knot is 6 (`laid*`, a type's recursion into its fields). Files over 1,500 lines in conversion 2 (3 before). Made reachable to the layout, behind traits a driver cannot name: 6 methods of conversion that were `pub(crate)` join their modules' `*ForRules` traits (2 of them new, `PolynomialsForRules`, `PropositionsForRules`), and the writer and the machine are lent apart (`WorkForRules`); `pub` besides: `ConstructorsLaid` and `Waiting`, the result and argument of `constructors_laid`, and `Externals`, the door. Instructions: the quick run 1,412.6 G to 1,413.1 G, `memory/layouts.lus` 27.77 G to 27.78 G | conversion's knot loses the layout's items |
| The forms of a value are one list (`base.md`, move 4) | 5 | Done: the forms are written once, the generic enum `ValueForm<Waiting, Unforced>` (`value.rs`); 3 declarations before (`Value`, `SettledHead`, the 15 views of `AsItStands` each a full `match`). `Value` and `AsItStands` are aliases of it at `Flexible` and `Suspended`, so `as_it_stands` returns the value itself and the enum stays open; `SettledHead` is it at `Never` (`weak_head.rs`), and a `match` on `head()` by value leaves out the arms of a wait. The views are generic `if let`, each `#[inline]`, with one widening (`ValueForm::value`) and one narrowing (`Value::without_a_wait`), each a 13-arm `match`; `Settled` derefs to its head, and its 9 forwarders and `value()` are gone. View code 488 lines to 334 (the views, the conversions, `SettledHead` and `Settled`'s methods; 12 views of 10 lines each as rustfmt lays them out). Full `match`es over the forms in values and conversion 75 to 61; those that pick one form 24 to 10, the 10 left among the 97 of move 6. The tidy's `asked_whole` reads an alias of an enum asked whole under its own name, so `Value::` and now `SettledHead::` tests are refused as before. The knot of `luminus_values` is 22 (21): the alias `Value` is an item beside `ValueForm`. Until `Value` is closed, a view is callable on a `Value` with no `as_it_stands()`; none is, and closing `Value` refuses it at compile time. `size_of::<Value>()` 8. Instructions: the quick run 1,412.4 G to 1,408.4 G, `arithmetic/lexicographic.lus` 34.08 G to 34.03 G | one list (`ValueForm`), `SettledHead` an alias of it, the forwarders gone; `Value` still an open enum |
| `Value` is closed (`base.md`, move 5) | 5 | Done: `Value` is a struct of one field, `ValueForm<Flexible, Suspended>`, private to `value.rs`; a reader outside names the door, `as_it_stands`, or `Settled`, and a builder a maker or `Value::from`. Lines that named a form through `Value::` on `f6ae52829`: values 282, conversion 562, and above 440 (typing 127, count 80, layout 41, rules 32, writer 31, the checker's crates 129); 0 after, by construction: rustc refuses the path. Of them 1,127 lines now read through `ValueForm::` after the door (conversion 529, values 300, typing 103, count 64, layout 39, tokens 26, rules 25, writer 24, theories 14, checker, asking and state 1 each) and 215 build by a maker. 13 makers, one for each form; 7 are `pub(crate)` (a closure, a tuple, a constructor applied, a literal, a suspension), whose handle only the region makes. `Value::from` 44 sites to 55, each a form bound by `@` in an arm and given back as a value. Calls of `.as_it_stands()` by crate, before and after: conversion 191 to 236, typing 38 to 46, layout 17 to 20, count 10 to 17, checker 11 to 13, asking 9 to 10, tokens 7 to 9, writer 6 to 8, theories 3 to 5, rules 2 to 3, goals 1, propositions 1, state 0 to 1, values 8 to 34; besides, 4 name the door as a function (`.map(Value::as_it_stands)`), which the tidy now reads as a call. Item marks of `as_it_stands`: the rules' group 51 to 69, the checker's 30 to 37; the places conversion's 25 module marks excuse 130 to 146. 24 functions read the form raw with no mark (conversion 10, the rules above it 7, the checker 7): 19 now have their reason, and 5 are marked unlisted (`failing.md`); the one maker of `Settled`, which takes the form through `without_a_wait`, has its mark too. The tidy's rule reads the rules, the solvers, the checker and the program, every group above values (the rules and the checker before), and the texts `.as_it_stands()`, `Value::as_it_stands` and `.without_a_wait()` (the first alone before). Patterns name `ValueForm::`, since `AsItStands` is also the answer of a comparison (`questions.rs`). The knot of `luminus_values` is 22 (the field names `ValueForm`, not its alias); its modules in a cycle stay 19, held by the nodes and the readings, not by the door. `size_of::<Value>()` 8 to 8. Instructions on `f6ae52829` and after: the quick run 1,409.4 G to 1,401.8 G, `arithmetic/lexicographic.lus` 27.24 G to 27.06 G, `equality/deep_rows.lus` 57.62 G to 57.02 G | `Value` is a struct whose field is private to `luminus_values`; rustc refuses a raw read above conversion |
| A view of one form is an `if let` (`base.md`, move 6) | 5 | Done: `match`es over the enums of forms (those the tidy asks whole or sends to a question: `ValueForm`, `Form`, `Expression`, `Pattern`, `Shape`, ...) that list every variant to pick one, counted by `picks.py`: 133 on `8e3b1b268` (2,445 lines; typing 28, terms 26, reduced 31, values 18, conversion 9, the checker's crates 17, work 2, layout 1, writer 1) to 24. 72 in the module of their enum are an `if let` or a `matches!`; 14 in modules that say they read the variants are too; 22 ask the view of their enum (`ValueForm::literal`, `Shape::neutral`, `Form::application`, `SequenceStatement::case`, `Head::local`, ...), and `Form` gains one, `sort`, for the one reader of a sort; 1, a step of an address, is a `matches!`. 1,130 lines of variant lists removed, 999 lines net. The 24 that stay decide: 7 whose list says why a form answers no (`A member applied is read above`, conversion, typing, writer), 8 that choose among the kinds of the form they pick (two or three arms of `Pattern::Apart` or of `Form::Primitive`, and `Expression::Function`), 5 whose other arm does work (walks a pattern's parts, refuses the program with a message, computes a shape or a value), 2 of `TypeSource`, whose readers the tidy asks to name every group, and 2 of conversion's walk `Shape`, which has no view and whose `Shape::Tuple(` the tidy reads as the readback's (one with a comment). Full `match`es over those enums that decide: 174, unchanged. Instructions: the quick run 1,401.6 G to 1,402.6 G | no such list |
| Four copies are one function each (`copies.md`, 2, 3, 7, 8) | 5 | Done: each has one implementation. The meaning of an escape, 2 to 1: `Refusal: From<Escape>` beside `Escape`, read by the writer (4 sites) and by `Stop: From<Escape>` (`Stops for Escape` and 4 sites). The reader of a goal's head, 2 to 1: `goal_head`, generic over the holder and given how it lends `Converting`, read by `Converting::goal_head` (3 sites) and `HoldsChecker::read_goal_head` (8). Taking up what woke since a mark, 3 to 1: `unknowns::drain_since`, generic over the holder, each crate giving its step-taker, which says what it did (`TakenUp`); read by the askers, the stages and the walk. What enters a constant standing, 2 to 1, and a third reader found (`Paths::computes`, which read only `EnterConstant`): the engine keeps the standing's type and what it computes (`Computing`), read by `Compiled` and `Closed`; `constant_whole` reads the event for the value, its place and `Content`, a difference written at both places. Code lines 180 removed, 148 added; comments 40 more. Wider: `goal_head` `pub` and re-exported (the checker calls it), `drain_since` and `TakenUp` `pub` (three crates call them), and two `From` impls; the tidy's `handed_code` 5 to 6, for `goal_head`, marked. Narrower: the checker's `escaped` gone, `goal_reading`, `goal_read`, `GoalReading`, `GoalRead` `pub(crate)`, the re-exports `GoalRead` and `Given` gone, `next_ready` and `holds_woken` private; the tidy's marks of the waits 2 fewer. Instructions: the quick run 1,409.9 G to 1,409.6 G | each has one implementation |
| A role's former applied is asked in one place (`copies.md`, 5) | 5 | Done: 0 comparisons by hand of a role's member outside `roles.rs` (9 before: `Valid`, `Kept`, `Full` and `Array` in the propositions, `Empty` in equality, `natural` in unification, a trait's field in the tokens, `Content` in the walk, and the operations of numbers in the state). `Played::is` is private to `roles.rs`, so the compiler refuses the next one. A reader of a former's role asks `played_call` at the weak head (`library::former_call`), and one that read a member asks `plays`. The owner now also reads a stuck call of a member with no body (`natural` at an unknown), which only unification's copy read. 0 verdicts changed: every role the copies read is a declared former or that external, where the two readings agree. Instructions: the quick run 1,409.7 G to 1,413.1 G | none by hand; after the search is four crates |
| The names of the crates | 4 | Done: 9 crates renamed, no item renamed, moved or made wider; the tidy's 1,239 marks and the 69 pins the same under the new names | last |

No task, because the verification of the designs refuted them: an order
enforced between the folders of the walk, typing in four crates,
conversion split by concept.

### How what only the rules call is held

By traits a driver cannot name (`*ForRules`): 64 traits of 216 methods,
62 of them with one implementor, the view. This stays. It is the
extension trait rustc uses (`#[extension]`, 39 uses in
`reference/repos/rustc`), and here the compiler refuses a driver that
calls one, where rustc keeps the like by a lint
(`DIRECT_USE_OF_RUSTC_TYPE_IR`) or leaves the method `pub`. A method's
signature is written in the trait and in its `impl`; the compiler checks
the two agree, so they cannot drift. A crate step 4 cuts adds its own.

A function takes a view, a struct of borrows of the parts it reads, and
not a trait with a getter for each part: two parts taken through two
getters of one `&mut` do not borrow apart (E0499). A trait lends the
whole view in one call (`HoldsConverting::converting`), which is how a
driver, generic or not, reaches the rules.

## The numbers that say the organising worked

| Measure | At the start | Now |
|---|---|---|
| `pub` items no other crate names | 763 | 81 |
| Files over 1,500 lines | 35 | 15 |
| Functions that only forward between layers | 375 | 0 in the rules |
| Closures that only split a borrow | 484 | 0 |
| Functions that take the whole view of typing, of the writer | 675, 117 before 3a | 661, 106 |
| Items in a knot, the largest of each crate summed | 893 | 662 |
| Modules in a cycle | 265 | 333 |

Measured on `ed180db69` by `structure.py` and `pins.py --print`; the
start is the first tables (`3cb883762`). The knots outside conversion
were 638 and are 439; conversion's was 255 and is 223.

The modules in a cycle went up and stayed up. A file split along its
sections is several modules where it was one, and a type whose methods
sit in several files holds them in one cycle: the search of proofs was
13 modules in a cycle in one crate and is 19 in four. What came down is
the knot of items, which says what cannot be read apart.

## Where the designs are

`scratchpad/structure/designs/`: `contexts.md` and `verify-contexts.md`
(the parts and the views), `close-attempts.md`, `checker.md`, `base.md`,
`conversion.md`. Where the code or the text of the language says
otherwise, it wins. What each port left open is in `failing.md`, in "The
layers of the rules, after the ports to parts and views" and "The marks
of an attempt that are still written by hand".
