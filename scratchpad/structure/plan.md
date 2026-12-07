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

### 4. The map of the crates. Under way.

| What | Now | Aim |
|---|---|---|
| The search of proofs | Done: four crates, lowest first: the goals 3,104 lines, the decided theories 7,569, the propositions 3,577, the driver 2,765 (16,753 in one before); knots 3, 11, 4 and 7 (11 in one before); modules in a cycle 4, 11, 2 and 2 (28 in one before) | four crates (goals, decided theories, the library's propositions, the driver), a knot of 11 |
| The layout | Done: `luminus_layout`, above conversion, reached through `Externals` | a crate of its own |
| The reading of paths | Done: the index of the log is the count's (`luminus_count`, `paths/index.rs`); the checker keeps where the search stands and passes each question on (`path_index.rs`, 167 lines) | in `luminus_count`, one version |
| The knots of items | checker 279, tokens 17 (102 before the door; what is left is the search through its mends, the theory's recursion), typing 39 | cut where the edge is not the theory's recursion |
| The names of the crates | by layer | by concept |

### 5. One place for each question, and types that refuse the mistake. Partly done.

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

Left:

- `Value` is closed: above conversion, the head of a value is read
  through the door that waits. 13 readers read variants raw today
  (`designs/base.md`).

### 6. The rules and the language, in organised code. Not started.

The waits, the order of a statement's end, the repair of records, the 68
failures of the combinations, the six questions of the index the replay
does not check, and the costs recorded in `failing.md`.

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
| The layout leaves conversion | 4 | Done: `luminus_layout` (2,639 lines: `layout.rs`, `records.rs`, `layout_node.rs`, `rep.rs`) sits between conversion and the count; conversion (30,513 lines to 28,123) names no item of it and calls `layout` and `rep` through `Externals`, two function pointers in `ConversionKept` that the check is made with. Conversion's knot is 222 items (258 before): the layout's 30 left (`in_program` among them, now the class's and outside the knot), and 6 of conversion that were in it only through the layout (`constructors_laid`, `constructors_built`, `needs_tag`, `read_fact`, `relation`, `negated`); the layout's own knot is 6 (`laid*`, a type's recursion into its fields). Files over 1,500 lines in conversion 2 (3 before). Made reachable to the layout, behind traits a driver cannot name: 6 methods of conversion that were `pub(crate)` join their modules' `*ForRules` traits (2 of them new, `PolynomialsForRules`, `PropositionsForRules`), and the writer and the machine are lent apart (`WorkForRules`); `pub` besides: `ConstructorsLaid` and `Waiting`, the result and argument of `constructors_laid`, and `Externals`, the door. Instructions: the quick run 1,412.6 G to 1,413.1 G, `memory/layouts.lus` 27.77 G to 27.78 G | conversion's knot loses the layout's items |
| The forms of a value are one list (`base.md`, move 4) | 5 | Done: the forms are written once, the generic enum `ValueForm<Waiting, Unforced>` (`value.rs`); 3 declarations before (`Value`, `SettledHead`, the 15 views of `AsItStands` each a full `match`). `Value` and `AsItStands` are aliases of it at `Flexible` and `Suspended`, so `as_it_stands` returns the value itself and the enum stays open; `SettledHead` is it at `Never` (`weak_head.rs`), and a `match` on `head()` by value leaves out the arms of a wait. The views are generic `if let`, each `#[inline]`, with one widening (`ValueForm::value`) and one narrowing (`Value::without_a_wait`), each a 13-arm `match`; `Settled` derefs to its head, and its 9 forwarders and `value()` are gone. View code 488 lines to 334 (the views, the conversions, `SettledHead` and `Settled`'s methods; 12 views of 10 lines each as rustfmt lays them out). Full `match`es over the forms in values and conversion 75 to 61; those that pick one form 24 to 10, the 10 left among the 97 of move 6. The tidy's `asked_whole` reads an alias of an enum asked whole under its own name, so `Value::` and now `SettledHead::` tests are refused as before. The knot of `luminus_values` is 22 (21): the alias `Value` is an item beside `ValueForm`. Until `Value` is closed, a view is callable on a `Value` with no `as_it_stands()`; none is, and closing `Value` refuses it at compile time. `size_of::<Value>()` 8. Instructions: the quick run 1,412.4 G to 1,408.4 G, `arithmetic/lexicographic.lus` 34.08 G to 34.03 G | one list (`ValueForm`), `SettledHead` an alias of it, the forwarders gone; `Value` still an open enum |
| `Value` is closed (`base.md`, move 5) | 5 | every mention of a variant of `Value`, measured on `c22a7e246`: 485 lines in values, 598 in conversion, and 453 in 65 files of the 11 crates above (typing 130, count 86, search 59, tokens 43, layout 41, writer 33, rules 32, checker 19, asking 8, report 1, state 1); most of those above build a value, 13 read one unlisted | `Value` is a struct whose field is private to `luminus_values`; rustc refuses a raw read above conversion |
| A view of one form is an `if let` (`base.md`, move 6) | 5 | 97 lists of every variant that pick one | no such list |
| Four copies are one function each (`copies.md`, 2, 3, 7, 8) | 5 | Done: each has one implementation. The meaning of an escape, 2 to 1: `Refusal: From<Escape>` beside `Escape`, read by the writer (4 sites) and by `Stop: From<Escape>` (`Stops for Escape` and 4 sites). The reader of a goal's head, 2 to 1: `goal_head`, generic over the holder and given how it lends `Converting`, read by `Converting::goal_head` (3 sites) and `HoldsChecker::read_goal_head` (8). Taking up what woke since a mark, 3 to 1: `unknowns::drain_since`, generic over the holder, each crate giving its step-taker, which says what it did (`TakenUp`); read by the askers, the stages and the walk. What enters a constant standing, 2 to 1, and a third reader found (`Paths::computes`, which read only `EnterConstant`): the engine keeps the standing's type and what it computes (`Computing`), read by `Compiled` and `Closed`; `constant_whole` reads the event for the value, its place and `Content`, a difference written at both places. Code lines 180 removed, 148 added; comments 40 more. Wider: `goal_head` `pub` and re-exported (the checker calls it), `drain_since` and `TakenUp` `pub` (three crates call them), and two `From` impls; the tidy's `handed_code` 5 to 6, for `goal_head`, marked. Narrower: the checker's `escaped` gone, `goal_reading`, `goal_read`, `GoalReading`, `GoalRead` `pub(crate)`, the re-exports `GoalRead` and `Given` gone, `next_ready` and `holds_woken` private; the tidy's marks of the waits 2 fewer. Instructions: the quick run 1,409.9 G to 1,409.6 G | each has one implementation |
| A role's former applied is asked in one place (`copies.md`, 5) | 5 | Done: 0 comparisons by hand of a role's member outside `roles.rs` (9 before: `Valid`, `Kept`, `Full` and `Array` in the propositions, `Empty` in equality, `natural` in unification, a trait's field in the tokens, `Content` in the walk, and the operations of numbers in the state). `Played::is` is private to `roles.rs`, so the compiler refuses the next one. A reader of a former's role asks `played_call` at the weak head (`library::former_call`), and one that read a member asks `plays`. The owner now also reads a stuck call of a member with no body (`natural` at an unknown), which only unification's copy read. 0 verdicts changed: every role the copies read is a declared former or that external, where the two readings agree. Instructions: the quick run 1,409.7 G to 1,413.1 G | none by hand; after the search is four crates |
| The names of the crates | 4 | renames only | last |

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
| `pub` items no other crate names | 763 | 82 |
| Files over 1,500 lines | 35 | 16 |
| Functions that only forward between layers | 375 | 0 in the rules |
| Closures that only split a borrow | 484 | 0 |
| Functions that take the whole view of typing, of the writer | 675, 117 before 3a | 661, 106 |
| Items in a knot | 638 | 418 |
| Modules in a cycle | 265 | 343 |

The modules in a cycle went up with the files split in step 2. They come
down with steps 3 and 4.

## Where the designs are

`scratchpad/structure/designs/`: `contexts.md` and `verify-contexts.md`
(the parts and the views), `close-attempts.md`, `checker.md`, `base.md`,
`conversion.md`. Where the code or the text of the language says
otherwise, it wins. What each port left open is in `failing.md`, in "The
layers of the rules, after the ports to parts and views" and "The marks
of an attempt that are still written by hand".
