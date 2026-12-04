# Failing programs

What fails at `59f8ec609`, by cause, with groups 3, 4 and 17 closed since.
Git keeps what was closed.

The net of programs says `734 programs, 44 failed`. Each of the 44 was run
with `cargo test -p luminus_cli --test programs -- net=programs PATH`,
which prints what its marks expect against what the compiler says, and
with `compiler/target/debug/luminus check --root std=library PATH`. The
causes come from reading the code named, a few minutes each. "Read" means
the function was read and the claim follows from it. "Probed" means a
small program was run to narrow it. "Not read" means only the error is
known.

A group is what one session can fix whole. "Opens" counts the programs
that pass once the group is fixed, with no other group. The order to
build them is in `remaining.md`.

## 2. Captures

Kind: a rule built with a defect. proofs.md, `Objective`: "an erased
field of a record in scope is one".

Closed on `build/captures`: the congruence of a call, the shortcut
`types` that dropped a capture in an erased position, and what the
checker solved inside a lambda, now read where its hole stood. One cause
remains: the facts a capture is judged by are the locals whose type is a
fact, not the erased fields of a record in scope
(`luminus_conversion/src/judgment.rs`, `facts_among`, read). The form
decided for it is in `remaining.md`.

| Program | Marks | Compiler |
|---|---|---|
| `judgments/objective_in_a_field.lus` | accepted | LUS4028 at 16 |

## 3, 4 and 17. Closed

Groups 3, a name standing unapplied, and 4, the environment of a lambda
its result needs, are closed on `build/function-values`, and so is 17, a
default branch that names a field of a call's result, which the meetings
of group 3's program found (`matching/default_names_a_field_of_a_call.lus`):
`operators/unapplied_with_a_linear_state.lus` and
`concurrency/content_found_by_fill.lus` pass. What the three files that
waited on them say now, checked as the net checks them:

- `examples/flag.lus`: 74 and 156 are gone; LUS4019 at 161, which they
  hid (group 16).
- `examples/arc_shared.lus`: 79 is gone. 40 passes (groups 9 to 11
  below); 61 is gone (group 7); `arc.lus` 948.
- `library/arc.lus`: 667 is gone; the rest as group 16 says.

`luminus check` checks no file as a build, so there `main` is given no
`Mask`, and `flag.lus` 155 and `arc_shared.lus` 61 say LUS4018 for a
token of a type not known: what the net says is the build's.

## 5. What a run reports

Closed on `build/what-a-run-reports`: a statement whose value fails
stands for what follows as a value of the type it declares
(`luminus_checker/src/statements.rs`, `failed`; `luminus_checker_state`,
`failing`), what rests on a part that failed is not said
(`unknowns.rs`, `a_part_failed`), the faults the count logged in a
statement are said where it fails, and a `linear` mark refused at an
argument holds it as its type does. `errors_apart.lus`,
`local_with_an_address.lus` and, with decision A, `class_errors.lus`
pass.

Two causes remain.

**What reads the value of a definition that failed.** Kind: a rule not
built. errors.md, What a run reports: "What needs more of a part that
failed than the type it declares, its value [...], rests on it and is not
checked." A failed definition is written as an `external`
(`luminus_terms/src/builder.rs`, `assume`), which nothing tells from a
declaration, so a comparison that reads its call answers apart (read).
`examples/table.lus` 43, 48 and 60 say LUS2029 and LUS4005 after the
fault at 38; `uses: Equal(bad(w = w), 1) = .Reflexivity` over a `bad`
that failed says LUS2001 (probed). Decided: a declaration of its own for
a definition that failed, holding the evidence that an error was said,
which conversion reads as a part that waits and is never said. What it
needs beside the 31 matches on `Declaration` (21 files): conversion
waits only on an open entry of the check (`Refusal::Stuck`), and a member
failed in another block has none, so each check would make one entry for
each failed member it reads, never solved, and the reading of a neutral
headed by it would count it as met, so that `different_after` answers
blocked; the evidence would be made by the rules' `ErrorsSaid` where an
error was noted. Not built: more than a day. The owner decided it is
not built now: no failing program rests on it alone, and this write-up
stays as the starting point.

**A search on another path than the part that failed.** Kind: a rule
built coarse. The question of what rests on a failure
(`luminus_checker_state`, `unknowns.rs`, `a_part_failed`) reads the
errors said in the statement, not the path each stood on, so a search
that fails on a path the failure was not on is not said.
`loops/address_and_part.lus`, `started`: LUS4008 at 63, on the path that
goes on, is not said beside the one at 62, on the path that leaves. By
path would need each error said to keep the refinement in force where it
was said, and the question to ask whether that refinement is in force
where the search stands (`Converting::in_force`); an error said keeps
only its place now.

## 6. A log whose join takes apart what was added

The three programs of traces taken off a log pass on `build/traces`
(`trace_at_an_exit`, `trace_after_a_call`, `server_after_calls`). What
remains is a log whose join takes apart what the turns added, at a
loop's exit.

- `loops/log_of_its_own_in_a_loop.lus`: a `Tally` whose monoid is the
  program's own, `add` on counts, recursing on its right side. At the
  loop's exit the count is `join(count, o)`, `o` the part the exits
  open, and `add(count, o)` unfolds at the variable `o`, as syntax.md,
  When a definition unfolds, says it does: the index the taking off reads
  is the `match` on `o`, no join, so it says LUS2001, "a log only grows"
  (`luminus_checker_asking`, `log_entries.rs`, `layer`, which reads a
  join, the start, or constructors over it; probed). A list monoid keeps
  the call there, and the same monoid at a `match`'s ends passes
  (`loops/log_of_its_own.lus`). Not caused by this branch: the same with
  its change to evaluation taken out. A fix reads the body of a join
  stuck on its entries as that join: the value a stuck `match` takes
  apart, a question of values that does not exist (`AsItStands`), and
  `join(start, e)` compared with the index.
- Probed, no program: a turn that ticks and then calls `spend`, whose
  count is `add(count, _)` with the field of its result, says LUS2001 at
  the call. `add(a, s)` with `s` that field is held where the token's
  type was evaluated and unfolded where the taking off makes it again
  (`as_join`), since the binding of the result opens to a projection of
  a call of an `external`, no piece of a variable. One term, two values
  by when and where it was evaluated: the class of the defect fixed for
  an unknown (`luminus_values`, `evaluate.rs`, `waits_by_its_list`).

| Program | Marks | Compiler |
|---|---|---|
| `loops/log_of_its_own_in_a_loop.lus` | accepted | LUS2001 at 48 |

`library/system.lus` 1675, 1713 (kept out) were read as this group's
before; not run again.

## 7. Closed

Closed on `build/keys-and-copies`. The walk of a copy (`copies.rs`,
`copy_call`) asked every binder of a constructor for a key's argument,
its former's parameters too, which the rule of the call gives where
nothing runs (syntax.md, Application, Constructors: "The parameters of its
`type` come from that type"). So `.Some` in a copy of `array_list.new`
computed `Option`'s `T`, `ArrayList(..., instance = instance)`, and found
it stuck at `instance`, no key. Which argument of a call the checker
computes is now one reading (`luminus_conversion`, `checked.rs`,
`computed_argument` and `constructor_parameters`), which the rule, the
copy demanded, the cycles of instance binders and the walk of a copy ask.
`constants/key_copy_of_a_library_call.lus` and `examples/heap.lus` pass;
`arc_shared.lus` 61 is gone.

## 9, 10 and 11. Closed

Closed on `build/memory-forms`, each by its own commit:

- 9, a local with an address of a type not `free`: the write of the
  value into the cell wrote it back by a reader that counts nothing
  (`cells.rs`, `made`), so a value used once was never used (LUS4001).
  It is now an operand of `write`, counted there.
- 10, an index through a field whose type names a field before it: a
  step at a cell asked whether the cell holds an address of the cell's
  type, a some-type, and not of the value it packs (`places.rs`,
  `taken`).
- 11, `[.Uninitialized; n]` where code runs: written into a cell, or
  bound to a local, it is a start with nothing to store: the cell asked
  whole and emptied and left so, the count read as where nothing runs
  (`starts.rs`, `emptied`; `arrays.rs`, `repeated_cells`).

`examples/arc_shared.lus` 40 was a cause of its own, not group 9: an
address of a some-type passed where `Pointer(Arc(value))` is asked,
`value` left open, which only the content of the access fixes
(syntax.md, Some value of a type: "the address is also a `Pointer` of
the full type at the parameters `value` packs"). Closed in its own
commit (`luminus_checker_tokens`, `checked.rs`, `packed_values`).

What the files named there say now:

- `examples/arc_shared.lus`: 40 passes. LUS4001 at 41,
  `arc.drop(arc = handle)`: "`_.state` is used once, and a path ends
  without using it", which the error at 40 hid; not read. 61 is gone
  (group 7); `arc.lus` 723 and 1253 stay (group 16).
- `library/array_list.lus`: 160, 431 and 599 no longer say LUS2011.
  - 160, `get`: LUS4005. The cell read is in `append(contents(items),
    [.Uninitialized; ...])` below the length of `items`, and the rule
    `append_keeps_left_contents`, whose condition is `i <
    length(left)`, is not applied. Probed: `Full(content_at(contents(items),
    natural(index)))` is decided under `natural(index) < 2` and
    `length(items) == 2`, and `Full(content_at(append(contents(items),
    [.Uninitialized; 2]), natural(index)))` under the same is LUS4005,
    with `natural(index) < length(contents(items))` in scope too.
    proofs.md, Contents, accepts it. Not group 12's: read in "8, 12 and
    13. Closed" below.
  - 431 and 599, the write `mutable vector.buffer[i] = value;` passes;
    each body then says LUS4018 at its end (430, 597), where the access
    to the `ArrayList` is asked back. Probed: a record of a buffer, its
    cells and the access to them, at a closed length, says the same
    after `mutable at.buffer[index] = 5;` and `(access = _)` asked at
    `Access(at, _)`, so it is not the dependent field. The text takes the
    second mend there (decision 25): group 18.
  - Then LUS4018 at 484 and LUS2001 at 671, as before, and the fault
    LUS9003 at 797.

## 8, 12 and 13. Closed

Closed on `build/decided-holes`, each by its own commit:

- 8, a fact of a branch in a lambda's hole: not the lambda. The proof
  `.Yes` gives of `i <= j` is typed `order_of_natural.LessOrEqual(i,
  j)`, and a step of that call read the cell of its function, the
  field, which holds its weak head: the body of `NaturalLessOrEqual`, a
  `match` stuck on `i`. So the reading by the head never met the call
  of the member stated `LessOrEqual`, and decided arithmetic read no
  fact from it, in a lambda or not. A call whose function is taken out
  of a value now steps that function one step and calls it
  (`luminus_conversion`, `convert.rs`, `called_with_its_function_stepped`),
  as Lean's `unfoldProjInst?` leaves the constant a projection gives
  unopened.
- 12, a rule of a goal with conditions: a condition is a part of the
  goal, asked of the driver, and the driver took no hypothesis whose
  type is the goal where the head has no decider; a hole of the
  statement had it from the stage of a proposition left out. A goal no
  procedure takes, looked for in scope, is now a hypothesis of its type
  where one is (`deciders.rs`, `asked`), through the one function the
  deciders of `Filled`, `FilledCells` and `Bounded` asked first, each
  its own copy (`Goal::hypothesis_of`). Not before the procedures:
  arithmetic and the closure read every hypothesis themselves, and the
  step asked of every goal compared `power_of_two(64 + x) == k` with
  `1 <= k` by conversion, which read the numbers of the row 2^64 deep
  (`arithmetic/shared_terms.lus`, LUS9002). And the rules' tree read a
  goal not forced yet, as a binding's type, as no call
  (`luminus_conversion`, `computation.rs`, `conditional_matches`).
- 13, decided equality at a proposition: the closure's reading gave a
  constructor of a proposition its type and number, so the closure took
  two of them apart and told two apart, and wrote `match same { }` and
  `same.n`, which the rows of `Equal` refuse: there `Equal` is `Unit`.
  The rules now say how two values of a type are one as the rows read
  it, all one at a proposition (`luminus_conversion`, `values_of.rs`,
  `values_at`), and the reading builds a constructor of the closure from
  that answer alone, the quotient's among them; a goal whose sides are
  two proofs of one proposition is `.Reflexivity`. proofs.md,
  Contradiction and Constructors, now say "of a type that is no
  proposition".
  `equality/decided_errors.lus` 33 marks LUS3001: its goal `Equal(a, b)`
  is at `Natural`, a goal of decided arithmetic, whose error is the
  counterexample (proofs.md, Decided arithmetic, Goals and Outcomes),
  as `propositions/proof_at_the_top_level.lus` 7 marks it.

What the files named there say now:

- `library/memory.lus`: passes (group 8).
- `library/array_list.lus` 160: LUS4005 still, a cause of its own, not
  group 12's. Probed: under `length(items) == 2` and `i < 2`, the goal
  `Equal(content_at(append(contents(items), [.Uninitialized; 2]), i),
  content_at(contents(items), i))` is decided (the closure applies
  `append_keeps_left_contents`), and `Full` of the same content is
  LUS4005. `Full`'s decider reads its content as written
  (`contents.rs`, `full`, `initialized_value`) and asks no rule with a
  condition; proofs.md, Contents: "the checker brings each cell read off
  a list of contents ... to a constructor where it can", those with a
  condition among them. Needed: the content of a `Full` goal not written
  `.Initialized` asked of the closure, which holds the rules with a
  condition, for a constructor in its class. Not built.
- `examples/table.lus` 38: LUS4005 still, a cause of its own, not
  group 12's. Probed: `FilledCells(update(update(items, i,
  .Uninitialized), i, .Initialized(bit)))` under `all: Filled(items)` is
  decided; with the first index `truncated_difference(i + 0, 0)`, as the
  cut of the cell writes it, it is LUS4005.
  `update_of_update_at_one_index_computes` has no condition, so only
  conversion applies it, and the two indices are one by arithmetic
  alone: conversion reads `truncated_difference(i + 0, 0)` as an atom.
  Needed: the index the cut writes as the number it is, or the rule
  matched modulo what the arithmetic proves, as the rules with a
  condition are. Not built.

## 14. Closed

Closed on `build/keys-and-copies`. A `match` written where a type is
written was inferred: its motive an unknown its first branch fixed, so a
branch of a sort of another class was LUS2019. It is now checked against
some sort of any class (`luminus_checker`, `expression.rs`, `type_form`),
as theory.md, The class, says: "Where a sort is expected, a `match` is
checked branch by branch against it". `inductive/self_under_a_stuck_match.lus`
passes, and `usage/stuck_match_written.lus` is added. It rests on no
decision: `Bad` puts `Self` in the scrutinee, which Under a `match` that
does not reduce refuses (LUS5004), and decision 10 is about an argument of
a former of the cycle.

## 15. Closed

Closed on `build/instance-declared-ahead`, by decision B. The blocks of a
file were found by the names a statement mentions alone, and an
instance enters the table of the file once its whole block is added, so
`used_early`, which names neither the instance nor its declaration, was
a block of its own checked before it (LUS2002). A declaration ahead that
a table reads, an instance or a role, now opens a stretch to its
definition, one block with it (`luminus_names`, `blocks.rs`; tokens.md,
A stretch). `traits/declared_ahead.lus` passes; the cases of the rule and
its price in levels are added (`traits/declared_ahead_errors.lus`,
`levels/stretch.lus`, `modules/roles`). An `#[instance]` that did not fit
before a forward declaration faulted at its definition (LUS9003); it is
said at the attribute now (`modules/instances`).

## 16. The library and the examples, read to causes

Read on `build/library-and-examples` from `61587cd97`, where the
thirteen gave 37 errors: `arc_shared` 4, `binary_search` 1, `flag` 2,
`halves` 2, `lend` 1, `table` 4, `tagged` 1, `widths` 1, `arc` 8,
`array_list` 6, `chain` 1, `linked_list` 5, `logical` 1. Each cause
below is one defect; "small" is the shortest program that shows it.

**Closed.**

- A. The search's index of what a path used (`luminus_checker_state`,
  `path_index.rs`) read a use in a branch no value reaches as a use on
  the path after the `match`, where the count joins no such branch.
  `widths.lus` 167. Program: `tokens/used_where_no_value_reaches.lus`.
- E1. A binding by a pattern whose value's type holds a proof a
  hypothesis answers once an unknown of its type is fixed, that unknown
  fixed by an equation of one function as a last step: pressed where
  the binding ends, the proof was pressed alone and stayed open
  (LUS2002); and in its `match`, a walk the end of the definition woke
  was taken up after its last round, so what it made was never asked.
  `halves.lus` 81, 109. Program:
  `matching/binding_reads_a_proof_its_statement_answers.lus`.
- K. Which mend is taken was tried, the first, and a `tracked` field
  was answered only by the token the shell names: after a write
  through a field, LUS4018. It is now read, as memory.md, The mend, says
  since decision 25: a field holds what the shell's content has where
  its token is the named one or, of a type of one value, of the type it
  had; otherwise the second mend takes the token in scope of the field's
  type, which fixes the erased fields before it. `array_list.lus` 430,
  597 say K2 now. Program: `memory/mend_after_a_write_through_a_field.lus`.
- C. `p as n` on a value used once counted the `match` and the name as
  two uses. memory.md, Records: in the branch `.C` of a `match` on `v`,
  `v` is `.C(...)`, and "`v` alone uses every field". The count read a
  path through a refined local through its field, and now reads the
  local used whole so too, where a `match` in work took it apart: one
  use of each field in the program (`luminus_count`, `replay.rs`,
  `refined_fields`). So the name `as` gives, the scrutinee written in
  the branch and the reduction of `as` say one thing. `arc.lus` 757,
  762. Program: `matching/as_names_a_value_used_once.lus`.
- L1. A binder declared `tracked` that a call leaves out, whose type
  waits on binders the same call leaves out (`before_last: tracked
  List(Entry(A, instance))` in `self(last)` of `add_last`, `nodes` in
  `no_items()`), was made a binder and not a request, since its class
  waited; no stage searched it, and the hypothesis stage filled it with
  the list the `match` had taken apart. It is a request from the start
  (syntax.md, What is left out: "A token, a binder declared `tracked`, is
  found by the search ... alone"), and the stage of the search waits only
  where the head of its type is not known (`token_requests::head_waits`,
  which the role and the stage read), its open arguments found by
  unifying the request with the candidate (tokens.md, The search).
  `linked_list.lus` 236, 420, 492, and 608 and 691 (L2): there three and
  two lists answered the field `nodes` because the hypothesis stage had
  given the calls of `add_last` before it the wrong lists, so a list a
  call should have taken was still held. With L1 each request for a list
  in the file has one candidate. Program:
  `tokens/tracked_binder_with_open_arguments.lus`.
- J2. A cut by field gave a field as a token only where its class was
  known `tracked` (`luminus_typing`, `cells.rs`, `cut_pieces`), while
  every binder is held by its class with a type whose class only its
  sort bounds counted at that bound (`Converting::held`). So the field
  `allocation: A.Owned(instance, buffer, 1)`, `tracked` by the sort of
  `A.Owned`, stayed in the shell, and `A.resize` found no token
  (LUS4018). The cut reads the class through `held`. `array_list.lus`
  484. Program: `memory/cut_of_a_field_tracked_by_its_sort.lus`.
- B. A request whose whole type is a binder the same call leaves open,
  `give: Give` of `trade.use`, was searched by that variable as a head
  (LUS4018). `lend.lus` 39; the file now says the four errors of
  `array_list.lus` its `main` reaches. Program:
  `tokens/open_arguments.lus`, `type_left_open`.

**Open, each with its small program.**

- D. The rule of a decided hole types its closed goal where no local is
  in hand. A local with a value is written into the goal as its value
  (`luminus_writer`, `writes.rs`, `closed_decided`), and the value of
  `_` of `number + 1` holds the decided proof that the sum fits,
  applied to `held_bounded(at)`. Inside the goal `at` is a binder, and
  `held_in_hand` refuses it (NotInHand). memory.md, Arrays: "a local of
  a hole, as it was at the site" is in hand. `tagged.lus` 41. Small:
  `number = memory.address(at); untagged: natural_total_remainder(number,
  2) == 0 = _; memory.with_address(at, a = number + 1)`. A mechanism,
  asked of the owner (below).
- E2. `halves.lus` 104, which E1 hid: LUS4020 at the end of the branch
  `.Error(reason = (back, same = same))` of `threads.spawn`: two
  tokens, `_` and `_.0`, answer what crosses the meeting. With no call
  left in the branch it stays. Not read to the code.
  Where it is said: `luminus_checker_tokens`, `errors.rs`, `several`,
  called from `request.rs` (217, 251), `address.rs` (195) and `lib.rs`
  (896); which of the four is not read.
- F. A name of an operation standing unapplied in a written type,
  `Sorted(Less, [...])`, waits on `T` (`expression.rs`, `unapplied`).
  Where a later call fixes `T` through an instance binder
  (`order: constant Order(T) = _`, `sorted: Sorted(order.Less, items)`),
  an unknown is left at the end of the definition: one the writer made
  while it wrote a solution (`unify::solved_with`, `solve_to`), with the
  role `Made`, which stands for `order` there and is met as
  `?.0 := ghost function (u64, u64) { _ < _ }`, the field `Less` of it
  against the function the step of `Less` wrote. No stage takes a `Made`
  unknown, where the table would answer the instance binder. A later
  plain binding at `T = u64` passes. `binary_search.lus` 160. Small:
  `in_order: Sorted(Less, [3]) = .One; xs: List(u64) = [3];
  take(items = xs, sorted = in_order)` with `take` as above. Which pair
  made the unknown is not read.
- G. A request at a call of a loop waits on `gate`, the type of the
  binder of the loop's opened parts (`loops.rs`, `signature`), which
  only the decision over every path of the body fixes; the call presses
  it where its path meets (`loop_heads.rs`, `path`, `meetings::pressed`),
  LUS2002. In `drain`, the request is `nodes: Holds(A, instance, head,
  .Prepend(_, rest))` of the `Stack` built for `pop`, a claim whose
  candidate `whole` is compared with it by an argument that reads a
  part of the head, a field of the opened binder, whose type is `gate`.
  `chain.lus` 162. A mechanism of the head: what a part reads before the
  paths are decided. Not built.
- H. `.Reflexivity` on `Equal(keys.at(key), at)`, of `equal_positive`, in
  the lambda given to `maps_with_same_entries_are_equal`, whose binder is
  `at`: the term's type reads `keys.at(key)` and the type expected still
  reads `at` (`map_find` is `find`, so nothing else differs), as if the
  refinement of the branch were not in force where the two are
  compared. `logical.lus` 2162. Not reduced: the same refinement passes
  in small programs of each part (a variable against a call through a
  field of a record, `equal_positive` as the decision, a lambda whose
  type expected holds the callee's binders left out), so what differs
  is in the term `transitivity(...)` or its lemmas; 37 s a run.
- I. `table.lus` 38, and 43, 48, 60 resting on it. The hole
  `FilledCells(update(update(items, truncated_difference(i + 0, 0),
  .Uninitialized), i, .Initialized(bit)))` under `Filled(items)` fails with a
  bare LUS2001; with the index written `i` twice it is decided. Read: the
  decider's cells come from conversion's weak head, which asks the rule
  `update_of_update_at_one_index_computes` (`luminus_conversion`,
  `weak_head.rs`, `read_on_the_way`), so the decider needs no reader of its
  own once the rule reads the call. It does not: the tree binds `i` at the
  inner index, `truncated_difference(i + 0, 0)`, and `calls_one` compares
  the outer `i` with it, and conversion answers apart. Conversion never
  equates the two: the program that seemed to show it (`P(i)` against
  `P(truncated_difference(i + 0, 0))`) is accepted by a cast along a decided
  equation (`proof_casts.rs`), not by conversion. Why: one step of
  `truncated_difference(i + 0, 0)` (`stepped`, `opened_value`) gives the
  `match` of `natural_sum` on `i`, since the body returns `a` and the
  machine runs `i + 0` to its weak head. So `i + 0`, the value the linear
  reading reads, is never on the way, and `i` against a `match` on `i` is
  apart. The text accepts the pair: `truncated_difference(i + 0, 0)`
  computes to `i + 0`, and theory.md, Arithmetic: "Two values of one number
  system ... convert where they are one linear form". The fix is a
  mechanism of the machine, which this group does not build: a step that
  meets a call of an operation the reading reads gives that call, so
  conversion reads it as a number before it opens it, as it does a number
  written so (`convert.rs`, the turn, "A number is read before it is
  opened"). Once it does, the rule reads the call in the weak head and the
  decider sees `update(items, i, .Initialized(bit))`. The proof by cases the
  rules refuse is a second defect only if it is still reached then. Small
  (5 lines): the hole above, `items: Array(u64, 8)`, `all: Filled(items)`,
  `small: i < 8`.
- J. `array_list.lus` 160: as "8, 12 and 13. Closed" says, not read
  again.
- K2. `array_list.lus` 430, 597, which K hid: the cell holds a
  some-type, `ArrayList` with its `items` packed, and the second mend
  takes the packed `items` from the shell's content
  (`luminus_checker_tokens`, `pieces.rs`, `record_of_cell`), so the
  token found in the field `access` is compared with the old content:
  LUS3002 at 430, LUS2001 at 597. memory.md, The mend: "The erased
  fields a mend leaves open are found from what the statement asks of
  the record". Read further: at the end of `set` the mend is asked with
  a content that is an unknown, `_ : Content((items: ghost List(T),
  self: ArrayList(items)))`, tied to `after: ArrayList(set_nth(held.items,
  index, value))` only by a comparison made after the request. So
  nothing the statement asks is known where the mend runs; leaving
  `items` open does not help, since the token's content
  (`update(update(...))`) cannot fix `contents(?items)` by unification,
  and only decided equality, with `update_inside_items_sets_element`,
  shows the two the same once `items` is fixed. Needed: the mend as a
  request that waits where its part cannot be compared yet (tokens.md,
  A request that waits), taken up once the statement's comparison fixes
  the content. A mechanism, not built. The token's content also holds
  the cut's `update` at `truncated_difference(natural(index) + 0, 0)`,
  so the decision needs I too. Small: a `Vec(items)` record behind
  `Pointer(Vec)`, written through `mutable vector.buffer[index] =
  value;`, asked at `Access(vector, after)` with `after: ghost
  Vec(set_nth(held.items, index, value)) = _`.
  Where to start: the mend asks the content in `luminus_checker_tokens`,
  `mend.rs`, and `pieces.rs`, `record_of_cell`, takes the packed
  parameters from the shell's content. The asked content is a bare
  unknown there, so `check.waits_on(content)` gives it, and the step
  would pass `Stop::Waits` on it up to the existing keeper (tokens.md, "A
  request that mentions an unknown that is no open argument of its call
  waits for the end of its statement"). Not tried.
- L3. `linked_list.lus` 597 and 678, which L1 uncovered (`add_last`
  stands now, so the `cast` that reads its proofs is checked): LUS2029,
  "a `constant` is stuck ... at `instance`, a variable that is no key",
  at `relinked = cast(Family = function (list) { Chained(list, ...) },
  ...)` in `push_back` and `pop_back`, `Chained` leaving out the key `A`
  and `instance`. Not the lambda's inference: with `A` and `instance`
  written there it says the same, and a small `cast` over a key in a
  function that runs passes. Not read further.
- J3. `array_list.lus` 108 and 160, which J2 uncovered, and 492 behind
  484: LUS4019, "the cell holds a token whose former has no instance of
  `Fractional`, so its record is cut at part 1 only". A read through a
  part, as `get` takes, cuts the `ArrayList` below part 1, and the field
  `allocation: A.Owned(instance, buffer, 1)` is now a token there, which
  must be scaled. tokens.md, The moves: "A field of a key record whose
  type is `Fractional` at a sibling field, as `fractional` of an
  `Allocator` at `A.Owned`, is the instance at that field". The search
  reads it (`moves.rs`, `instance_of`, `field_instance`); the rule does
  not: `part_position` (`luminus_typing`, `cells.rs`) takes only a
  declared former, and `Splits` of a projection holds only by a fact
  (`luminus_conversion`, `judgment.rs`, `waiting`). Needed: the rule's
  reading of a part through the key's sibling field, which the search
  then builds from. Not built.
  Begun, not pushed: the local branch `j3-field-instance-wip` (8f07adbd8,
  on this branch's tip, in the shared repository). The rule reads it:
  `luminus_typing`, `cells.rs`, `instances_at_field(function)`, the fields
  of `r` whose type past its binders is a former at one family headed by
  `r.f`; `part_position` takes a spine `r.f` through it (`token_call`),
  and `piece_stands` compares a scaled spine token by its head and
  arguments. The search asks the same function (`moves.rs`,
  `field_instance`), and `pieces.rs`, `token_type`, reads the arguments
  of a spine (`token_requests::headed`). With it `array_list.lus` 108
  passes; 160 says LUS4005 (a read of a cell not full) and 492 LUS2001
  (the content of `grow`'s access, `take(natural(bigger), ...)` against
  the `append` asked). Not run: the nets, and whether `judgment.rs`,
  `waiting`, should read `Splits` of a projection through the same
  function. Small (the LUS2022 at `read = _` is the program's own; at the
  base it also says LUS4019 at `vector.count`):
  `(Access, Allocator, Pointer, Part) = std.memory;`
  `Held = type (A: Allocator, instance: A.Instance, at: Pointer(u64)) {
  (count: u64, allocation: A.Owned(instance, at, 1) = _) };`
  `size = function (A: ghost Allocator = _, instance: A.Instance = _, at:
  Pointer(u64) = _, vector: Pointer(Held(A, instance, at)), held: ghost
  Held(A, instance, at) = _, part: Part = _, read: Access(vector, held,
  part = part) = _) -> (count: u64, read = _) { (count = vector.count) };`
- `arc.lus` 948 and `j2`: a call that leaves out `A` and asks a token
  of type `A.Owned(...)` says LUS2001 "a type is expected here", the
  message of 948. Not confirmed to be one cause.
  The `j2` program was in `/tmp` and is not kept; rebuild it from that
  sentence. Not read to the code: the binder `some: ghost { 0 <
  natural(guess) }` of the loop at 948 reads `guess`, a part of the loop's
  head, so `luminus_checker_asking`, `heads`, is a guess at where to
  start.
- `array_list.lus` 671 (`clear`) is K2: the mend packs the shell's
  `items` where `after: ArrayList(.Nil)` asks `.Nil`.
- `arc.lus` 948: a loop's binder whose type is written as a block,
  `some: ghost { 0 < natural(guess) }`, reading the variable `guess` the
  loop writes: LUS2001 "a type is expected". 1103, 1126: constructors
  in the result of the tracked lambda `step`, said erased where a value
  must exist. Not reduced.
- Not read in this round beyond the leads: `array_list.lus` 160 (J),
  797; `arc.lus` 413, 723, 1253; `flag.lus` 161, 162; `table.lus` 38 (I). `arc_shared.lus` says `arc.lus` 723, 948, 1253 and
  its own 41.
- `lend.lus` says the four errors of `array_list.lus` its `main`
  reaches. errors.md, What a run reports: "Of a file the run reaches
  only through a root, an error is reported where a definition of those
  files that failed rests on it", "the first error on each such path is
  reported once, at its own place, with a note at the definition that
  reached it". `main` rests on `grow`, `push`, `clear` and `lend`, which
  failed, so the four are what the text says. At the base only `main`'s
  own error was said: the run left out the errors a definition that also
  failed on its own rests on, which the same sentence asks. Not group 5,
  which is about what is checked past a failed value.

**D, decided: the `held` call lifted by the writer, not built.** The
decision: `closed_decided` writes a `held` call met inside a value it
writes into the goal as one more binder of the goal, of the call's
type, and gives the call itself as the argument at the site, where
`held_in_hand` checks it. Read against it: the builder writes a
variable by its index from the depth where the term is built, and a
mention of a binder not bound yet is refused (`luminus_terms`,
`TermBuilder::at`, "a variable is mentioned under its binder"). A `held`
call is met while the type of a later binder of the goal is written
(the hypothesis `_.same : Is(.Sum, _.sum, number, 1)` writes `_` as its
value, which holds it), so its binder would have to be bound before the
first node of that type is written, and binding it in the middle shifts
what is built. The hook therefore needs the `held` calls found before
each type is written: a walk of each value first, or each type written
twice. That is a second reading of every hypothesis, which the decision
rules out, so D is left. What would serve: the quote writing into a
term that can take a binder in front of what it built, as a locally
nameless builder would, which this builder is not.
The walk that makes `closed_over` (`luminus_checker_search`,
`decided.rs`, `read_locals`) never meets the call either: it asks of each
local of the scope whether a value names it (`names_any_through`), and
sees no node of the value, so listing `held` calls there is a new walk.


## 18. Closed

Closed on `build/library-and-examples` as group 16's K: the mend reads
which of the two it is, by the fields against the shell's content, and
a `tracked` field whose token is not the one the shell had there holds
the token in scope of its type. `memory/mend_after_a_write_through_a_field.lus`
passes.

## 19. The section a diagnostic names

Kind: a rule built with a defect. errors.md: "A section writes a code
only where its own rule asks the check that fails with it [...] a
comparison names the rule that asked it." Decision 20. Seven pairs of
`sections_have_refusals` are such a rule: each program below is refused
with the code its marks say, so the net passes it, but its diagnostic
names another section than the rule that asked the check.

| Pair | Program | Names now |
|---|---|---|
| syntax.md#definitions LUS2001 | `elaboration/declared_type_converts.lus`, `elaboration/forward_typed.lus` | theory.md#conversion-and-equality |
| syntax.md#blocks LUS2001 | `elaboration/rebound_local.lus` | theory.md#conversion-and-equality |
| theory.md#where-marks-are-written LUS2001 | `usage/kind_marks.lus` | theory.md#conversion-and-equality: the kind asked is compared as a mismatch, and `Wrong::Kind` (`blame.rs`), which names the section, is not reached |
| values.md#loop LUS2001 | `loops/type_changes.lus`, `loops/kept_where_read.lus` | proofs.md#equal-types |
| values.md#loop LUS2012 | `loops/break_with_no_value.lus` | syntax.md#blocks (`called.rs`, 697), where LUS2027 at a loop names values.md#loop (`paths.rs`, 449) |
| syntax.md#inductive-types LUS2018 | `inductive/free_type_used_once.lus` | theory.md#where-marks-are-written: the fault `MarkDoesNotFit` of a `free type` (`usage.rs`, `section`) |
| tokens.md#the-search-for-tokens LUS2002 | `tokens/answered_where_the_statement_ends.lus`, `two` | LUS9002 (`stack`, then `steps`) and LUS4019: the search joins the two allocations and answers the request with their sum, where the text answers by a token as it stands. The maker that names the section is built (`stages.rs`, `unanswered`) and no program reaches it |

The program `two` is the one that fails in the net.


Read on `build/decisions-built`, not built. The four LUS2001 pairs are
one cause: the blame of a refusal names Conversion and equality for every
`Wrong::Mismatch` (`luminus_checker_report`, `blame.rs`), whatever rule
asked the comparison, and the loop's two name Equal types, the decider of
the cast its comparison wrote (`luminus_checker_search`, `deciders.rs`).
The structure that serves all of them: the rule that asks a comparison
of its own names itself where it asks, and the blame reads it only for a
refusal at that part. A setting of the walk (`luminus_structures`,
`setting.rs`), the node and the section, put by the driver around the
one comparison: `declaration_converts` and the signature against the
declared type (`definition.rs`, `define_ahead`), the rebinding write
(`writes.rs`), the kind a mark asks (`functions.rs`), a written variable
at a call and a kept part (`loops.rs`, `loop_heads.rs`); a refusal
elsewhere in the part keeps its own section. Not a section held for the
whole walk of the part, which would name the definition for a mismatch
inside its body. LUS2012 at a loop is the maker of a block with no value
(`luminus_checker_tokens`, `called.rs`, 697), which names Blocks, where
LUS2027 at a loop names the loop (`luminus_checker`, `paths.rs`, 449): the
same setting, put by the jump. LUS2018 of a `free type` is the count's
`MarkDoesNotFit` (`usage.rs`, `section`), which knows no type statement:
a fault kind of its own for a mark of a `type` statement. The search's
LUS2002 (`two`): the request `Allocation(at, by, part = same(_))` is
answered by joining the two allocations and cutting the sum, where the
text answers by a token as it stands; the budget passed is in that move,
not read to the function.

## 20. A type argument that mentions a variable of the program

Kind: a rule built otherwise than the text. values.md, Keys: "The
argument of a `Type` binder or of a binder of a family of types is a
type, and a variable of the program it mentions is erased in it [...]
instances that differ only in them are one". Decision 23.

`pass(T = Box(u64, tag), x = b)`, `tag` a parameter of the caller, is
LUS2029, "stuck at `tag`, a variable that is no key": the argument is
asked closed as a key's is, the count's fault `Stuck`
(`luminus_checker_report`, `usage.rs`). Not read further to the rule that
asks it.

| Program | Marks | Compiler |
|---|---|---|
| `constants/type_argument_mentions_a_variable.lus` | accepted | LUS2029 at 13 and 18 |


Read on `build/decisions-built`, not built: a mechanism that does not
exist. The argument of a binder chosen at compile time stands in a
constant standing of the count (`luminus_typing`, `call.rs`, 1495;
`computed_argument`), whose end asks it closed (`luminus_count`,
`replay/closed.rs`, `stuck_at`): a variable of the program in it is
`Stuck`. To accept it three things change together, and none alone:

1. The closedness of an argument whose type is a sort or a family of
   types reads a variable of the program inside it as erased, not stuck.
2. The copy the call demands is at the value with each such variable
   abstracted, so that two calls that differ only in one demand one
   copy (`replay/compiled.rs`, `Demanded`; `luminus_rules`, `copies.rs`):
   a copy at `Box(u64, tag)` walks a body where `tag` is out of scope.
3. The copy asks the layout of each binder that runs at that value, and
   where the layout reads an abstracted variable it has none: LUS6002,
   with a program (`Array(u64, natural(n))` given for `T`).

Options: (a) abstract at the demand, a new variable of the copy per
variable of the program, read as a key the copy does not know, which the
layout leaves stuck (LUS6002 as a type stuck on an erased value); (b)
keep the call out of the copies and read the layout at the call, which
loses "one copy per instance". (a) is the text's.

## 21. Closed

A rule of a goal with no binders is proved by its lemma's call: the
writer gives a call of no value beside the callee itself
(`luminus_writer`, `applied.rs`, `called_on`), and the search applies a
lemma that is a function through it (`luminus_checker_search`,
`conditional.rs`, `applied`; `Rule::lemma_is_a_function`).
`computation/rule_of_no_binders.lus` passes.

## 22. An operator in tracked code

Kind: a rule built otherwise than the text. values.md, Where an operator
stands: "Erased, it is the call of the instance's operation in an erased
position, whose operands are erased there". Decisions 26 and 27.

In a tracked function, `x = a + 0` with `a: ghost u64`, and `a == b` at a
type whose table gives a `DecidableEquality` and no `Order`, say LUS4001
at each operand: "`a` is erased, and is used here where a value must
exist". The operator is written as the call of the instance's operation
and counted where it stands, as a call in tracked code, whose binders
held `free` are positions that run (theory.md, Counting), not as a call
in an erased position. Where the type has an `Order`, a comparison takes
its `ghost` decision, which reads no value of the operands, and passes
(`traits/comparisons_through_an_instance_where_nothing_runs.lus`); that
choice hides the cause and is not the text's, which takes the decision
the table gives. Not read to the function that writes the operator.

| Program | Marks | Compiler |
|---|---|---|
| `operators/erased_in_tracked_code.lus` | accepted | LUS4001 at 11, 26 (twice) |


Read on `build/decisions-built`, not built: a mechanism that does not
exist. The operator is written as the call of the instance's operation
(`luminus_checker`, `operators.rs`, `arithmetic`, `call_written`), and the
rule of a call holds an argument erased only where its callee is erased
or the position around is (`luminus_typing`, `call.rs`, `erased`): the
machine's operation runs, and tracked code is no erased position, so the
`ghost` operand is a value that must exist. What "computed" is: the call
of the operation standing in an erased position, as in a `ghost`
function, its result held `ghost`. Options: (a) a rule of the call that
the driver may ask to stand erased where `code_runs_here` is false and
the position is tracked, its arguments entered erased, its value a term
(the machine's operations are terms); (b) a statement in front, bound
`ghost`, whose value is the call, which the binding's rule already puts
in an erased position; the operator is its name. (b) uses forms that
exist; (a) is one bit of the rule of a call. The comparison of
`compared` is the same cause with the decision the table gives.

## 23. A function inside a value of no written type

Kind: a rule built with a defect (a wait not kept). values.md, What runs:
"Where a definition writes no type, that type is the one its value is
found at, and what in the function's body reads whether it is code waits
for it." Decision 28.

`found = { meeting = function () -> Fixed { one + one }; meeting() };` is
LUS2016 at the `+`, where `summed: Fixed = ...`, the same with its type
written, is accepted (`operators/beside_a_constant.lus`). The operator
asks whether the lambda's body is code while the type of `found` is an
unknown, and reads the unknown as "it may hold a function" in place of
waiting for it. Not read to the function.

| Program | Marks | Compiler |
|---|---|---|
| `operators/beside_a_constant_of_no_type.lus` | LUS2016 at 18 | LUS2016 at 14 too |


Read on `build/decisions-built`, not built. A definition whose type is
found from its value stands in a constant standing with no type
(`luminus_count`, `layer.rs`, `found_definition_begins`, `Beside::Found`),
so `code_waits` has no unknown to wait on and `code_runs_here` reads the
body as code. The wait needs an unknown for the type: the checker's
driver of a definition of no type makes it before the walk
(`luminus_checker`, `definition.rs`), the rules' bracket
(`luminus_typing`, `brackets.rs`, `found_definition`) puts it in the
standing, `Beside::Of(unknown)`, and the checker unifies it with the type
found after the walk, which wakes the operator's step (`steps.rs`,
`Step::Operate`, already kept). Every other reader of `code_runs_here`
reads an unknown type as now, the code that owes the most. Not built.

## 24. Closed

Decision 5 was made again: a constructor of no field is a value and no
case, and a type with one is data, not a goal (proofs.md, Disjunction).
Made the other way, every hole of an erased enumeration (`Width`,
`Sign`, `Kind`) was decided by its first constructor, and 113 programs
failed. `propositions/disjunction_of_any_case.lus` marks LUS2002 at the
case of no field and passes.

## The faults of the compiler, LUS9003

Thirteen programs faulted. Nine pass now, and two more fail for what
their row says, with no fault (`fix/faults-wait`). One still faults:
`array_list`.
Here what else each says.

| Program | Besides the fault |
|---|---|
| `examples/table.lus` | no fault now: LUS4005 at 38, the hole `filled: Filled(items)` of `fill()`, whose cells are `update(update(items, truncated_difference(natural(i) + 0, 0), .Uninitialized), natural(i), .Initialized(bit))`, the cut of the cell, then the write. proofs.md, `Filled`: "`update` of filled cells are filled", and `update_of_update_at_one_index_computes` keeps the last write; the decider proves neither here: read in "8, 12 and 13. Closed" above. Then LUS2029 at 43, LUS4005 at 48, 60, resting on it (group 5) |
| `library/arc.lus` | group 16 (its line of group 4, 667, is closed). No fault now. At 414 a binding by a pattern on `said: With(handles, out, q)`, whose `q` the call before, `weigh(count)`, left open. Its `handle: Handle(id, q) = _` is `logical.Token(counts, id, .(.Free, .Units(0, q)))`, answered by the search where the call is written (no LUS4018 there, and the stage of tokens at the end of the statement never sees it), from the enclosing `handle` of the same type at `q`; yet `q` stays open after it, so the request is answered without its open argument unified with the token's (tokens.md, The address: an argument a request leaves open "is found as any argument left open, from the candidates whose other arguments answer"). A request of the same shape whose former is a `type` of the program, not a `logical.Token`, is answered with its open argument fixed, so the cause is in how the search reads the part of a token of a resource algebra; not read further. A binding reads what its split reads where its statement ends (syntax.md, Unification), so it says LUS2002 for `q` at 413: the wrong message for a program the text accepts, since the search should fix `q` from the token it finds; it stands for this defect of the search |
| `library/array_list.lus` | group 16, and what groups 9 to 11 above say of it |
| `library/linked_list.lus` | group 16; no fault now |

## Kept out of every run

`KEPT_OUT` (`luminus_cli/tests/runner`) holds seven programs that pass a
budget of the default limits; the net leaves them out unless a filter
names one. Not run here. Each cause is the one written in `KEPT_OUT`.

| Program | Cause |
|---|---|
| `library/rounding.lus` | 2478 passes `space`: the cone of the facts of products, 1,069 bounds over 470 unknowns, finds a few equalities a round over a tableau made anew at each node |
| `examples/error.lus` | reaches `rounding.lus` |
| `library/system.lus` | 360 passes `steps`, not read |
| `library/stream.lus` | reaches `system.lus`; 312 passes `splits`, not read |
| `loops/server_read.lus` | reaches `system.lus` |
| `examples/floating.lus` | 180 passes `steps`: a constant's bits wait, and the functions computed on them fall to unary |
| `examples/lanes.lus` | 124 passes `splits`: a rule of a goal comes back to its goal, which cases split; 278 passes `steps`, not read |

`rounding.lus`, run once alone at `59f8ec609`, says LUS9002 at 2478 and a
fault at 3742, LUS9003, "the checker wrote a decided hole whose
certificate does not refute what it reads", the hole `clear:
sign_bit(precision, b) == 0 = _` of `quotient_top_zero`: that definition
stopped at 3737 before (LUS2024, the lambda read before its binder was
fixed), so the fault is reached now and was not before; not read. 3737
and 5057 say nothing. `system.lus` 1675 and 1713 were read as group 6
before.

## Refused where the text accepts, with no program yet

Run as written here, each at `8053e4ee6`.

- `decide(_)` whose `_` a later statement fixes, or the type expected
  of it (`c: Decision(Natural.Zero == .Zero) = decide(_);`): LUS2002 at
  the `_`, where syntax.md, Unification, accepts it. `P` is read where a
  type is written, and the type of a bare `_` is an unknown, so the walk
  keeps a `Step::Type` on that sort (`expression.rs`, `sort_waits`) and
  `decide` waits on its placeholder. The comparison that fixes `P`
  solves the placeholder, but the step waits on the sort, which nothing
  solves, and is not taken up. `operators/decide_fixed_later.lus` leaves
  `P` out of a call instead, whose sort is known.
- The row of an equality whose second field reads the first. theory.md,
  Equality: accepted, as `(sx, Unit.())` is. LUS2001: the row writes a cast
  with no proof (`luminus_conversion/src/equality.rs`, `fields_row`), which
  quote cannot write back (`luminus_typing/src/quote.rs`).

  ```
  Q = type { (x: Natural, small: x < 10) };
  q_hole = function (a: Q, b: Q, sx: a.x == b.x) -> a == b { (sx, _) };
  ```
