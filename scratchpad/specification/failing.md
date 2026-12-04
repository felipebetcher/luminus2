# Failing programs

What fails at `59f8ec609`, by cause, with groups 3, 4 and 17 closed since.
Git keeps what was closed.
The programs that fail now are the lines of `OWED`
(`luminus_cli/tests/runner`), each naming its group here, and the net
fails where another fails or one of them passes.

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
  below); 61 is gone (group 7); `arc.lus` 723 and 1253.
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
`uses: Equal(bad(w = w), 1) = .Reflexivity` over a `bad` that failed
says LUS2001 (probed). Decided: a declaration of its own for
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
- J4. `array_list.lus` 492, in `resize_to`: passes, with K2 below.
- E2. The end of a path asked what crosses one request at a time, in
  the order of the scope, and a token that answered one stayed a
  candidate of the next: the search where paths meet
  (`luminus_checker_tokens`, `answer`) kept no token aside, where a
  call's keeps those its other requests took (`chosen`). syntax.md,
  Where paths meet: "Each path is asked, at its end, for the tokens the
  others leave, as a call asks a found binder". `halves.lus` 104: on
  `.Error` the access to `right` answered its own request and then,
  with `back.3`, the request of the access the thread gives back, whose
  address had opened: LUS4020. One reader now gives the candidates of
  a request for a call and a meeting alike (`by_head`, through
  `HowAsked::candidate`), and an end asks as a call does: an outside
  token still unused and the requests that fix their address and part
  first (`part_fixed_at_address`), then the rest, each with every token
  answered before it aside (`meetings.rs`, `answered`). Program:
  `tokens/one_token_for_each_request_where_paths_meet.lus`.
- K. Which mend is taken was tried, the first, and a `tracked` field
  was answered only by the token the shell names: after a write
  through a field, LUS4018. It is now read, as memory.md, The mend, says
  since decision 25: a field holds what the shell's content has where
  its token is the named one or, of a type of one value, of the type it
  had; otherwise the second mend takes the token in scope of the field's
  type, which fixes the erased fields before it. `array_list.lus` 430
  and 597 pass, with K2 below. Program:
  `memory/mend_after_a_write_through_a_field.lus`.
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
- J3. A field of a key record that is `Fractional` at a sibling field,
  as `fractional` of an `Allocator` at `A.Owned`, is the instance at that
  field (tokens.md, The moves). The search read it and the rules did
  not, so a cut below part 1 of a record holding `A.Owned(...)` said
  LUS4019, and so did `Splits` of it. One reading now
  (`luminus_conversion`, `known.rs`, `instances_at_field`,
  `fractional_at_field`), which the cut (`luminus_typing`, `cells.rs`,
  `part_position`), `Splits` (`judgment.rs`, `waiting`) and the search
  (`moves.rs`, `field_instance`) read. `array_list.lus` 108. Program:
  `tokens/instance_at_a_field.lus`.
- I. A call the machine computes in binary gave an operand as opening
  gave it: `truncated_difference(i + 0, 0)` stepped to the `match` that
  `i + 0` waits as, so conversion never met the call `i + 0`, the number
  its reading reads, and said `i` and the call apart, where theory.md,
  Arithmetic, makes them one linear form. A difference whose answer is an
  operand is now built on what the call held, as the call again was
  (`luminus_values`, `numbers.rs`, `operate`, `as_held`), as the definition
  gives `a` as written. So the rule `update_of_update_at_one_index_computes`
  reads the update at `truncated_difference(i + 0, 0)` and at `i` as one
  index, and the decider of `FilledCells` sees `update(items, i,
  .Initialized(bit))`. `table.lus` passes. Program:
  `arithmetic/operand_read_as_a_number.lus`.
- B. A request whose whole type is a binder the same call leaves open,
  `give: Give` of `trade.use`, was searched by that variable as a head
  (LUS4018). `lend.lus` 39; the file now says the four errors of
  `array_list.lus` its `main` reaches. Program:
  `tokens/open_arguments.lus`, `type_left_open`.
- F. A name of an operation standing unapplied in a written type,
  `Sorted(Less, [...])`, waits on `T` (`expression.rs`, `unapplied`).
  Once a later call fixes `T`, the part is solved to the lambda that
  calls `Less`, whose binder `order` was left out inside it. Quote
  wrote that solution in the part's scope and pruned `order` to a new
  unknown there (`luminus_typing`, `quote.rs`, `restrict`), with the
  role `Made`, which no stage fills; so the table never gave the
  instance, and the unknown was open where the definition ended
  (LUS2002). The new unknown now has the role of the one it stands for
  (`MadeAs::Beside`, `luminus_checker_state`, `checker.rs`,
  `unknowns`), and the table fills it. `binary_search.lus` 160 passes.
  Program: `operators/unapplied_whose_type_a_later_call_fixes.lus`.
- N. A block under a mark where a type is written, `ghost { 0 < n }`:
  the reduced form keeps the block (`nodes.rs`, `grouped`), and
  `type_form` (`expression.rs`) inferred it, so its comparison decided
  and was no type (LUS2001 "a type is expected here"), at any binder,
  not only a loop's. A part with ends where a type is written is now
  checked against some sort, as a `match` was, and a mark inside a
  type reads its operand as any type written (`Marking::Holding`), so
  `Option(ghost { 0 < n })` is no LUS2018. `arc.lus` 948: what is left
  there was the default `= seeded`, which syntax.md, Application,
  Defaults, refuses: "`e` is checked once, at the declaration, against
  the binder's type under the binders before it", where `guess` is the
  loop's own; the line leaves it out, found at the entry. Program:
  `loops/invariant_written_as_a_block.lus`.
- P. A loop carried a token of a record whole after a field of it was
  taken (`arc.lus` 1004: the `Stake` of `Parts` taken by an `open`
  before `clone`'s loop came in twice and was joined, `mine + mine`). A
  loop is now handed the locals of what is held (`live_tokens` reads
  `live_held`, the meeting's reading), and at its entry each local
  holding a token at a field is opened into names in front of it, as a
  pattern takes it apart (`loops.rs`, `opened_at_entry`), so each field
  still held is carried whole and none spent; but a local the body reads
  by name, which is carried as it stands (R). The search's index read
  a name bound out of a record as spent only by uses since the binding;
  a use before it that read that field took what the pattern bound
  (`path_index.rs`, `spent`), which straight code showed two levels
  down. Programs: `loops/carries_what_is_held.lus`,
  `tokens/a_field_taken_before_its_record_is_opened.lus`.
- S. `array_list.lus` 516, in `resize_to`: LUS9003. `move_array` leaves
  out `cells: ghost Array(T, n)`, before `source`, the one entry that
  fixes `T`. Whether its type is a fact read the class of the type, and
  the class of `Array(T, n)` is that of `T`, so the question waited on
  `T` and nothing kept the wait. A fact is a value of a declared former
  of sort `ghost Type` (tokens.md, Facts), so the question now reads
  the class the former states (`luminus_conversion`, `equality.rs`,
  `is_fact`, `stated_class`), which no argument moves: it waits on
  nothing, as Lean's `isClass?` and Rocq's `is_class_type` read the head
  constant alone. An `Array` of a `ghost` type is no fact now either.
  Program: `tokens/a_binder_left_out_before_the_entry_that_fixes_its_type.lus`.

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
- E3. `halves.lus` 120, which E2 hid: LUS4008 at `mutable data[0] = 0`.
  It is M's cause (below). The state `(values = left)` of
  `threads.spawn` is checked at `S`, which only `run` fixes: it waits,
  is kept with a place, and the place's first name is a new value, `_`.
  So the access the thread gives back is `Access(_.values, ...)`, and
  `_.values` is not `left`. Read as the tuple it is, `R(state)` would be
  `Access(left, ...)`.
  A second defect stands beside it: a `match` begins its meeting before
  it walks its scrutinee (`expression.rs`, `Expression::Match`:
  `writes::writing_part` calls `meetings::begin`, which takes `depth`,
  the log starts and whether it begins unreached, and then `match_`
  walks the scrutinee). So what the scrutinee binds in front stands past
  `depth`, and `fixed` (`meetings.rs`, `inside`) opens every part that
  names it. syntax.md, `match`, The scrutinee: "The scrutinee is a
  statement of its own", so its locals are no path's; Lean's compiler
  binds a discriminant before the alternatives it joins (`ToLCNF.lean`,
  `visitCases`). Fixed on the branch `fix/scrutinee-stands-before-the-match`
  (`writing_part` takes what stands before the paths and walks it before
  `begin`), with the program below as
  `tokens/the_scrutinee_stands_before_the_paths.lus`. Not landed: with M
  fixed no program here would need it, and its program is M's shape; it
  lands with a program that shows it alone. On that branch the address
  crosses whole, and `halves.lus` stops at 120 still: the write cannot
  place `_.values`, M's opaque name, against `data`.
  Small, LUS4008 at `touch`:
  ```
  (Pointer, Access) = std.memory;
  Half = (values: Pointer(u64), item: ghost u64 = _, read: Access(values, item) = _);
  Summed = function (state: Half) -> Type { (read: Access(state.values, state.item)) };
  external Handle: function (R: Type) -> linear Type;
  external give: function (S: Type = _, R: function (state: ghost S) -> Type = _, state: S, run: function (state: S) -> R(state))
      -> (made: Result(Handle(R(state)), (back: S, same: back == state)));
  external taken: function (R: Type = _, handle: Handle(R)) -> (result: R);
  external sum_half: function (state: Half) -> Summed(state);
  external touch: function (at: Pointer(u64), v: ghost u64 = _, h: Access(at, v) = _) -> (h: Access(at, v));
  f = function (at: Pointer(u64), v: ghost u64, h: Access(at, v)) -> (w: ghost u64 = _, h: Access(at, w)) {
      match give(state = (values = at), run = sum_half).made {
          .Ok(value = handle) { taken(handle); }
          .Error(reason = (back, same = same)) { }
      };
      touch(at = at);
      (h = _)
  };
  ```
  Behind M in `halves.lus`, E4: with `R = Summed` written, so that the
  state is read as its tuple, it stops at 104, LUS4008 at the end of the
  `.Error` branch: `back.values` against `left`, where `same` says
  `back == (values = left, ...)`. Decided equality does not seem to take
  a field of both sides of an equation of records. Not read to the code.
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
- J. `array_list.lus` 160, in `get`, LUS4005: the decider of
  `Full(content)` (`luminus_checker_search`, `contents.rs`, `full`) is
  asked of the cell at `index` of the block, opened by
  `luminus_checker_tokens`, `address.rs`, `opened`, and its content is
  the element at `index` of `append(contents(held.items),
  [.Uninitialized; ...])`, which `initialized_value` does not read as
  `.Initialized(v)`, so it says `not_full`; `in_bounds` would place
  `index` inside `contents(held.items)`, and nothing reads it there.
  Not reduced.
- K2. `array_list.lus` 430 passes, with its program
  `memory/mend_at_what_the_statement_asks.lus`: at the end of `set` the
  result asks `Access(S, vector, .Initialized((items, after)))`, `S` the
  cell's some-type and `after` a binder the result leaves out, so it is
  searched at its call, and the mend builds the record at the `items` it
  fixes (memory.md, The mend: "The erased fields a mend leaves open are
  found from what the statement asks of the record"; `pieces.rs`,
  `record_in_cell`), packed at those. Three causes stood behind it: a
  proof left open named every binder given last (`given_last_in`), so
  the content of the field was read as open and its token taken
  uncompared; the proof the record owes of `length_ok` at the new
  `items` was left to the end of the statement, where syntax.md, A
  proposition left out, answers one whose type holds no unknown where it
  stands; and the search for the token of the field ran with no move, so
  a token proved the same by decided equality was not cast. A proof
  left open is not skipped by the decided procedures: at the write in
  `set`, `content_at(take(1, drop(...)), 0)` is proved `.Uninitialized`
  only once the proof of that cell's length is decided, so the closure
  (`equality.rs`, `closure`) and the arithmetic (`decided.rs`) wait on
  it, and must.
  492 (`resize_to`) and 597 (`push`) pass, with their program
  `memory/mend_read_through_a_cast_proved_by_fields.lus`. The search
  proved the token at `buffer_access` the same by decided equality and
  cast it in front (`address.rs`, `cast_in_front`), and decided equality
  writes its proof out, as the tuple of the equalities of the fields,
  which has no type of its own. A record read through the cast's local
  was written back with the tuple bare where the `ap` infers its proof
  (LUS2001). `cast_in_front` now plans its casts before it writes, binds
  each proof written out in front as a `ghost` name at its `Equal`
  (`proof_casts.rs`, `named_proofs`), then writes the cast's statement,
  whose `ap` reads the name; and the proof of `Form::Ap` is an
  `Inferable`. A cast written where it stands (`checked.rs`, `met`; a
  `match` on a proof, `luminus_checker`, `casts.rs`) may read what its
  statement binds, which a statement in front cannot hold, so its proof
  is bound with its type where the `ap` reads it (`cast_over`): a value
  that holds such a cast and is written back by quote is refused where
  it meets the tuple (`quote.rs`, `of_class`). No program shows one.
  Left:
  - 671 (`clear`): LUS3002. Where the content asked packs other
    parameters than the shell's, each `tracked` field is now asked as a
    request (`mend.rs`, `mended_at`; `pieces.rs`,
    `packs_other_parameters`), so the token at `buffer_access` is
    compared with the cells `.Nil` asks: `.Initialized(append(contents(
    .Nil), replicate(capacity - 0, .Uninitialized)))`, every cell empty
    spelled as its cells. The search forgets first only a content asked
    `.Uninitialized` whole (`moves.rs`, `content_taken`, `is_empty`), and
    has no question of whether a content spelled as cells asks each of
    them empty; with it, the token would be forgotten (`forgotten`) and
    spread to its cells (`sliced.rs`, `spread_whole`), then compared.
    Not built. Program: `memory/mend_asks_the_cells_empty.lus`.
- T. `array_list.lus` 520, in `resize_to`, branch `.Error`, which S
  hid: LUS2001 where the branch ends and the ArrayList is mended. It
  expects `Access(at_offset(fresh, 0), .Initialized(take(natural(
  capacity), append(contents(held.items), replicate(truncated_difference(
  natural(bigger), natural(held.self.0)), .Uninitialized)))))` and finds
  the token `move_array` gave, `Access(front, .Initialized(append(
  contents(held.items), replicate(truncated_difference(natural(
  held.self.1), natural(held.self.0)), .Uninitialized))))`. The lemmas
  in scope, `all_kept`, `regrouped` and `joined`, say the two contents
  are one. The same with `T = T` written at the call. Not read to the
  code.
- L3. `linked_list.lus` 597 and 678: closed with group 20, a type
  argument computed up to the variables it mentions. `linked_list.lus`
  passes.
- O. A call that leaves out `A` and asks a token of type
  `A.Owned(...)` says LUS2001 "a type is expected here". It is no block
  and no mark: the request's type is a field of an unknown record. It
  passes where the call writes `A = B`. Not read to the code. Small:

  ```
  (Pointer, Allocator) = std.memory;
  keep = function (A: ghost Allocator = _, instance: A.Instance = _, at: Pointer(u64), owned: A.Owned(instance, at, 1) = _) -> (owned: A.Owned(instance, at, 1)) { (owned = _) };
  use = function (B: ghost Allocator, i: B.Instance, at: Pointer(u64), owned: B.Owned(i, at, 1)) -> (owned: B.Owned(i, at, 1)) {
      keep(at)
  };
  ```

  Written `keep(at, owned = owned)`, it is LUS2002 "cannot infer `A`".
- R. A record opened into names before a loop whose body reads it
  whole: the loop is handed its names and the record too, by name, as a
  binder of its type, so the entry gives a token twice (LUS4018). The
  body would read the record as the constructor of the loop's binders
  for its names, which nothing writes (`handed_locals` hands a local
  whose type names one handed, not one whose value does). The entry of
  P opens no local the body names, for this. Small, with `Half` and
  `sum_of` of `matching/binding_reads_a_proof_its_statement_answers.lus`:

  ```
  sum_half = function (state: Half) -> Option((total: u64, state: Half)) {
      (values) = state;
      meeting: Option((total: u64, state: Half)) = loop meeting_loop {
          meeting_loop.break(.Some(value = (total = 0, state = state)))
      };
      meeting
  };
  ```

- Q. `arc.lus` 948, which 1004 hid (a failure in a loop's body hides
  what the loop owes): LUS4018, `clone` enters an `unbounded` loop and
  holds no `Obligations`. syntax.md, May not end: "a function that
  enters one takes the `Obligations` of its thread with nothing owed as
  a binder, `= _`". The library is what is wrong; the fix is a binder of
  `clone`, which its callers then give. Not done.
- `arc.lus` 1103, 1126: constructors in the result of the tracked
  lambda `step`, said erased where a value must exist. Not reduced.
- Not read in this round beyond the leads: `array_list.lus` 797; `arc.lus` 413, 723, 1253. `arc_shared.lus` says `arc.lus` 723, 1253 and
  its own 41.
- M. `flag.lus` 161 and 162, LUS4019: `invariant.cancel` asks
  `Stake(name, 1)` and `atomic.unshare` asks `Seen(at, id, 1)`. Each
  is two halves: the one `main` kept, and the one `threads.finish`
  gives back in `Back(state)`. The second is a `Stake(_.name, 1/2)`,
  with `_` the state given to `threads.start`, and `_.name` is not
  `name`, so no join is made. The rules say the same: a result asked at
  `Stake(name, _)` there is LUS2001.
  Program: `tokens/a_tuple_whose_type_a_later_entry_fixes.lus`, LUS4019
  at 26 and 28, where the text accepts it. It passes where the call
  writes `R`, and `flag.lus` passes whole where `threads.start` writes
  `S = Setter`.
  Read: the tuple `(at = done.pointer)` is checked at `S`, which only
  `run` fixes, so it waits and is kept with a place (`waiting.rs`,
  `reserve_place`). Once it is taken up, the place's block holds the
  moves the tuple's requests write, the instance of `Fractional` and
  the split of the Stake, then `(the tuple, the tokens left)`
  (`place_written`). A split is a call of a tracked function, so it is
  no term (theory.md, Rules, 6). The block runs it, so its walk gives
  the verdict `NoTerm`, and `settle_reserved` (`luminus_writer`,
  `writes.rs`) makes the reserved name a new value. So the first name
  of the place, the tuple, which the result of the call reads as
  `R(_)`, is known only by its type. syntax.md, Unification, asks
  otherwise: what waits on an unknown "is read once it is fixed, as
  where it stands". Read where it stands, the tuple is a term with its
  moves in front of its statement (tokens.md, The moves), as it is
  where nothing waits.
  Needed: a part taken up writes as where it stands. Its moves are no
  terms, but its term stays a term over names in scope where it stands.
  Every waiting part that has a place goes through this: a walk the
  checker keeps (`luminus_checker`, `steps.rs`), a part of the search
  kept for its type (`TokensStep::Kept`), and the moves of a request
  whose part waits (`keep_moves`). A part that writes no move binds
  only its term in the block, which gives the verdict of the term.
  Where no place can be reserved, the term is the unknown that stands
  for it (`postponed`), solved where it is taken up.
  How others join a part that waits with what must be sequenced, read
  in `reference/repos/`:
  - Idris 2 (`TTImp/Elab/Delayed.idr`, `delayOnFailure`,
    `retryDelayed'`): the part is a hole of the term. On retry the hole
    is defined as the term elaborated, a definition that unfolds
    (`PMDef`). A `let` of its context stays a `let` inside the term
    (`mkClosedElab`). Nothing is sequenced around it.
  - Lean 4 (`Elab/SyntheticMVars.lean`, `resumePostponed`): the part is
    a synthetic metavariable, assigned the term on resume. A nested
    action `(← e)` is lifted to a bind in front of its `do` element by
    syntax, before anything is elaborated (`Elab/Do/Basic.lean`,
    NestedActions). So a postponed term never makes a bind.
  - Pulse (`Pulse.Checker.Base.fst`, `maybe_hoist`, `bind_st_term`): a
    stateful argument is hoisted by syntax, before checking, to a bind
    in front of the statement, its type `tm_unknown`. The prover's steps
    are continuation elaborators (`Pulse.Checker.Base.fsti`): they wrap
    the rest of the computation, which is checked after them, in an
    environment that extends the one before.
  In each, the part that waits stands for a pure term, and what is
  sequenced is placed before the rest is written: by syntax, or by
  wrapping a rest not checked yet. Here the search finds the moves, and
  it finds them late, after the rest is written over the place. That is
  the case none of them has.
  Three shapes, against the structure here:
  - (a) The place as a range of the sequence, its moves written as
    statements there. Ruled out by the builder: a variable is written
    by its index from where it stands, and "a term is used at the depth
    it was made at, so no term is ever shifted" (`luminus_terms`,
    `builder.rs`). Names bound at the place after the rest was written
    would shift every term after it, and terms are interned.
  - (b) The block hands out the tokens the term names, and the first
    name is bound late to the term read over those fields. It needs a
    substitution of the block's locals by fields of the place, which
    `raise` is not: it only weakens a term into a deeper scope
    (`luminus_work`, `builder.rs`). And the term was walked inside the
    block, where its uses of the tokens are logged; handing the same
    tokens out uses them a second time in the log the replay reads.
  - (c) Two statements reserved in place of one. The first, `moves`, is
    a block of the moves only, a new value, whose value hands out each
    token or result a move gives, in the order written. The second,
    `first`, is a binding decided late (as `reserve` writes one), whose
    part is the step walked where it stood. A move the walk writes goes
    into the block of `moves`, and the walk names its result as a field
    of `moves`, as the search names a field of a local today. Then
    `first` is a term over names in scope, so the walk's verdict is
    `Term` and the name is transparent; the second name of today, what
    the block leaves, is the rest of the fields of `moves`. No term is
    shifted and nothing is substituted. It is the shape that keeps the
    term a term, at the cost below.
  (c) read against the code, to build it with the depth of the moves
  held by the reservation:
  - The count can read it so. A statement in front is logged at the
    `StatementDepth` it is given (`Typing::in_front`, `front_begins`),
    and no rule compares that depth with the statement in work (row 14
    of `scratchpad/health/count-protocol.md`: the mutation that keeps
    the first statement's depth for every statement changes nothing).
    A reservation that holds the depth where it was made, which only
    `reserve_place` makes and `settle_reserved` ends, would give the
    moves that depth, and the replay would read them in front of the
    statement the place stands before.
  - The term cannot be written so. The block of a place is walked at
    the depth of the step, inside the statement it stood in, and
    reaches the reserved statement only as the solution of an unknown
    raised out to it (`luminus_terms`, `standing_here`;
    `settle_reserved`, which refuses a solution that mentions a binder
    after the name as `escaped`). So the block of `moves` cannot
    mention `moves`, and a later move in it must take an earlier
    move's result by its name inside the block. The term of `first`
    must name the same result as a field of `moves`. Each result of a
    move then has two names, and every move that takes a token must be
    given the one of where it is written.
  - The count reads the log of the walk, not the term (`luminus_count`,
    `replay.rs`). So `first`'s uses of the fields of `moves` must be
    logged by a walk where `first` stands. A term made by substitution
    is logged nowhere, and walking it a second time logs the results of
    the moves twice: once by the first walk inside the block, once by
    the tuple of the block that hands them out.
  - The second name is not read the same way. Today what the block
    leaves is read only once the block is written: before, its type
    waits, and a request that could read it presses the claims
    (`left_in_place`, `claims_wait`). A field of `moves` is named during
    the walk that writes the block, so the type of `moves` must be
    solved a field at a time, a tuple type whose tail stays an unknown
    until the block ends. The projection reads a field of a type that
    is known (`Check::projection`), so this is a reading of its own.
  What it would take: one name for each result of a move, given by the
  front where the move is written and read as a field of `moves` where
  the walk stands; a type for `moves` that grows by a field at each
  move; and the walk of the step at `first`, with its moves written
  into the block of `moves` at the reservation's depth. That touches
  the writer of the front (`in_front`), every move of the search
  (`moves.rs`, which names its results by the local bound in front),
  the reading of a field of a local, and the three waiting parts
  alike. Not built: it is the naming of every move, not a mechanism of
  the place alone.
  A fourth shape, read after: the entry read once its type is fixed,
  before anything past its statement is written, in place of a place.
  Lean 4 postpones an anonymous constructor whose expected type is a
  metavariable (`Elab/BuiltinNotation.lean`, `tryPostponeIfNoneOrMVar`)
  and assigns the term to the synthetic metavariable when it resumes; and
  where an application is elaborated as an eliminator, it elaborates the
  arguments that fix the motive first and the minor premises after
  (`Elab/App.lean`). Neither writes anything to sequence. The rule of a
  call here has the step already: a binder given last stands as a
  variable while the others are walked, and is asked again at its type
  under what is given then (`luminus_typing`, `call.rs`, Given last;
  `Asking::answer_last`, `AsksAgain`), and what it writes in front stands
  before the statement, past nothing written. So the tuple would be a
  term over names in scope, and its moves in front of its statement,
  with no place. Two things stop it:
  - The rule gives last only a binder the call leaves out
    (`Check::given_last`). Giving last a written entry whose type reads a
    binder left out that a later binder fixes is a change of that rule
    and of the walk of an entry (`luminus_checker`, `call.rs`,
    `argument`), which would answer `Last` and walk the entry at
    `AsksAgain`.
  - syntax.md, Application: "Entries run in the order written." An entry
    read last writes what it runs in front after what the later entries
    ran. So either only an entry none of whose parts runs may be read
    last, or what runs is placed in the written order before the types
    are read, as Lean's `do` and Pulse hoist a stateful argument by
    syntax. Which of the two is a decision of the design, to take first.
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

## 19. Closed

Kind: a rule built with a defect. errors.md: "A section writes a code
only where its own rule asks the check that fails with it [...] a
comparison names the rule that asked it." Decision 20.

The seven pairs of `sections_have_refusals` are closed. The rule
that asks a check of a part of its own names itself there: a setting of
the checker's state, the place of the part and the section
(`luminus_checker_state`, `checker.rs`, `CheckAsked`), put around that
one check, and read by `blame` for a refusal said at that place
(`luminus_checker_report`, `blame.rs`, `mismatch_section`, `mismatch`),
so a mismatch inside the part names its own. A comparison owed keeps it
and is asked again under it (`unknowns.rs`, `Waits::Owed`), and so does
the proof of a cast it wrote (`luminus_checker_search`, `deciders.rs`,
`Failing::Cast`). Put by Definitions (`definition.rs`,
`declaration_converts`; `expression.rs`, `against_declared`), by Blocks
at a write (`statements.rs`, `bind_written`), by a kind mark where the
type expected is of another kind (`expression.rs`, `kind_asked`), and by
a loop at each call and at a `break` (`loops.rs`, `call_join`, `jumped`),
which `no_value` reads too. A `free type` with a field used once is a
fault kind of its own (`FreeTypeFieldUsedOnce`), in Inductive types.

The seventh, `tokens.md#the-search-for-tokens LUS2002`: a request that
mentions an unknown that is no open argument of its call, in any
argument, waits for the end of its statement
(`luminus_checker_asking`, `token_requests.rs`, `waits_for_its_statement`,
which the requests of a call ask). The open arguments are the binders
the call gives last and what the values it made for those it leaves out
hold open where the search runs (`luminus_checker_tokens`,
`CallInWork::left_out`). There the search reads the tokens as
they stand, with no move: the address chooses, an argument that holds
the unknown is not compared, and several tokens that answer so are
LUS2002 in that section, named (`luminus_checker_tokens`, `errors.rs`,
`several`, whose code follows whether the search may move tokens).
`tokens/answered_where_the_statement_ends.lus` passes.

## 20. Closed, but one copy per instance

The one reading of which argument the checker computes says how
(`luminus_conversion`, `checked.rs`, `ComputedArgument`): the argument
of a `Type` binder or of a binder of a family of types is computed up
to the variables of the program it mentions. The rule of a call enters
it in a standing of its own (`Computes::UpToVariables`), whose end reads
a variable of the program, and a call stopped only at one, as erased
(`luminus_count`, `constant.rs`, `stuck_up_to_variables`; `closed.rs`).
The copy a call demands is kept at that value (`replay/compiled.rs`,
`demanded`), and the copy asks the layout of each binder that runs
there: LUS6002 where it reads such a variable (`luminus_rules`,
`copies.rs`). `constants/type_argument_mentions_a_variable.lus` passes,
with that refusal, and so does `library/linked_list.lus`, whose `cast`
in `push_back` and `pop_back` gave such an argument at 597 and 678.

Not built: the variables abstracted at the demand. The copy is keyed by
its values as they stand, by conversion (`copies.rs`, `walked_before`),
so two calls that differ only in such a variable are two copies, each
walked once, with the same verdict: what is said does not change, the
walks do. The demand is made in the replay of the count
(`replay/compiled.rs`), below the writer, and no layer there rewrites a
value over new variables: a value holds a local as a node of its runs,
and only quote writes one over binders (`luminus_typing`, `quote.rs`,
`quote_closed`). What it needs: the walk of the copies, at the top,
keys each copy by its values written over a binder for each such
variable in the order met, which interning makes one term for one
shape, and walks it at a new variable for each, which no copy gives a
value.

## 21. Closed

A rule of a goal with no binders is proved by its lemma's call: the
writer gives a call of no value beside the callee itself
(`luminus_writer`, `applied.rs`, `called_on`), and the search applies a
lemma that is a function through it (`luminus_checker_search`,
`conditional.rs`, `applied`; `Rule::lemma_is_a_function`).
`computation/rule_of_no_binders.lus` passes.

## 22. Closed

In tracked code an operator, of arithmetic or a comparison that decides,
is the value of a statement written `ghost` in front of its statement,
walked by the rule of a binding (`luminus_checker`, `operators.rs`,
`erased_in_tracked_code`; `luminus_checker_tokens`, `in_front.rs`,
`bound_ghost`): its call stands in an erased position, its operands are
erased there, and the operator is the name. A comparison is the decision
the table gives, the `ghost` one of the `Order` only where it gives none
(`decision_at`). `operators/erased_in_tracked_code.lus` passes, with the
value given where one must exist refused, LUS4001.

## 23. Closed

A definition whose type is found from its value stands in a constant
standing whose type is an unknown the driver makes before the walk
(`luminus_checker`, `definition.rs`, `definition_of`; `luminus_typing`,
`brackets.rs`, `found_definition`), and the type found solves after
the walk, which takes up what waited on it: an operator inside a
function in the value waits on it (`operators.rs`, `code_waits`).
`operators/beside_a_constant_of_no_type.lus` passes, with the type
written `_` beside it.

What remains of it, read and not built:

- A function written with its signature and no type stands in a
  standing of no type: its signature gives its type inside the walk,
  and `declare` ends the definition so far (`finish`) before the body,
  where an unknown made before the walk is still open (LUS2002). Solved
  there by the rules' fit, the class of the function type is asked
  again and its marks are said twice; by conversion it stays blocked
  on the signature's own unknowns; `fill_unknown` refuses the
  signature, a part of another place. Its body is code whatever, since
  it is the whole value, so nothing waits there.
- A definition with a type written, `_` among it, and one with none are
  two paths, read in `definition_of`: the first declares the member at
  its type and walks the value against it (`body_of`); the second
  infers the value and declares the member at the type found after
  (`found_definition`, `body_at_declared`), or at its signature for a
  function written with one. Joining them is no type read as `_`: the
  member would be declared at an unknown before its value is walked,
  and a function written with its signature checked against that
  unknown in place of giving the type. Not read further, and not this
  task: it moves every definition of no type of the library.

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
| `examples/table.lus` | passes (group 16, I) |
| `library/arc.lus` | group 16 (its line of group 4, 667, is closed). No fault now. At 414 a binding by a pattern on `said: With(handles, out, q)`, whose `q` the call before, `weigh(count)`, left open. Its `handle: Handle(id, q) = _` is `logical.Token(counts, id, .(.Free, .Units(0, q)))`, answered by the search where the call is written (no LUS4018 there, and the stage of tokens at the end of the statement never sees it), from the enclosing `handle` of the same type at `q`; yet `q` stays open after it, so the request is answered without its open argument unified with the token's (tokens.md, The address: an argument a request leaves open "is found as any argument left open, from the candidates whose other arguments answer"). A request of the same shape whose former is a `type` of the program, not a `logical.Token`, is answered with its open argument fixed, so the cause is in how the search reads the part of a token of a resource algebra; not read further. A binding reads what its split reads where its statement ends (syntax.md, Unification), so it says LUS2002 for `q` at 413: the wrong message for a program the text accepts, since the search should fix `q` from the token it finds; it stands for this defect of the search |
| `library/array_list.lus` | group 16, and what groups 9 to 11 above say of it |
| `library/linked_list.lus` | passes |

## Kept out of every run

`OWED` (`luminus_cli/tests/runner`) keeps out seven programs that pass a
budget of the default limits (`Taken::KeptOut`); the net leaves them out
unless a filter names one. Not run here. Each cause is the one written
in `OWED`.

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
- A warning said where the text says none, at `178f8331c`. A type
  former whose binder's type is used once, declared ahead and defined
  with its header, says LUS2057 at the binder of the definition ("a
  `ghost function` does not take a value used once"); defined alone, or
  with no header after the declaration, it says nothing. theory.md,
  Three kinds of function, warns only in a function written `ghost
  function`, and neither is. The rewrite `declared-ahead` writes it so,
  over `Back` of `tokens/a_tuple_whose_type_a_later_entry_fixes.lus`
  before its binder was written `ghost`. Not read to the code.

  ```
  State = (name: Name = _, stake: Stake(name, 1/2) = _);
  Back: function (state: State) -> Type;
  Back = function (state: State) -> Type { (stake: Stake(state.name, 1/2)) };
  ```
