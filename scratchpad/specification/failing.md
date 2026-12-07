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

## 2. Closed

Closed on `fix/objective-in-a-field`. The facts a capture is judged by
were the locals whose type is a fact. They are now the hypotheses of a
hole there, as proofs.md, `Objective`, says: the locals and the fields
of their records at any depth whose type is a fact, each read through
the one reading of a record (`luminus_rules_conversion/src/judgment.rs`,
`facts_among`). `judgments/objective_in_a_field.lus` passes, and
`judgments/objective_in_a_field_at_depth.lus` holds a field two records
down, one in a tuple, and a record of another type's fact refused.

The rules still read these facts off the environment of the capture
themselves, where a decided hole is given its hypotheses by the
checker. What that would take is in `remaining.md`, What remains that
no failing program shows.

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

One cause remains.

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

Closed on `fix/error-on-another-path`: a search on another path than
the part that failed. The question of what rests on a failure read the
errors said in the statement, not the path each stood on, so in
`loops/address_and_part.lus`, `started`, LUS4008 at 63, on the path
that goes on, was held back by the one at 62, on the path that leaves.
A part that failed and was walked past now keeps the point of the
count's log where it stood (`checker.rs`, `failing`), and the question
takes where it is asked (`unknowns.rs`, `Asked`): a search asks whether
that point is on the path to where it stands, read by the index of the
path as a use is (`path_index.rs`, `Point`); a meeting and what is
open where a statement ends read several paths, or what any later part
could fix, and rest on every part that failed in the statement.
`tests/tokens/a_search_apart_from_a_part_that_failed.lus` holds both
sides.

## 6. Closed

Closed on `fix/log-join-in-a-loop`. `loops/log_of_its_own_in_a_loop.lus`
said LUS2001 at 48. The taking off was not at fault, nor the unfolding:
the machine keeps the call `add(count, o)` beside the `match` it opens
to. The meeting at the loop's exit read the log off the type of the
token at its first end (`luminus_checker`, `meetings.rs`, `logged`), and
a log's monoid takes the index too, here an index of the loop's body.
So `join(count, o)` was `m(x).join(count, o)` with `x` out of scope after
the meeting, and the quote of the type written there opened the call to
the weak head of its cell, the `match` on `o`. The log is now read at the
start's arguments, which stand at every end and after the meeting.

## 7. Closed

Closed on `build/keys-and-copies`. The walk of a copy (`copies.rs`,
`copy_call`) asked every binder of a constructor for a key's argument,
its former's parameters too, which the rule of the call gives where
nothing runs (syntax.md, Application, Constructors: "The parameters of its
`type` come from that type"). So `.Some` in a copy of `array_list.new`
computed `Option`'s `T`, `ArrayList(..., instance = instance)`, and found
it stuck at `instance`, no key. Which argument of a call the checker
computes is now one reading (`luminus_rules_conversion`, `checked.rs`,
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
  (`luminus_rules_conversion`, `convert.rs`, `called_with_its_function_stepped`),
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
  (`luminus_rules_conversion`, `computation.rs`, `conditional_matches`).
- 13, decided equality at a proposition: the closure's reading gave a
  constructor of a proposition its type and number, so the closure took
  two of them apart and told two apart, and wrote `match same { }` and
  `same.n`, which the rows of `Equal` refuse: there `Equal` is `Unit`.
  The rules now say how two values of a type are one as the rows read
  it, all one at a proposition (`luminus_rules_conversion`, `values_of.rs`,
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
- H. `logical.lus` 2162 passes, with its program
  `termination/a_branch_makes_a_piece.lus`. The refinement was in
  force. `find` goes down on `at`, and a call does not unfold where the
  argument there is an application of a variable (syntax.md, When a
  definition unfolds). The lambda's type, `map_find(a, at)` with `a` left
  out, was opened before the branch, where `at` has no value, and the
  step `find(a, at)` to `match at` was kept in the call's cell. In the
  branch `at` is `keys.at(key)`, and the cell still opened the call:
  `match keys.at(key) {...}` against `find(x, keys.at(key))`, which does
  not unfold, is a mismatch. That rule is the one rule of computation
  not closed under substitution. The region now notes where an opening
  went past an argument of the list that waits on a variable
  (`Region::passed_a_variable`): such a step is no cell, and a stable
  answer that read one is not read under a refinement that came in
  after it, as a waiting answer is not (`answers.rs`). Lean keeps a
  weak head only for a term with no free variable (`Meta/WHNF.lean`,
  `useWHNFCache`), for the same reason.
- G. `chain.lus` 162 passes, with its program
  `loops/written_token.lus`. A token the body writes is a written
  variable (values.md, `loop`, Written variables), and the loop carried
  it as well: the loop is handed every live token of the scope
  (`handed_locals`), and a record that holds one at a field was opened
  into names in front of it (`opened_at_entry`), its written variables
  among them. The entry passed the written variable, and then asked the
  carried copy of a token it had just spent (LUS4018, "the token went
  here" at the loop). Tokens: only what "the body uses and does not
  write enters the loop, which carries it". Both now leave the written
  variables out. The LUS2002 this item first read, a request waiting on
  the opened binder's type, came from `stack` carried with `head` as a
  part; written, it has no part. No program shows that wait now: a
  request whose proof reads an opened part where it stands keeps the
  part, LUS2001 at a call that changes it, as the text says.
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
  use of each field in the program (`luminus_rules_use_count`, `replay.rs`,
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
  known `tracked` (`luminus_rules_typing`, `cells.rs`, `cut_pieces`), while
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
  (`luminus_rules_conversion`, `known.rs`, `instances_at_field`,
  `fractional_at_field`), which the cut (`luminus_rules_typing`, `cells.rs`,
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
  unknown there (`luminus_rules_typing`, `quote.rs`, `restrict`), with the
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
  the class the former states (`luminus_rules_conversion`, `equality.rs`,
  `is_fact`, `stated_class`), which no argument moves: it waits on
  nothing, as Lean's `isClass?` and Rocq's `is_class_type` read the head
  constant alone. An `Array` of a `ghost` type is no fact now either.
  Program: `tokens/a_binder_left_out_before_the_entry_that_fixes_its_type.lus`.
- U1. `array_list.lus` 797, in `lend`: LUS9003. The search for the
  judgments of `Rest(...)` splits by cases on values that are no
  variable, `natural(index)` and `natural(held.self.1)`, and two
  proposers built a value the rules refuse. The closure computed a call
  at a node of an argument's class with every other argument kept
  (`equality.rs`, `reduced`, `closed_arguments`, `stepped_in_class`):
  `at_offset(buffer, n, ..)` at another `n` holds a `buffer` of
  `Pointer(Array(T, n))` at the old one. Each now asks one question,
  `replaced_alone`, which reads the dependents the congruence of two
  calls reads (`congruence_of_tuple`). Program:
  `equality/computed_at_an_argument_a_later_type_reads.lus`. The same
  refusal, met where a cast asks decided equality quietly, was read as
  no proof: `equality/casts_open.lus` 35 said LUS2001 where proofs.md,
  Equal types, casts `.Reflexivity` along what `same` proves, and is
  accepted now. And a
  hypothesis taken over by the variable was typed again only where the
  variable's type differed from the value's (`luminus_rules_writer`,
  `proof.rs`, `over_variable`); at one type a later argument whose type
  reads the value makes it ill-typed. It is typed again always, a
  value as a type (the search for tokens reads an address over the
  variable too, `luminus_checker_tokens`, `cases.rs`), as
  Lean's `generalize` and Rocq's `abstract_list_all` do; proofs.md,
  Cases, now says such a hypothesis stays as it is. Program:
  `equality/cases_beside_a_hypothesis_that_does_not_type_over_the_variable.lus`.

- M and E3. A written entry whose type is a binder the call leaves out,
  `state = (values = left)` of `threads.spawn` and `state = (at =
  done.pointer)` of `threads.start`, both of type `S`, which only `run`
  fixes: the tuple waited, was kept with a place, and the place's first
  name became a new value, so `_.values` was not `left` and what the
  thread gives back did not meet what was kept (LUS4019 in `flag.lus`
  161, 162; LUS4008 in `halves.lus` 120). syntax.md, Unification: what
  reads an unknown "is read once it is fixed, as where it stands". Such
  an entry is now given last (`luminus_rules_typing`, `call.rs`, Given last;
  `Check::given_last`, `waits_on`): a form that cannot begin without its
  type, a lambda, a constructor, a tuple or a list, nothing in which
  runs (`luminus_abstract_syntax`, `runs_nothing`; `luminus_checker_tokens`,
  `called.rs`, `waits_for_its_type`), whose type is a binder left out
  that a written entry after it, given in its turn, reads. It is walked
  where the rule asks it again, a term over names in scope, its moves in
  front of the statement, as Lean postpones an anonymous constructor
  whose type expected is a metavariable. An entry in which something
  runs is read in its turn, so what runs keeps the order written
  (syntax.md, Application), and waits with a place as before (below,
  M2). Program: `tokens/a_tuple_whose_type_a_later_entry_fixes.lus`;
  `flag.lus` passes.

- E4. `halves.lus` 104, which M hid: LUS4008 at the end of `.Error`,
  where `same` says `back == (values = left, ...)`. Two readers asked
  less than the text. The search put in doubt, unasked, a candidate
  whose root differs from the one asked where either address has steps
  (`left` reads as a range of `data`), where tokens.md, The address,
  asks decided equality of every candidate (`address.rs`, `compare`).
  And an end of a meeting took the content of an access as it was, so a
  content the same on that path only by decided equality, `back.items`
  against the items of the state, opened where the meeting was decided,
  outside the branch (`moves.rs`, `content_taken`); syntax.md, Parts
  that differ: "the same on every path, by conversion and by Decided
  equality, is kept". The end now asks it (`same_part`) and casts the
  token. `halves.lus` passes. Program:
  `tokens/a_token_the_same_by_what_its_path_holds.lus`.

- The scrutinee before the paths, found beside E3: a `match` began its
  meeting before it walked its scrutinee, so what the scrutinee binds in
  front stood past `depth`, and a part of what crosses that names it
  opened (`meetings.rs`, `inside`). syntax.md, `match`, The scrutinee:
  "The scrutinee is a statement of its own"; Lean's compiler binds a
  discriminant before the alternatives it joins (`ToLCNF.lean`,
  `visitCases`). `writing_part` walks what stands before the paths
  first. Program: `tokens/the_scrutinee_stands_before_the_paths.lus`, a
  content that names the new value of the scrutinee's call (LUS3002
  before).

**J, K2 and T: what a content says of its cells.** Read to the code on
`fix/content-cells`. Each asks a question of a list of cells built of
`append`, `contents`, `replicate`, `take`, `drop`, whose answer is set
cell by cell. The one answerer that reads such a list is decided
equality, with the rules of Contents the library states
(`equality.rs`, `conditional.rs`); the defect in each is a reader that
does not ask it, or a rule the library does not state.

- J asks: is the cell at `index` full? The decider of `Full`
  (`contents.rs`, `full`, `initialized_value`) read `.Initialized(v)`
  as the content stood, and otherwise only the rules of the goal
  (`content_of_filled_cells_is_full`, which asks `FilledCells` of the
  whole list). The closure proved `content_at(append(contents(items),
  [.Uninitialized; s]), i) == .Initialized(nth(items, i, _))` already,
  so proofs.md, Contents, "brings each cell read off a list of contents
  ... to a constructor", is the closure, which no one asked. Closed: the
  decider asks it (`equality.rs`, `constructed`: the closure read over
  the content, a constructor of its class with the proofs of the
  conditions it names), and casts along the equation of the two goals,
  a part. `array_list.lus` 160 passes. Program:
  `memory/full_of_a_cell_read_off_an_append.lus`.
- K2 asks: is every cell asked empty? `content_taken` (`moves.rs`) reads
  `.Uninitialized` as the content stands (`is_empty`). The content asked,
  `.Initialized(append(contents(.Nil), [.Uninitialized; n - 0]))`, is
  `[.Uninitialized; n]` by computation (probed: conversion proves it),
  which memory.md, Arrays, takes as `.Uninitialized` with the whole
  access. `gathered_whole` (`sliced.rs`) asks the same of a held token by
  `same_argument` against `[.Uninitialized; n]`. Closed: a content of
  class `free` asked as an array's cells each empty, the value asked
  converting with `[.Uninitialized; n]` (`moves.rs`,
  `cells_asked_empty`), is forgotten, then spread as a token held empty
  is, and compared. `array_list.lus` 671 and
  `memory/mend_asks_the_cells_empty.lus` pass.
- T asks: are two contents the same? The mend of array pieces
  (`sliced.rs`, `mended`) casts the piece at `front`, holding `F`, to
  `take(cap, A)`, `A` the content asked. Decided equality had no rule of
  `take` or `drop` over `append`, so `take(cap, append(C, [.U; big -
  count])) == F` failed even with `joined` and `regrouped` in scope.
  The prelude now states them at a count equal to the left's length
  (`take_at_left_length_is_left`, `drop_at_left_length_is_right`), as
  Dafny's prelude does (`Seq#Take(Seq#Append(s, t), n) == s` where `n ==
  Seq#Length(s)`). The general rules, at a count on either side, loop
  under e-matching where `take(k, x) == x` is in scope, each instance
  making a new `take`; at the exact length the result is a part of the
  call and nothing new is made. `tests/memory/
  mend_of_a_range_moved_into_a_larger_block.lus` passes with them.
  What it hid at the same line, `after` not inferred (LUS2002), is T2
  below.

Read: Dafny (`DafnyPrelude.bpl`: `Seq#Index` of each constructor, and
`a == b` at a sequence translated to `Seq#Equal`, length and every
index, so extensional by a skolem index); Verus (`=~=`, extensional by
a lemma proved by recursion, asked by the user); VeriFast
(`assertions.ml`, a slice over several chunks is the `append` of their
contents, then compared whole by the prover). The Pulse copy holds no
library. Extensionality would answer all three by one question at a
fresh index, but proofs.md, Decided equality, says nothing of `List`
is built in, so it is not taken here.

- Q. `arc.lus` 948: `clone` entered an `unbounded` loop and held no
  `Obligations` (LUS4018). syntax.md, May not end: "a function that
  enters one takes the `Obligations` of its thread with nothing owed as
  a binder, `= _`". The library was wrong: `clone` takes
  `obligations: Obligations(thread, .Nil) = _` and gives it back, and
  its callers leave it out (`2735f3652`). Nothing moved behind it: the
  other lines of `arc.lus` say what they said, four lines down.

**T2 and O: two causes, not one.** Read on
`fix/found-token-binders`. Each looked like a binder a call leaves out
that only the token found fixes, left open (and so did `arc.lus` 413,
which is V). Read to the code, none is in
how a found token fixes what it leaves open: the unifier at the binder,
where the token is written (`called.rs`, `answered_last`), serves every
request, and fixes what it can reach. Each is a cause of its own.

- T2, the order of a call's entries. `after` is fixed only by the token
  found for `access`, a block the mend builds by moves in front of the
  statement. `room`, written, reads `after`, and a binder a binder given
  in its turn reads is not given last (`luminus_rules_typing`, `call.rs`,
  `GivenLast::answer`), so `after` was made in its turn, before the
  moves; the token's record names what the moves bound, out of the
  unknown's scope, and the pair waited on the unknown itself to the end
  of the definition (`unify.rs`, `solved_with`, `Escape::OutOfScope`).
  Closed: a written entry that waits for its type and reads a binder
  that a binder given last reads is given last too (not one last by its
  own class, as `x` of `Equivalent.Step`, which the entry fixes), as
  Lean's `elabAsElim` postpones the minor premises whose types read the
  motive (`Elab/App.lean`). Program:
  `tokens/a_written_entry_reads_a_binder_a_token_fixes.lus`.
  `array_list.lus` 520 passes.
- O, a head that is a field of an open binder. The type of
  `A.Owned(...)`, `A` left out, was read by no one: `type_of_waiting`
  (`luminus_rules_conversion`, `convert.rs`) read no head that is an unknown,
  and the typing layer read one only under one application
  (`luminus_rules_typing`, `writes.rs`). So the class of `owned` was not known,
  it was no request, and the deciders asked `as_type` of its type at the
  end (LUS2001 "a type is expected here"). Closed: `type_of_waiting`
  reads an unknown read where it was made at the type it was made at,
  through every elimination, the one reader of both. `owned` is then a
  request whose head `A.Owned` waits on `A`, and syntax.md, Unification,
  solves no `A.Owned == B.Owned` with `A` open: no pattern, and the
  search never guesses (Lean's `isDefEqProj` would unify `A` with `B`,
  a first-order guess). So the text's answer is LUS2002 "cannot infer
  `A`", found or named, and `A = B` passes. The second and third parts
  read before are not needed: `as_type` no longer meets such a value
  where it was made, and the search is asked no head the text does not
  answer. Program:
  `tokens/a_request_headed_by_a_field_of_an_open_binder.lus`.

**Open, each with its small program.**

- M2. A part kept with a place (`waiting.rs`, `reserve_place`) whose
  block writes a move or runs a call is a new value where it is taken
  up (`settle_reserved`), where the text reads a term over names in
  scope: an entry that waits for a type a later entry fixes and holds a
  call that runs, `give(state = (values = f(x)), run = work)`, is one.
  No program shows one. The shapes weighed for it, and why each was
  left, are in git at `0142727d2`, this file, group 16, M.
- A token whose address is the name a slice gave, at the end of the
  cell it is a piece of: LUS2001 where `f` ends, expected `Access(
  memory.at_offset(data, 0), .Initialized(take(4, replicate(8,
  .Uninitialized))))`, found `Access(left, .Initialized(contents([1, 2, 3,
  4])))`. The piece comes back at `left` through `Summed(state)`; where it
  stays at the type the slice gave it, the cell ends. Where a write mends
  the cell first, as in `halves.lus` 120, it passes. Not read to the
  code. Small, with `Half`, `Summed` and `sum_half` of
  `tokens/a_token_the_same_by_what_its_path_holds.lus`, `Half` at
  `values: Pointer(Array(u64, 4)), items: List(u64) = _, long:
  length(items) == 4 = _, read: Access(values, items) = _`:

  ```
  f = function () -> u64 {
      data: Array(u64, 8) = [1, 2, 3, 4, 5, 6, 7, 8];
      (piece = left) = memory.slice(at = data.pointer, from = 0, count = 4);
      got = sum_half(state = (values = left));
      (read) = got;
      0
  };
  ```
- Inside a loop, a `match` on `give(...).made` of that program whose
  paths leave an access: LUS2002 "nothing fixes the type this reads" at
  the loop, with `S` and `R` written too, and before E4's fix. Out of the
  loop it passes; with a call that has no `R` to find, in the loop, it
  passes. The test of meetings met it as `through-loop` of the program
  above while it returned `pair.a`. Not read to the code. Small:

  ```
  f = function () -> u64 { meeting: u64 = loop meeting_loop { meeting_loop.break({
      pair: (a: u64, b: u64) = (a = 1, b = 2);
      match give(S = Half, R = Summed, state = (values = pair.a.pointer), run = sum_half).made {
          .Ok(value = got) { (read) = got; }
          .Error(reason = (back, same = same)) { (values) = back; }
      };
      pair.a
  }) }; meeting };
  ```
- J. `array_list.lus` 160, in `get`, LUS4005: the decider of
  `Full(content)` (`luminus_checker_propositions`, `contents.rs`, `full`) is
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
- L3. `linked_list.lus` 597 and 678: closed with group 20, a type
  argument computed up to the variables it mentions. `linked_list.lus`
  passes.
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

- U2. `array_list.lus` 797, which U1 hid: LUS2001 with no types, the
  family of a cast in front refused. Closed. The family is the type with
  a fresh variable at the place of the pair, written back by
  `quote_abstracting`, which reads as the variable each value that waits
  and converts with it (`occurs_as`). It left out only what `single`
  reads in O(1) as a proof, the type of the head of a neutral; but
  conversion takes any value that waits as equal to any other where the
  type of the first, found through its eliminations, has one value
  (`unless_one_value`). So `held.length_ok`, a proof in a field of a
  record, was written as the variable of `Pointer(..)`, and the family
  was no type. Both now ask one reader (`luminus_rules_conversion`,
  `convert.rs`, `waits_at_one_value`). proofs.md, Equal types: the
  family is `function (x) { F(b1, .., x, .., an) }`, the pair's place
  alone. Program: `equality/casts_beside_a_proof_in_a_field.lus`.
- U3. `array_list.lus` 797, which U2 hid: LUS3002. The search cuts the
  range after the element out of the block, and the piece holds
  `take(c, drop(.Successor(i) - i, drop(i, cells)))`, where `Rest` asks
  `drop(.Successor(i), cells)`. They are equal by
  `drop_one_more_is_drop_of_successor` and `take_past_end_is_whole_list`
  of the prelude, which are lemmas and no rules, and `lend` brings
  neither into scope. proofs.md, Decided equality: "what the closure
  knows of a function of lists is a rule the library states or the
  instance of a lemma a program brings into scope". So the error is the
  text's answer, and the library owed the two lemmas in `lend`, as
  `resize_to` brings its own. Closed: `lend` brings them.
- U4. `array_list.lus` 811, which U3 hid: LUS4008, in `step` of `lend`.
  `Get = Access(vector, held)` leaves out `part`, whose default is put
  in where the statement of `trade.make` ends, after the body of `step`.
  The result of `step` waited for the end of its statement and was
  answered there as it stands, with no move. Closed, as decided from
  syntax.md, Defaults, and Lean's `synthesizeSyntheticMVars`: where the
  statement ends a token as it stands that alone answers fixes the
  binder; where none or several do, the default is given and the request
  is answered once it is fixed, with its moves; several then are
  LUS4020. tokens.md, Where the search runs, says it. Built so: a
  request left to the end of its statement whose type holds a binder
  left out whose default is not given yet keeps its moves in a place
  from where its call stands, kept on that binder, and claims its type
  (`waiting.rs`, `left_to_a_default`); its unknown carries the place
  (`Purpose::Token`, `moves`), and its stage, where the statement ends,
  answers it as it stands where its moves stand, the place's token set
  aside, unifies with what answers alone, and is the place's token
  (`search/stage.rs`, `token`). The moves are written once the binder is
  fixed. With it, the search's index read a use inside the body of a
  `tracked` lambda as uncounted once the lambda was placed, where nothing
  is counted, even for a search standing inside it, so the moves of a
  step taken up there later left their token twice (LUS4001): a record
  around where the search stands now decides nothing
  (`path_index.rs`, `counted`). Program:
  `tokens/a_request_waits_for_a_default.lus`. 811 then says what it
  said with both parts written by hand, U5 below.
  With `Give` and `Get` written, the request is asked with moves, and
  three more stand behind it, read so far:
  - U5. Closed. The record mend asked a `tracked` field whose named
    token is gone with no move where the request fixes the content (the
    closure of `pieces::mend`) and with moves where it leaves it open
    (`pieces.rs`, `record_of`): one question, two readers. Both ask
    `mend.rs`, `token_in_field`, which finds it as a request is, with its
    moves. Program: `memory/mend_asks_a_field_with_moves.lus`, the token
    split in two halves and joined into the field.
  - U6. Closed. The block's mend (`sliced.rs`, `mended`) read two pieces
    whose parts did not convert as they stand as at two parts, and gave
    none; in `lend` the cell's part is the default of `Give`'s `part`,
    whose stage had waited and came after `Get`'s, so the moves met it
    open, and the block request said LUS4008 for the pieces of other
    types in doubt. The parts are compared by the one comparison of two
    arguments (`request.rs`, `same_argument`), and the mend waits where
    it reads an unknown: the request keeps its moves again. No small
    program shows it: where a part a later statement fixes is open, a
    reader before the mend already waits on it; `lend` shows it.
  - U7, the LUS4018 seen with both parts written by hand, is not said
    once U4 to U6 are built.
  - U8. Closed. `array_list.lus` 806, behind U4 to U6: LUS4025, `plain:
    NoMask(Kept)` of `trade.make` failed at the `A.Owned(instance,
    held.buffer, 1)` of `Rest`, though `owned_plain` in scope says it. The
    rules match the result of a fact of function type against the part
    (`luminus_rules_conversion`, `judgment.rs`, `matched`), and a spine of calls
    of a variable was matched, but not one that reads a field of the
    variable on the way, as `A.Owned(..)` of a key `A`: at the projection
    it answered none, and conversion, which no binder passes, decided.
    `spine_matched` now matches a field read by its number. Program:
    `judgments/a_fact_over_a_call_of_a_field.lus`.
  - U9. Closed. Then 811, LUS4018: the record mend read the token the
    shell names (`taken = [.(allocation)]`) only where it is a local as
    it stands (`mend.rs`, `named_tokens`); in `lend` it is the field
    `allocation` of the kept part, a field of the binder `kept`, so it
    read as gone, and the token in scope was asked to be
    `held.allocation`. A named token that is no local is the token in
    hand no use spent whose value is the one named (`field_named`).
    `field_named` asks the type first: conversion takes two values as
    one where the type of the first has one value, so the `count` cell
    passed for `allocation`, which the rule of the mend then refused
    (LUS2001 at 811, with no types). Program:
    `memory/mend_named_by_a_field.lus`.
  - U10. Closed. Then 806, LUS3006: `shallow: depth(Kept) < .Successor(bound)`
    of `trade.make` read `depth(Rest(..))` as an atom. Not the matcher of
    a fact over a field call (that one matched): the shell of `Rest` is
    over an `ArrayList`, whose field `allocation: A.Owned(instance,
    buffer, 1)` names the field `buffer`, a binder inside the type, and
    the reach made the whole `depth` an atom at any bound that names
    one. The facts that bound a part were applied by a second reader in
    the search (`depth_bounds`), only to atoms outside the type. The walk
    of a `depth` now asks the facts over parameters at each part nothing
    computes, through the one matcher of facts (`over_answers`), and the
    reading states what the fact proves there; a part under a binder is
    read so where its bound reads to atoms that name no binder inside
    (proofs.md, Depth). Program: `judgments/depth_under_a_binder.lus`.
  - The map from `1d1707ec3`, each step written by hand in a copy and the
    check run again until `array_list.lus` and `examples/lend.lus`
    pass: three things had to be written, one of each kind. U11 is
    closed, and so are U12 and U13: `lend` passes, and `array_list.lus`
    and `examples/lend.lus` are off `OWED`.
  - U11, defaults. Closed. 811, LUS2002 at the body of `step`; `part =
    1` written on `Give` took it off. Read to its cause, it was no
    error said early. `Give` and `Get` each leave `part` to its default.
    The result of `step` asks `Get` and is left to the default of its
    `part` (U4), its moves kept on that binder alone; its mend reads
    the cell `give`, whose `part` is the other. The request for the
    kept part reads the claimed access and presses it (tokens.md, A
    request that waits), which gives the one default the moves were
    kept on; taken up, the moves read the other open and waited again
    inside their place. That place's statement was settled before its
    value was known, and the entry that stood for its value was never
    solved: LUS2002 where the definition ends. Lean gives one default
    instance and resumes what it woke, and the text needs that order
    (`state: A.State(instance)` is answered by its token after `A`'s
    default, before `instance`'s), so the defaults stay one at a time.
    Built so: a request left to the defaults of its statement waits on
    every such binder its answer reads, those of its type and those of
    the tokens of its head in scope (`lib.rs`, `defaults_read`); its
    claim presses each in turn, and its moves are taken up only once
    none is open (`waiting.rs`, `TokensStep::waits_still`;
    `luminus_checker`, `steps.rs`, `drain_since`). Program:
    `tokens/a_request_waits_for_each_default_it_reads.lus`. Not built:
    moves taken up that wait again inside their place for another cause
    still leave that entry unsolved (the owed comparison of the entry
    with the raised value waits on the entry alone, `unify.rs`,
    `owed_compared`); no program shows one.
  - U12, the judgment of a capture. Closed. 811, LUS4028, `held`
    captured by `step`. The part not decided was `A.Owned(instance,
    buffer, 1)` of the field `allocation` of `ArrayList`, under the
    binder `buffer` of its tuple type. `A.objective` (a field of the
    record `A`) and `owned_objective` answer it, each a fact over
    parameters. proofs.md, Objective: "on ... an application of a
    variable or a projection ... a fact `Objective` in scope answers".
    Read to its cause: each giver of facts marked whether a fact was
    over parameters, and the facts of a lambda's scope (`facts_among`)
    were all marked over none, so a fact of function type answered
    nothing there, while the checker's index marked them by its own
    lookup. The mark is gone: a fact is given by its type alone, and
    the one reader of facts (`judgment.rs`, `fact_answering`) reads off
    the type whether it is over parameters, as Lean and Rocq read a
    local instance of Π type by its type. Program:
    `judgments/capture_by_a_fact_over_parameters.lus`.
  - U13, the cut by range. Closed. 806 and 815, LUS4001, `_._._` and
    `(element).right`, each an empty range left over. `right` asks the
    range from `S(I)` of `tdiff(tdiff(CAP, I), 1)` cells, and the tail
    from `I` was cut at `tdiff(S(I), I)`, an atom to conversion
    (theory.md, Arithmetic: "Anything else is an atom"), so the piece
    left held `tdiff(tdiff(CAP, I), tdiff(S(I), I))` cells, which `cut_by`
    compared with the count asked by conversion alone and cut again. Two
    readers of one edge, one narrower. Built so: the offset of one edge
    from another is written as the number it is where the two are one
    linear form but for their constants (`relation.rs`, `difference`,
    through `linear_difference` of the one reader of numbers), so the
    count a cut leaves converts with the one a program writes of the same
    cells; and `cut_by` decides each edge by the one reader of two edges
    (`same_number`), as the comparison of two steps does; an edge whose
    decision waits where the moves are written is cut, as an edge not
    proved the token's (`edge_of_token`). Where the end
    asked is the token's only by arithmetic, at a count written
    otherwise, the piece is not of the type asked, and it is LUS4008, as
    two addresses of two types are (below, Refused where the text
    accepts). VeriFast decides each edge of a split of an array chunk by
    its prover (`definitely_equal`, `assertions.ml`) and Silicon whether
    a chunk is used up (`chunkDepleted`); here the count also stands in
    a type, so it must be written as conversion reads it. Program:
    `memory/range_after_the_first_cell_of_a_token.lus`.
  - Beside it, not of `lend`, closed: 492 in `resize_to` said LUS4008
    from `2e30274d7` on. That fix asks, for a token the shell names that
    a use spent, the token that converts with it, and asked it at the
    type the field had at the cut, at the old `buffer`. K2 had the
    second mend ask the same field at its type in the record of the
    fields as they are, at `to`. Where a field before it changed, the
    first is a request at an address no token stands at, and the access
    at `to` is in doubt there. A field's type names only the fields
    before it, so the named token is asked only where each of those
    holds what the shell's content has; otherwise the first mend is not
    taken. Both now ask one reader (`mend.rs`, `token_in_field`), which
    finds the token or builds it as a request does. Program:
    `memory/mend_reads_a_field_at_the_type_the_fields_before_it_give.lus`.
- `arc.lus` and `arc_shared.lus`, read to causes after Q. `arc.lus`
  failed at 414, 724, 1107, 1130 and 1257, and fails at 724 and 1257
  since V and X; `arc_shared.lus` at 41 and,
  through the root, at 724 and 1257. Each line was reduced to a small
  program and read to the function that says it. Every line is accepted
  by the text: none is a correction of the library.
  - V. 414 (`dropping_handle_decrements_count`), LUS2002 "cannot infer
    `q`": `weigh(count)` leaves out `handle: Handle(id, q)` and `q`, and
    the handle in scope would answer with `q` fixed by unifying the two
    (tokens.md, The search). The hypothesis `more: 1 < handles` is
    what differs: the scope reads it as a contradiction. `1 < n` is
    `NaturalLessOrEqual(2, n)`, a `match` on `n` whose `.Zero` is `Empty`
    and whose `.Successor(n1)` unfolds to the same `match` of the same
    body, at `n1`. The walk of what can be built (`luminus_rules_conversion`,
    `walk.rs`, `branch_answer`, and `walk_branches`, `again`) takes an
    arm that is a case of the same term at the same cursor for "the same
    case again" and drops it; `same_term` compares the term and its
    block, not the environment, so the recursion at another argument is
    dropped, and `across` over the arm left, `Empty`, says `Never`. The
    index of hypotheses keeps the binder as never built (`unify.rs`,
    `never_built`), the search answers `Found::Refuted(None)` in one
    lookup (`find_among`), which takes no token and fixes no open
    argument, and `q` stays open. theory.md, Rules, rule 5: "a type that
    waits on [a variable] alone is not shown to have no value"; here it
    waits on `n`, a binder, and the answer should be `Waits`. Any bound
    that needs two unfoldings shows it (`2 <= n`, `1 < n`, `3 <= n`);
    one does not (`1 <= n`, `0 < n`). With a real contradiction in
    scope the request passes. Small, accepted by the text, LUS2002 at
    `take()`:

    ```
    external Tok: function (q: Natural) -> tracked Type;
    external take: tracked function (q: Natural = _, t: Tok(q) = _) -> (t: Tok(q));
    f = tracked function (n: Natural, more: 2 <= n, q: Natural, t: Tok(q)) -> (t: Tok(q)) {
        take()
    };
    ```

    The same answer makes the rules accept what the text refuses. The
    count reads a path that holds a value of a type never built as ended
    (rule 5), so a token used once is dropped and nothing is said: `f`
    passes and `g` is LUS4001, though `2 <= n` holds at `n = 2`:

    ```
    Tok = tracked type { Made };
    f = tracked function (n: Natural, more: 2 <= n, t: Tok) -> Unit {
        .()
    };
    g = tracked function (n: Natural, more: 1 <= n, t: Tok) -> Unit {
        .()
    };
    ```

    The `match` on `more` with no branch is LUS2013 still: that rule
    reads the constructors, not this walk. 440 and 453 call `weigh` the
    same way and pass only because a later statement fixes `q` (`same =
    all`, the `cut` at `.Units(0, q)`). Not O: O is a projection of an
    open binder that no reader types (LUS2001); here the request is
    never searched.

    Closed. An arm that is the same case again is not followed; over a
    scrutinee no builder chooses it now answers as a case that waits,
    as the case already did where the walk met it again at its start
    (`walk.rs`, `walk_branches`, `Arm::Again`), so no arm unread says
    `Never`. Agda's `checkEmptyType` answers "don't know" where a split
    is blocked, and Lean refutes a hypothesis only where its cases
    close (`elimEmptyInductive`). 414 passes. Program:
    `matching/waiting_on_a_variable_is_no_contradiction.lus`, the token
    dropped under `2 <= n` refused and the request under it answered.
    One program of the nets moved, `tokens/used_where_no_value_reaches.lus`,
    which rested on the hole (V2).
  - V2. `tokens/used_where_no_value_reaches.lus`, `contradicts`, LUS4018
    at 27 since V. Its mark is right: `small: n < 3` and the `.Yes` of
    `decide(3 <= n)` contradict by decided arithmetic, so the branch is
    reached by no value and the token its `puts` used is in hand after
    the `match` (tokens.md, Where the hypotheses contradict). It passed
    only because the walk read `3 <= n` as never built, so the branch
    was one "of a constructor never built" (`matching.rs`,
    `unreached_branch_begins`). Now the meeting reads the end as refuted
    (`meetings.rs`, `reached`, `Reach::Refuted`) and writes the
    refutation once it is decided, after its last path, in a part walked
    later that the end placed: its events are logged after the branch
    ended. The replay reads a record where it is placed; the search's
    index of the path reads the log in the order it was written, so the
    branch returned for it, and the use of `effects` in `.Yes` counts
    after the `match`. A refutation the body writes itself is read since
    `LoggedEvent::Placed`
    (`tokens/a_branch_its_body_refutes_leaves_no_token.lus`); one a
    meeting writes later is not. What would serve: the index read a
    record walked later where it is placed, as the replay does, or the
    meeting write the refutation of an end it reads refuted where the
    end stands. Not built.

    Closed by the second: an end whose hypotheses contradict gives its
    refutation in `met`, where it stands, at the result whatever it
    comes to (a `match` with no branch takes any motive), not as a step
    that waits for the meeting; `give` meets none. The index reads it as
    it reads a body's own (`LoggedEvent::Placed`). The text asks this
    order: "an end no value reaches gives the refutation, and its path
    ends there". The index still reads no part walked later where it is
    placed; no part walked later ends a path now. 27 passes.
  - W. 724 (`get`), LUS4001 "`_` is used once, and is used here
    again": `arc.block.value` cuts the access to `arc` by field, and the
    shell's piece `Parts(...)` comes into scope with no name, `_`. The
    read of `value` takes its field `_.1`, the access to the value, and
    gives it back as a new local; the mend of the access at the end of
    the statement then asks `Parts(...)` and takes `_` whole. tokens.md,
    Candidates, and Building: a value one of whose fields a use took is
    no candidate whole, its other fields are, and the tuple is built
    from `_.0` and the access the read gave back. The search's index of
    the path (`luminus_checker_state`, `path_index.rs`, `spent_after`)
    reads a use as spending the asked path only where the fields it read
    are a prefix of that path (`read.len() <= path.len()`), so a use of
    `_.1` does not spend `_` asked whole; the count reads it as a use of
    `_`, and refuses the second. Read with `luminus dump core` on the
    small program. With the access alone in the tuple, the same read
    says LUS4018 at the result instead; not read. Small, accepted by the
    text, LUS4001 at 13:

    ```
    (Pointer, Access, Part) = std.memory;
    (Seen) = std.atomic;
    (Name) = std.logical;
    Pair = type { (count: u64, value: u64) };
    Parts = function (block: Pointer(Pair), id: Name, value: u64, q: Part) -> tracked Type {
        (seen: Seen(block.count.pointer, id, q), access: Access(block.value.pointer, value, part = q))
    };
    Handle = type (value: u64) {
        (block: Pointer(Pair), id: Name = _, q: Part = _, parts: Parts(block, id, value, q) = _),
    };
    get = function (value: ghost u64 = _, h: Pointer(Handle(value)), held: ghost Handle(value) = _, access: Access(h, held) = _)
        -> (got: u64, access = _) {
        (got = h.block.value)
    };
    ```

    Not built; where it stands. Asking the whole spent where a use read
    a field below it (`read` a longer path than the one asked) is not
    enough alone: a use that reads a field copied out of the record,
    `h.block` of a `free` pointer, does not spend the record for the
    count, which weighs each part by its class (`luminus_rules_use_count`,
    `replay/uses.rs`, `used`, `held` over `using.parts`), and the index's
    log of a use carries no class. One reader would give the index the
    class of the part a use took, as the count reads it, or have the
    count say which locals a statement spent.

    Closed, two causes. (1) The index gives a use the class of the part
    it took, read as the count reads it: `LoggedEvent::Projected` carries
    the type and the mark of the field, and a use of a part below the
    path asked spends it where `held` of that part, from `held_local`
    through each field, is once (`path_index.rs`, `spent_after`). A use
    of `_.1` spends `_`; one of `h.block` of a free pointer spends
    nothing. rustc keeps one source for what was moved by path
    (`rustc-dev-guide`, move paths): a move is recorded only where the
    operand moves, decided once from its type, and a path counts moved
    where it, a parent or a child was
    (`find_in_move_path_or_its_descendants`); here the class is that
    decision, asked of the count's own function. The questions of the
    index wait where a class waits (`Stopping`). Program:
    `tokens/a_record_a_use_took_a_part_of_is_spent.lus`. (2) Then LUS4018
    at the result: the mend had no token for the piece `parts`, since the
    one the shell names was spent. memory.md, The mend: a token holds what
    the shell's content has where it is the one the shell names. A tuple
    built from `_.0` and the access the read gave back converts with `_`
    (theory.md, Eta; `Access` has one value), so it is that token. The
    mend asks such a token where the named one was spent, found or built
    as a request is, in an attempt taken back where what is found does
    not convert with the named one (`mend.rs`, `rebuilt`). `Seen` has no
    `OneValue`, so the test of one value does not serve. Program:
    `tokens/a_token_rebuilt_from_its_parts_is_the_one_the_shell_names.lus`.
  - X. 1107 and 1130, one cause, in the tracked lambda `step` of
    `one_less`: LUS4001 "`.Last` is erased" and "`.Dropped(rest = mine
    + before)` is erased, and is used here where a value must exist".
    Each is in the arm `.Dropped`, where the constructor's `parts` is
    the join of the piece at `rest` with the gift at `mine`; the arm
    `.Whole` beside it needs no join and passes. A join or a split the
    search writes in a tracked function fails so (an `Access` split into
    two halves too), and passes in a function that runs. The move is a
    call through
    the field `join` of the instance of `Fractional` at the token's
    former (`luminus_checker_tokens`, `moves.rs`, `moved_through`): the
    instance is bound in front, then its field is written
    (`checked.rs`, `field_written`) and called (`called.rs`,
    `call_written`). The subject of the call is announced only in
    `call_written`, after the callee was written, so the use of the
    instance is logged under no callee and the count reads it as a
    value (`luminus_rules_use_count`, `replay/uses.rs`, `used`). In a tracked
    function every binder of the body is held as a field of a `tracked`
    value (theory.md, Functions, "is tracked"), so the instance, of a
    `free` type, is held `ghost`, and a value held `ghost` used where a
    value must exist is `ErasedUsed`. Outside a tracked function it is
    held `free` and passes. Written by hand, `joins.join(...)`, it
    passes: the walk announces the callee's subject before it walks the
    callee. The same text says a tracked function held `ghost` is still
    called ("a value of it is called where code runs"). Small, accepted
    by the text, LUS4001 at 4:

    ```
    (Pointer, Access, Part) = std.memory;
    f = tracked function (at: Pointer(u64), v: u64, mine: Part, rest: Part, piece: Access(at, v, part = rest), gift: Access(at, v, part = mine))
        -> (got: Access(at, v, part = mine + rest)) {
        (got = _)
    };
    ```

    Closed. `moved_through` announces the call and its field before it
    writes the instance, as the walk does, and gives them to the writers
    of a field and of a call that take a subject announced before
    (`checked.rs`, `field_written_under`; `called.rs`,
    `call_written_under`). 1107 and 1130 pass. Program:
    `tokens/moves_in_a_tracked_function.lus`, a join and a split. The
    other writers of a field and of a call (`field_written`,
    `call_written`, about fifty callers) still announce the subject after
    the part they are given was written; where that part is a use of a
    local held `ghost`, the same error would follow. None is known to.

  - Y. 1257 (`drop`), LUS3001 on `count_rule_is_never_held: function
    (any: u64) -> rule(any) != .Held`, asked of `count_rule`. proofs.md,
    Decided equality, Inversion: `phase_of` is "a definition whose body
    is a `match` on one parameter, each branch giving a distinct head",
    so `phase_of(e) == .Held` is refuted; and `count_rule(x)` converts
    with `phase_of(x == 0)`. `phase_of(x == 0) == .Held` is proved, by
    cases on `decide_fixed_integer_equal(x, 0)` taken over by a variable
    (`luminus_checker_search`, `cases.rs`, `generalized`).
    `count_rule(x) == .Held` is not: the walk for what to split (`waited`)
    finds the same scrutinee through the weak head of `count_rule(x)`,
    but the hypothesis is read over the variable by quote
    (`luminus_rules_writer`, `proof.rs`, `over_variable`), where `count_rule(x)`
    stays a call and holds no occurrence, so nothing is read over the
    variable and the split is not taken. The arithmetic is then asked
    `Empty` and fails. The hypotheses `0 < natural(count)` the message
    names are not read by it. Small, accepted by the text, LUS3001 at the
    `_`; with `h: phase_of(x == 0) == .Held` it passes:

    ```
    (Phase) = std.atomic;
    phase_of = function (value: u64 = _, zero: Decision(value == 0)) -> Phase {
        match zero {
            .Yes { .Final }
            .No { .Open }
        }
    };
    count_rule = function (value: u64) -> Phase {
        phase_of(value == 0)
    };
    f = function (x: u64, h: count_rule(x) == .Held) -> Empty { _ };
    ```

    Not built; where it stands. The two readers: `waited` reads each part
    at its weak head, so it meets the scrutinee inside `count_rule(x)`;
    `over_variable` writes the hypothesis back by quote, which keeps
    `count_rule(x)` a call. One reader would read the hypothesis over the
    variable at the weak heads `waited` read it at, so what was found
    split is what is taken over; or `waited` would read only what quote
    keeps, which would leave `count_rule(x)` unsplit. The first is what
    the text asks (proofs.md, Cases: "each hypothesis that reads `e`").

    Closed for a binder the goal opens, which is 1257's shape: the goal
    is `function (any: u64) -> rule(any) != .Held`, so `h` is a binder
    of the goal, not of the scope. Three parts, one cause. `waited` keeps,
    for each scrutinee that is no variable, the root it was found from
    and each value on the way with the weak head it read
    (`Waited::Value`); `over_variable` writes those values as those weak
    heads (`quote_abstracting`, `through`; a weak head asked again is a
    new value about one time in five, so the walk's own are kept), for
    the root alone and only where it is a binder the goal opened. A case
    whose value taken apart is the scrutinee abstracted is written over
    the motive's binder, not over its sequence's variable
    (`quote.rs`, `of_neutral`): there `x == 0` stands before it unfolds.
    And where the decider read atoms, the binders the goal opened that it
    did not read are walked after them (`split`, from the counterexample's
    hypotheses), as the doc of `Refutation::read` says ("where a proof by
    cases looks first"). Program:
    `propositions/cases_on_a_value_a_call_unfolds_to.lus`.

    Still refused, accepted by the text, no program owed: the same with
    `h` a parameter of the scope (`f = function (x: u64, h: count_rule(x)
    == .Held) -> Empty { _ }`). Read so, a fact of the scope as
    `Filled(q)` is split at what its definition unfolds to, `rep_cells`
    of each tail, and `memory/filled_by_field.lus` runs the budget of
    splits out where it says LUS4005. It wants the rule `Within::made`
    keeps for variables ("not of what a recursion unfolds to") applied to
    a value taken over; a first try did not end the splits.
  - Then 1267 (`drop`), LUS4020, hidden until now behind 1257: `one_less`
    asks `seen: At(Seen(block.count.pointer, id, mine), here)` with `id`
    open, and two tokens answer, `At(Seen(...))` and `At(TurnOf(...))`,
    whose `TurnOf` is a `match` on `count_rule(after)` that waits.
    tokens.md, The search: "one that unification cannot tell yet, as a
    call that waits, answers as well, so the call names the token it
    means". So the text refuses `drop` as written: it now names the Seen
    the instruction gives (`seen = seen_written`). What the text could
    decide instead: a candidate whose argument is a `match` that waits,
    every branch of which has another former (`Turn`, `Unit`), does not
    answer. Beside it, `matching` holds two declared formers of two
    members in doubt (`data_member` counts no `external`), where the
    text says "a candidate whose argument has another former ... does
    not answer"; no program needs it yet.
  - Z. `arc_shared.lus` 41, LUS4001 "`_.state` is used once, and a path
    ends without using it": `arc.drop` gives back a `Heap` that nothing
    takes, and `close_heap` takes the one `open_heap` gave. `drop`
    declares `state: Heap = _`, which memory.lus means as
    `Heap(heap_instance)`, its default; the checker holds it as
    `Heap(arc.name)` (`luminus dump core`). So the `Heap` in scope does
    not answer the request at the call, and the search builds one
    (`Found::Built`). The `instance: Name` the type leaves out is filled
    by the hypothesis stage (`luminus_checker_tokens`, `stages.rs`,
    `hypothesis`) with the innermost `Name` in scope, before its
    default. syntax.md, A proposition left out: "A type that takes no
    value, as `Natural` or `List(T)`, is data and never searched";
    `Name` is `external Name: ghost Type` and takes no value. Two readers
    of one question disagree: `is_fact` (`luminus_rules_conversion`,
    `equality.rs`) asks that a declared former take a value, so `Name` is
    no fact, and the fact's route, with its LUS4020, is not taken;
    `found_in_scope` (same file) takes every `external` of class `ghost`
    as looked for in scope, so the stage reads `Name` as a proposition
    and takes the innermost that converts, without error where two
    differ. Small, accepted by the text, LUS4001 at `pass(r = r)`; any
    binder `n: Name` beside `state: Heap = _` gives `Heap(n)`:

    ```
    (Heap) = std.memory;
    (Name) = std.logical;
    (Event, Effects, open_heap, close_heap) = std.effects;
    R = type { (name: Name, x: u64) };
    pass = function (r: R, state: Heap = _) -> (state = _) {
        (state = _)
    };
    g = function (done: List(Event), effects: Effects(done), r: R) -> (effects: Effects(append(_, done)) = _) {
        open_heap();
        pass(r = r);
        close_heap();
        (effects = _)
    };
    ```

    Closed. `found_in_scope` asks of an `external` what `is_fact` asks,
    that it take a value, so `Name` is data, never searched, and the
    `instance` of `Heap` takes its default. 41 passes. Program:
    `propositions/data_left_out_takes_its_default.lus`.

    `luminus check` says LUS4018 at 61 too, and the net does not: the
    command checks no build, so `main` holds no `Mask` of its thread
    (`luminus_rules_typing`, `main_type.rs`), and `new` finds none. The net
    builds an example, and is the authority.

  **The grouping.** No two of the five causes are one: X is two lines of
  one cause, and each other line is a cause alone.

  - One question read by two readers, one narrower or wider than the
    other: W (the path index and the count, whether a use of a field
    spends the whole; the family of A and P before it, both in
    `path_index.rs`), Y (`waited` and `over_variable`, where a
    hypothesis reads a scrutinee) and Z (`is_fact` and
    `found_in_scope`, whether a `ghost` external is looked for in
    scope). Three lines, three pairs of readers, three fixes.
  - A step that meets what it cannot follow and gives a default in
    place of a wait: V, the arm met again dropped where it should answer
    `Waits`. One line. Its answer is unsound beside it: a token dropped
    under such a hypothesis is accepted.
  - Alone: X, the moves of the search write a call in another order than
    the walk writes one, so the count reads the instance as a value. Two
    lines. Kin to the first family, but a writer, not a reader.

  None is a request whose open argument is not unified with the token
  found: at 414 the request is never searched, so O stays a cause of its
  own. None is a part read late that stands as a new value (M2).

  To take first: V, since the rules accept a program the text refuses,
  and the fix is in one walk of the rules (`walk.rs`), which every
  property of a type reads, so it may move other programs. Then X: one
  cause, two lines, and every join or split the search writes in a
  tracked function meets it; the fix is local to `moved_through`.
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

**D, closed.** A decided goal is closed, and wrote each local with a
value as that value, so a call in it that asks how its site holds a
local was judged again where no local stands: `held_bounded(at)` was
refused (LUS4005), and a look at the access of `cell` took a binder of
the goal held `ghost` (LUS4021). Now a call of `held` or of a tracked
function (a look) that names no binder the goal opens is a binder of the
goal of its own, of the call's type, placed before the first binder whose
type writes it, and the term is applied at the site to the call, which is
judged there (`luminus_rules_writer`, `writes.rs`, `closed_decided`;
`luminus_rules_typing`, `quote.rs`, `LiftedProofs`). Both judgments are the
same wherever they stand after the locals they read: a local is in hand
by how it was bound, and an erased look is judged at the last of its
tokens' bindings ("It stays true once its tokens were held together").
Programs: `memory/a_local_of_a_hole_is_in_hand_in_its_goal.lus`,
`memory/a_look_in_a_value_is_judged_at_its_site.lus`, and
`memory/an_address_moved_back_to_its_own_number.lus`, which also holds
the part `written_fitted` dropped (PartDropped). `tagged.lus` checks.

How it was chosen: a binder of the goal that takes a value in hand (the
bit `Binder::in_hand`, Idris2's multiplicity on a lifted binder, QTT's
grade) was built first and taken out. It answers `held`, but a look is
judged of a set of tokens, which no binder stands for: the call would
have needed which binders each look took together, a table only this
reads, or one look at all the tokens given, which refuses what the text
accepts. The calls are lifted as Lean's `abstractNestedProofs` lifts a
proof, for another reason: here a proof is judged where its locals
stand.

What stays, with no program that needs it: a call judged at its site
that names a binder the goal opens, as a look whose content is the
parameter of a function inside a value, is written in the goal and
judged there. Lean lifts such a proof whole, closed over the inner
binder too, a binder of function type given at the site a function of
it; a look judged so inside a function at the site reads the same
tokens born before it, so the text allows it. The checker writes none:
the calls it writes inside a function, as the proof of `not_null` of
`with_address`, name only locals of the site.

A third reading, not built: the decided term holds its arguments, and
its goal is typed with its binders bound to them, so every judgment of
the goal reads the site's locals and nothing is lifted. It changes the
form `Decided` in every reader (terms, bytes, evaluation, quote,
conversion, the rules). Worth building if a third judgment that reads
the site appears in goals, or if lifting is met at a cost a count shows.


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
the proof of a cast it wrote (`luminus_checker_goals`, `view.rs`,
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
(`luminus_rules_conversion`, `checked.rs`, `ComputedArgument`): the argument
of a `Type` binder or of a binder of a family of types is computed up
to the variables of the program it mentions. The rule of a call enters
it in a standing of its own (`Computes::UpToVariables`), whose end reads
a variable of the program, and a call stopped only at one, as erased
(`luminus_rules_use_count`, `constant.rs`, `stuck_up_to_variables`; `closed.rs`).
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
and only quote writes one over binders (`luminus_rules_typing`, `quote.rs`,
`quote_closed`). What it needs: the walk of the copies, at the top,
keys each copy by its values written over a binder for each such
variable in the order met, which interning makes one term for one
shape, and walks it at a new variable for each, which no copy gives a
value.

## 21. Closed

A rule of a goal with no binders is proved by its lemma's call: the
writer gives a call of no value beside the callee itself
(`luminus_rules_writer`, `applied.rs`, `called_on`), and the search applies a
lemma that is a function through it (`luminus_checker_theories`,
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
(`luminus_checker`, `definition.rs`, `definition_of`; `luminus_rules_typing`,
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

Thirteen programs faulted. Nine pass now, and the others fail for what
their row says, with no fault (`fix/faults-wait`; `array_list`, group
16, U1). Here what else each says.

| Program | Besides the fault |
|---|---|
| `examples/table.lus` | passes (group 16, I) |
| `library/arc.lus` | group 16 (its line of group 4, 667, is closed). No fault now. At 414 a binding by a pattern on `said: With(handles, out, q)`, whose `q` the call before, `weigh(count)`, left open. Its `handle: Handle(id, q) = _` is `logical.Token(counts, id, .(.Free, .Units(0, q)))`, answered by the search where the call is written (no LUS4018 there, and the stage of tokens at the end of the statement never sees it), from the enclosing `handle` of the same type at `q`; yet `q` stays open after it, so the request is answered without its open argument unified with the token's (tokens.md, The address: an argument a request leaves open "is found as any argument left open, from the candidates whose other arguments answer"). A request of the same shape whose former is a `type` of the program, not a `logical.Token`, is answered with its open argument fixed, so the cause is in how the search reads the part of a token of a resource algebra; not read further. A binding reads what its split reads where its statement ends (syntax.md, Unification), so it says LUS2002 for `q` at 413: the wrong message for a program the text accepts, since the search should fix `q` from the token it finds; it stands for this defect of the search |
| `library/array_list.lus` | group 16, and what groups 9 to 11 above say of it |
| `library/linked_list.lus` | passes |

The certificate checks, in every check, each answer the search's choice
of a token rested on (`path_spent_for_choice`) against the replay.
Nothing parts in the programs as written, nor in the meetings a whole
run makes (1,499 of 107,010). The questions of the index the search
reads otherwise are not checked: `spent`, `spent_before`,
`spent_through_field`, `opened_into_names`, `on_the_path` and `bound_at`
(`luminus_checker_state`, `path_index.rs`). No program shows one of
them parting from the count.

### Where the certificate parts, in every meeting

The closing run on `ed180db69` (`tunings=all pairs=all`, 24 minutes)
said `meetings: 788 programs, 108304 checks, 303 failed`. 235 of them
were one fault, in 19 programs: LUS9003, "the search answered whether
this token was spent here otherwise than the count of the finished
statement reads it". 145 had one cause, which the certificate now reads
(a part walked apart that comes to be placed nowhere holds nothing
counted: `luminus_rules_use_count`, `answers_due`;
`tests/matching/an_address_matched_in_each_row.lus`). 90 are left, in
15 programs, 6 checks each, and the count is right in each: the search's
index reads the log in the order it was written, where the count reads
it in the order of placement (`scratchpad/structure/designs/one-account.md`).

| Cause | Checks | Programs |
|---|---|---|
| B. A `match` the moves put in front begins in the record of a part and ends in the record it is placed in: the index folds each record alone, closes the inner `match` too early, and reads both rows of the outer one as rows that never return | 84 | `memory/`: `mend_after_a_write_through_a_field`, `fields`, `paths`, `full_of_a_cell_read_off_an_append`, `index_through_a_dependent_field`, `views`, `index_record`, `some_type_cells`, `packed`, `full_variant`; `tokens/`: `search`, `instance_at_a_field`, `opened_not_full`, `a_token_rebuilt_from_its_parts_is_the_one_the_shell_names` |
| C. The mark of a part walked later is compared with a use by its number in the log, not by where its record is placed | 6 | `tokens/an_address_fixed_later.lus` |

B, from `memory/fields.lus` (`scratchpad/structure/one_account/match_in_front_across_records.lus`):

```lus
left_of = function (at: Pointer(Pair), value: ghost Pair, held: Access(at, value, part = _)) -> (got: u64, held = _) {
    match meeting_where() {
        .Here { match meeting_where() { .Here { (got = at.left) } .There { (got = 0) } } }
        .There { match meeting_where() { .Here { (got = at.left) } .There { (got = 0) } } }
    }
};
```

LUS9003 at `held = _`: the search says `held` is not spent, the count
says each row spent it. C is
`scratchpad/structure/one_account/mark_before_a_use_of_its_record.lus`.
On `pairs=all`, `matching/` fails 0 meetings, `memory/` 120 and
`tokens/` 38: B and C, with the older faults below. One program alone,
in seconds: `cargo test -p luminus_cli --test programs -- pairs=all memory/fields.lus`.

The other 68 failed meetings are older than the certificate and say an
error where the program as written has none: LUS4008 56
(`memory/range_after_the_first_cell_of_a_token.lus` 18,
`memory/mend_named_by_a_field.lus` 14, `memory/array_cut.lus`,
`memory/mend_of_a_range_moved_into_a_larger_block.lus` and
`tokens/a_written_entry_reads_a_binder_a_token_fixes.lus` 8 each, half
of them `through-loop`), LUS4001 6 (`memory/binders.lus`) and LUS2002 6
(`memory/mend_named_by_a_field.lus`).

The same run says `programs: 875 programs, 4 failed`, each failing
under a tuning since before `3cb883762`. `library/array_list.lus` and
`examples/lend.lus` pass since Order 1, where the steps one solution
wakes are taken in the order they waited under every order of `Woken`
(`scratchpad/structure/designs/order.md`, 4).
`examples/lanes.lus` and `examples/tagged.lus` pass the
budget `steps` with no shortcut, no collection and the smallest stacks.

## The cost of a check with no shortcut

The whole run checks each program of `tests/` with no shortcut, no
collection and the smallest stacks. On most programs that costs about
five times the check as written. On four it is the costliest piece of
the run, 35 to 75 s beside the other threads. Instructions alone, the
base of the library (28.4G) taken off:

| Program | As written | No shortcut | `stuck` alone off |
|---|---|---|---|
| `concurrency/region_operations.lus` | 4.7G | 353G | 224G |
| `memory/an_address_moved_back_to_its_own_number.lus` | 54G | 310G | 113G |
| `loops/call_taken_up_late.lus` | 9.0G | 200G | 11G |
| `memory/mend_at_what_the_statement_asks.lus` | 5.4G | 128G | 6.4G |

Neither collection nor the stacks moves these counts: the shortcuts
carry them. `region_operations`, 110 lines, costs 48 times its check
with `stuck` alone off: a neutral found to open no further is opened
again at each comparison that meets it, so the plain path that shortcut
stands for repeats the same opening. `an_address_moved_back`, 33 lines,
costs 54G as written, where decided equality fits the moves of its law
to their binders for five holes. Each of its meetings under
`pairs=all` costs 50 to 100 s where another program's costs under
0.2 s, and the twelve costliest pieces of `memory/` are all its: the
folder takes ten minutes where `tokens/` takes three. Not read further.

## Kept out of every run

`OWED` (`luminus_cli/tests/runner`) keeps out no program: none passes a
budget of the default limits.

`examples/floating.lus` and `examples/error.lus` pass: what a rule that
compares computes of a declared call is kept in the cell of the node
that holds the call, for as long as what it read holds
(`luminus_rules_conversion`, `equation.rs`, `kept_value`). `examples/lanes.lus`
passes: a goal asked again under its own rules in its scope is not asked
(`luminus_checker_theories`, `conditional.rs`, `asked_further_out`), a
condition of a rule is asked of the procedures and the goal is split on
what it waits on (`cases.rs`), and a step that read a refinement is kept
in its cell until the refinement ends (`luminus_values`,
`Region::keep_step`).

## What reached `system.lus`

`library/system.lus` passes, and the two programs kept out because they
reach it are checked in every run. `loops/server_read.lus` and
`library/stream.lus` pass.

## Refused where the text accepts, with no program yet

Run as written here, each at `8053e4ee6`.

- A range from an offset that is no 0 filled by a call with an array of
  its own, then the whole asked back: LUS2001 at the mend (LUS3001
  before the mend cast its pieces at the lists), where memory.md, At an
  index, mends it. The pieces are cut at `truncated_difference(from, 0)`
  (`sliced.rs`, `relation::difference` of the first cell), and neither
  `take(from, cells)` nor `drop(count, drop(from, cells))` is decided
  equal to its cut of the content mended, which reads `length(take(
  truncated_difference(from, 0), cells))`. Run at the commit that
  closed `stream.lus`; not read further.

  ```
  external filled: function (n: Natural = _, at: Pointer(Array(u64, n)), before: ghost Array(u64, n) = _,
      held: Access(at, before) = _) -> (after: ghost Array(u64, n), held: Access(at, after));
  later = function (n: Natural = _, at: Pointer(Array(u64, n)), cells: ghost Array(u64, n) = _,
      held: Access(at, cells) = _, from: u64, count: u64, within: from + count <= n = _)
      -> (after: ghost Array(u64, n) = _, held: Access(at, after) = _) {
      (piece) = slice(at = at, from, count);
      filled(at = piece);
      (after = _, held = _)                              // LUS2001
  };
  ```

- A range asked that ends where the token held ends, at a count the
  cells left are only by a hypothesis: LUS4008 at the request, "the two
  are not of one type", where proofs.md, Equal types, casts along the
  equation of the two counts. Run at `9e8f389db` with the fix of U13. The
  count stands in the type of the range and of its content, so the
  piece would be cast along a family over the count, which no cast the
  search writes reads; a direct request of a range at such a count says
  the same (`request.rs`, `decided`).

  ```
  rest_named = function (n: Natural, at: Pointer(Array(u64, n)), i: Natural, m: Natural, sum: .Successor(i) + m == n,
      c: ghost Array(u64, truncated_difference(n, i)),
      tail: Access(at_offset(at, i, count = truncated_difference(n, i)), c)) -> Unit {
      consume(at = at_offset(at, .Successor(i), count = m));   // LUS4008
      consume(at = at_offset(at, i, count = 1));
      .()
  };
  ```

- A turn of a loop that ticks a log of the program's own monoid and
  then calls `spend`, whose result's type is `Tally(add(count, spent))`
  over its own field `spent`: LUS2001 at the call of the loop, where
  syntax.md, Where paths meet, Logs, accepts it. Probed at
  `fix/log-join-in-a-loop`, over the declarations of
  `loops/log_of_its_own_in_a_loop.lus`. The index is held as the calls
  `add(add(add(count, p), .More(.Nought)), s)`, and `as_join`
  (`log_entries.rs`) makes `add(a, s)` again over its arguments, which
  does not convert with the index though both print the same: one term,
  two values by when and where it was evaluated, the binding of the
  result opening to a projection of a call of an `external`, no piece
  of a variable (the class of the defect fixed for an unknown,
  `luminus_values`, `evaluate.rs`, `waits_by_its_list`). Not read further.

  ```
  external spend: function (count: Count = _, tally: Tally(count) = _)
      -> (spent: Count, tally: Tally(add(count, spent)));
  // in the loop of `counting`, in place of the second `tick();`:
  spend();
  ```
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
  with no proof (`luminus_rules_conversion/src/equality.rs`, `fields_row`), which
  quote cannot write back (`luminus_rules_typing/src/quote.rs`).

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
- A loop that carries an access to an array with its content as an
  invariant, and writes a cell of it, while another token is carried
  beside it: LUS9003 at the exit `.No { }`, "what the compiler reads at
  `luminus_checker/src/meetings.rs:1719` is malformed". The end of the
  meeting of the exits is given (`Step::Meet`, `meetings.rs`, `give`)
  once the type it waits on is solved, and here something solves that
  type before the meeting is decided. Without `record`, or without the
  write, it says what the text says. Not read further.

  ```
  m = function (n: Natural, pair: Pointer(Pair), places: ghost Pair, record: Access(pair, places),
      bytes: Pointer(Array(u8, n)), cells: ghost Array(u8, n), data: Access(bytes, cells))
      -> (record: Access(pair, _) = _, data: Access(bytes, _) = _) {
      loop turn (now: ghost Array(u8, n), data: Access(bytes, now)) {
          .Yes = 0 < n else { .No { } };            // LUS9003
          mutable bytes[0] = 0;
          turn()
      };
      (record = _, data = _)
  };
  ```

- A `match` with no branch for a constructor whose answer of rule 5
  waits on a member of the block declared ahead, a `type` that lacks its
  constructors still (`Shape::Ahead`, `luminus_rules_conversion/src/built.rs`).
  Coverage (`enter_constructor`, `luminus_rules_typing/src/matching.rs`) reads
  the wait as "can be built" and refuses with LUS2014, where the answer
  once the block is whole may be "never built". The rule has no unknown
  to wait on there. Waiting would take the `match` up again where the
  block ends, as `former_ends` (`luminus_rules_typing/src/declarations.rs`) does
  for the class of a `type`. No program was found that reaches it: a name
  is in scope only after its statement, so a `match` meets such a type
  only inside the group that declares it. Read, not probed.

- The mend of a record whose shell names a field of a parameter, inside
  a loop: LUS4008 at the record, "the two are not of one type, and no
  equation of them can be stated", where memory.md, The mend, mends it as
  it does out of the loop (`memory/mend_named_by_a_field.lus`, which
  passes). The test of meetings met it as `through-loop` of that
  program, with a filter that sampled it; it says the same at
  `ed115bf7c`. Probed, not read to the code. Small:

  ```
  mended = function (at: Pointer(Locked), v: ghost Locked,
      parts: (count: Access(at.count.pointer, v.count), key: Key, shell: Shell(at, v, taken = [.(key)])))
      -> (whole: Access(at, v)) { { meeting: (whole: Access(at, v)) = loop meeting_loop { meeting_loop.break({
      (whole = _)                                           // LUS4008
  }) }; meeting } };
  ```

- A path that holds a value of a type that is empty only by cases: LUS4023
  at the meeting, where the path that called `stop` holds `g: Gate(k)`,
  and `Gate(k)` is `Exited` for every `k`. The search and the count agree
  here (no LUS9003 under the certificate): the cause is what rule 5 reads,
  not the reading of the path. theory.md, Rules, rule 5: "A path that
  holds a value of a type with no constructor that can be built [...]
  has ended", and "a field's type that waits on [the fields before it]
  is read over every value of them, so a `match` on one can be built
  where one of its branches can". That reading over every value is
  written for the fields before a field; the text does not say whether
  the type of a local is read so over a binder of its function, here
  `k`, whose caller chooses it. Read so, `Gate(k)` has no value, the path
  ended where `g` was bound, and the program is accepted; read as
  written, only the declared constructors of the head are read, a stuck
  `match` has none to read, and LUS4023 is right. The text decides this,
  not the code (`luminus_rules_conversion/src/types/built.rs` answers rule 5,
  and coverage in `luminus_rules_typing/src/forms/matching.rs` asks it).
  Probed:

  ```
  (Effects, Event, puts, Exited, exit) = std.effects;
  Sized = type (size: Natural) { Make };
  add = function (a: Natural, b: Natural) -> Natural {
      match a { .Zero { b } .Successor(p) { .Successor(self(p, b)) } }
  };
  Gate = function (n: Natural) -> Type { match n { .Zero { Exited } .Successor(p) { Exited } } };
  external stop: function (n: Natural = _, sized: Sized(add(n, 2)), done: List(Event) = _, effects: Effects(done)) -> Gate(n);
  keep = function (n: Natural, g: Gate(n)) -> Unit { match n { .Zero { match g { } } .Successor(p) { match g { } } } };
  ends = function (word: u32, k: Natural, sized: Sized(add(k, 2)), done: List(Event) = _, effects: Effects(done)) -> (effects: Effects(_) = _) {
      match word == 7 {
          .Yes { }
          .No { g = stop(sized = sized); keep(n = k, g = g); }   // LUS4023
      };
      puts(text = "done");
  };
  ```

## Accepted where the text refuses

- A request mended from pieces while another token, at an address of
  another root, is neither proved the same nor apart: accepted, where
  tokens.md, The address, says LUS4008 ("one neither proved the same,
  apart, nor in one of those places"). `by_address` (`address.rs`) keeps
  the doubt, and reports it only where nothing answers. Below, `data` is
  at an address of a parameter of another type than the record; the
  checker states `apart` only of two accesses of one type, so nothing
  tells the two apart, and fact 2 of tokens.md (ranges apart, of any two
  types) is not stated. To refuse it as the text does, fact 2 is first
  needed over two types, as a fact of ranges the arithmetic reads, with
  the number of a field's address (memory.md, A record in a cell); a
  record with padding still has cells no access holds, so its mend stays
  LUS4008 there.

  ```
  step = function (n: Natural, pair: Pointer(Pair), places: ghost Pair, record: Access(pair, places),
      bytes: Pointer(Array(u8, n)), cells: ghost Array(u8, n), data: Access(bytes, cells))
      -> (record: Access(pair, _) = _, data) {
      first = pair.first;
      mutable pair.first = first;
      keep(pair = pair);                                    // accepted
      (data)
  };
  ```

## Warned where the text says nothing

- A value cast along an equality that a contradiction in scope proves
  (proofs.md, Equal types), where the arguments that differ are of a
  `tracked` type: LUS2057 at the value, "a `ghost function` does not take
  a value used once", with the fix `ghost y`. The program writes no
  `ghost function`. The function the warning reads is the family of the
  cast that the checker writes, a type former over a binder of
  `Small(5)`, which theory.md, The class, says counts nothing; a binder no
  program wrote has no mark to fix. Probed with the program below, whose
  contradiction is of arithmetic.

  ```
  external Any: function (T: Type, value: T) -> ghost Type;
  external Small: function (n: Natural) -> tracked Type;
  cast = function (n: Natural, h: n < n, a: ghost Small(5), b: ghost Small(5),
      y: Any(Small(5), a)) -> Any(Small(5), b) { y };   // LUS2057 at `y`
  ```

## Another answer where a role is missing

library.md, Roles: "A role the run needs that no declaration plays is
LUS1004, naming the form that needs it." Each read of a role says its
kind (`luminus_checker_state/src/roles.rs`: `needed`, `offered`,
`proved`). These reads are `offered` where the form needs the role, so
a `std` that lacks it gets another answer than LUS1004. Read, not
probed; a test needs a `std` with the role taken out, as
`a_form_needs_a_role_no_declaration_plays` (`luminus_cli/tests/command.rs`).

- The deciders of `Valid` and of the contents (`valid.rs`,
  `contents.rs`): most inner reads, as `LayoutOf`, `SizeOf`, `ToBytes`
  and `Full`, answer LUS3005 or leave the hole to another decider.
  Only `Natural`, `Valid`, `Content`, `List` and `CellsAsArray` answer
  LUS1004 there (`Unread::NotPlayed`).
- A contradiction: proofs.md says "the proof is a proof of `Empty`",
  yet `contradicts` and `refuted_in_front` (`luminus_checker_tokens`)
  and the motive of a default branch read `Empty` as offered, and take
  no contradiction where none plays it.
- `main`, entered under its roles (library.md, `main`): the roles of
  its entry, as `Mask`, are offered (`definitions/root_module.rs`).
- The fuel: `walks_again` (`luminus_checker_state/src/termination.rs`)
  and `available` (`termination/fuel.rs`) read it offered, so a cycle
  is not walked again where none plays it.
- `merged` (`luminus_checker_asking/src/addresses.rs`) reads
  `natural_sum` offered, and merges no two ranges where none plays it.

## The marks of an attempt that are still written by hand

No program fails here. Every attempt is a bracket (`luminus_rules_typing`,
`layer.rs`), and each part of the state marks itself (`Part`). What
`structure/designs/close-attempts.md` leaves for later is still open:

- `Comparisons` and `Walking` are copied whole at each mark
  (`ConversionKept::mark`). Whether they can be marked by their
  lengths is close-attempts §10's experiment.
- One mark is no bracket: `Judged` keeps the mark of the end of a block
  across what its driver reads, and takes it back before the block is
  frozen. Only the rules can make one (`WholeMarkForRules::mark_whole`), and
  no attempt runs on a `Judged`, which only reports.

## The layers of the rules, after the ports to parts and views

No program fails here. The check holds the parts of the rules side by
side, each concept is a part and a view, and nothing forwards
(`compiler/architecture.md`, Who runs the rules). What stays:

- The views of typing and of the writer borrow every part of the
  check, so a function of either reaches all of them: 661 functions
  take the view of typing and 106 the writer's (the `fn` items of an
  `impl` on the view or with a parameter of its type). Read by the
  parts each body reaches, a fixpoint over the calls on `self`, about
  120 of typing's methods reach no part of the count or of typing. They
  do not take conversion's view (`Converting`) because its fields are
  private to conversion, and typing's code reads the parts by their
  fields; a view of typing's own over conversion's parts would hold the
  same parts as conversion's. Which of them form a concept of their
  own, with its own view, is the split of typing (step 4 of
  `scratchpad/structure/plan.md`). The narrowing taken so far: the open
  entries' rules over the view of work, the reads of the reading back
  over `ReadsWork`, and the check of a rule over the parts it reads.
- The walk's own state is parts beside the checker's, each with private
  fields in the module of its concept (`compiler/architecture.md`, the
  checker). 471 functions still take the walk's root
  (`luminus_checker`, `walk/root.rs`, `Walking`) and 299 the tokens'
  view. What keeps them wide: a function that recurses into the walk
  (`infer`, `check_against` and every function on the way to them); a
  function that hands one of the walk's functions on as a value
  (`call_written` hands `entry`); a setting defined over the root
  (`with(check, SelfLabel, …)`), which a narrower view cannot carry;
  and a caller of any of these. The root's fields stay visible to the
  crate, since they are the parts lent apart (`lend!`). A view's
  function that reaches less than its view was narrowed where its
  callers could lend the narrower part; the rest call one that needs
  the whole view.
- The replay blames a place of its own (`Replay::blamed`), which it sets
  at each event that carries one, and which five places of the analyses
  set and leave for the faults after them that say no place (`runs.rs`,
  `MayNotEnd` and `taken`; `compiled.rs`, `NoLayout`; `captured.rs`). A
  fault that says its place in every case would leave the replay's place
  to the events alone. `replay.rs` is 1,768 lines.
- The checking of the laws a member states (`luminus_rules_conversion`,
  `arithmetic/stated_laws.rs`, 985 lines) sits above conversion's knot:
  it reads with the reader of numbers and nothing of conversion calls
  it back but the rules above, where a statement ends. It could leave
  conversion for a crate of its own, as the layout did (`luminus_rules_layout`,
  reached through `Externals`); the verification of the design of
  conversion found it (`scratchpad/structure/designs/verify-conversion.md`).

## A wait that leaves a statement outside every part

A part's door holds no wait by its type (`walk/entries.rs`, `Ending`).
A statement's door does: 35 walks of a statement form hand a `Stopping`
to it from outside every part (the declared type of a binding,
`module_bound`, `name_bound`, `bind`, the entry of a loop, the walk of a
cycle again; the list is in `scratchpad/structure/designs/waits.md`,
Waits 4's count). A wait that leaves one of them unkept is a fault said
at the statement, not at the form that read it. Each would need a door
of its own, as a part has.

## What an order of the work still reaches

The requests of one statement that cut one token are compared by the
written form of a count (`moves/sliced.rs`, `cut_by`,
`SameNumber::ByArithmetic`), and the form follows which request cut
first (`scratchpad/structure/designs/order.md`, §4). Nothing refuses an
answer read off a written form, a reader of the rules that says "no" of
an unknown (106 marks of `as_it_stands`), or a walk that reads in
another sequence than the text.

The steps one solution wakes are taken in the order they waited, but the
order between two wakes is the run's (`unknowns.rs`, `next_ready`). A
part read inside a step taken up meets its expected type as the steps
taken before it left it, so the reading of a word as a number, the pack
into a some-type (`dispatch/forms.rs`, `check_inferred`) and the
`.Initialized` of a value (`roles.rs`, `played_call`) follow that order:
`scratchpad/structure/order/woken_two.lus` and `woken_content.lus` swap
their verdicts between `LastFirst` and the other two orders of `Woken`
(the order's design, §11). The order written gives what `FirstFirst`
gives. No program of `tests/` or of the library shows it: the whole run
passes under every order.

A `_` whose class waits is read as a hole where it is walked
(`calls/entries.rs`, `hole`; the order's row 3), where a later solution
could make it a request. Kept as a step, the `_` that ends a branch of a
`match` is read by the branch's block where it stands, a read that
waits and that nothing keeps: 33 pairs of `memory/valid.lus` fault so.

A `match` whose expected type is an unknown does not wait for it, as
`language/syntax.md` says (Refinement): it is read at once, with that
unknown as its motive, which is the text's answer only where nothing
later in the statement fixes the unknown. Keeping it as a step is the
change Order 4 of the order tried for a form, which made 7 programs
fault with LUS9003.

A join point whose class waits is decided before its body as one that
carries nothing used once (`meetings/decided_early.rs`,
`decided_unless_carried`; the order's row 12, met 65 times on the quick
run). Its calls read the meeting where they stand, so it cannot be left
to its ends (26 programs fault so), and its place is no boundary the
text names: the text says nothing of what a join point carries before
its body fixes the class.

## Readers of a value as it stands with no reason yet

`Value` is closed (`luminus_values`, `value.rs`): above values, a value's
head is read through `Settled` or through `Value::as_it_stands`, and the
tidy lists each reader of the second with its reason. These three read a
value as it stands and had no entry before the door was closed; no
reason was found that the value as it is now is the answer, and each
looks as if it should wait. Two answer now, and their mark of
`as_it_stands` names the solution that would answer otherwise, as a
reader of a wait that answers now names it (`waits answered_now`);
`waits_on_constant` keeps "unlisted before `Value` was closed". Read, not
probed: no program is known whose answer an unknown here changes.

- `luminus_rules_conversion`, `types/constructors.rs`, `fields_of`: the
  declared type of a constructor after weak head; an unknown there, as
  any head that is no function type, is `Wrong::FieldCount` where the
  former takes parameters.
- `luminus_rules_use_count`, `replay/compiled.rs`, `waits_on_constant`: a value
  that is an unknown after weak head waits on no constant of the
  definition.
- `luminus_checker_state`, `roles.rs`, `played_call`: a value that is an
  unknown is no call of a role's member. Made to wait (the order's
  Order 5), it made 650 of 876 programs fail, 7,342 times with LUS9003:
  its callers, through `library.rs` `call_read`, keep no wait.

## A step on a kind, not read where a definition ends

Where a definition ends, a step woken that nothing took up is a fault
(`luminus_checker_state`, `unknowns.rs`, `woken_left`): one left in a
queue of what is woken, or one on the list of an unknown given its
value. A step on the list of an entry of a kind is not read. Its kind
may be the least so far, which is no answer, and what reads it is owed
to the end of the block (`luminus_rules_conversion`, `kinds.rs`,
`kind_owed`). The rules do not show a driver whether the kind is final,
so a wake lost on a final kind is not found there.

## Readers of a wait on the claim that the way taken waits

These read past a wait, and answer as if the step had not waited, on
the claim that the way they then take reads the same unknown and waits
on it there (`luminus_checker_state`, `waited.rs`, `read_again_by`).
Nothing checks that claim: where the way taken reads another value, or
answers without reading it, the wait is lost. Each names its reader.

- `luminus_checker`, `meetings/decision.rs`, `decide`: a solution that
  cannot be written, the two compared (`Comparison`).
- `luminus_checker_asking`, `unify.rs`, `deeper_solved`: the pair solved
  the other way (`Comparison`).
- `luminus_checker`, `places/place.rs`, `holds_address`: no address now,
  the projection reading the same type (`Projection`).
- `luminus_checker_asking`, `unify.rs`, `answered_by_search`: a class
  that waits is the search's (`Search`).
- `luminus_checker_tokens`, `call.rs`, `asked_empty`: a type that waits
  notes nothing, the search reading it where it runs (`Search`).
- `luminus_checker_tokens`, `search.rs`, `search_call`: a count of
  candidates that waits is answered in turn with the rest (`Search`).
- `luminus_checker_tokens`, `in_front.rs`, `taken_apart`: the probe's
  wait, which the rule reads again where the statement is written
  (`Rule`).
- `luminus_checker_tokens`, `waits/stages.rs`, `of`: a class that waits,
  read as it stands by the stages of a value (`Stages`).

## A refinement ended and put in force again changes a verdict

`refine_to` from a refinement to one outside it and back is not the
identity (`luminus_rules_conversion`, `layer.rs`, `refine_to`;
`luminus_values`, `readings.rs`, `restore`). Ending a refinement
undefines its local, forgets the cells unfolded under it, lifts the
region's kept answers and lifts the conversion's memos
(`memos.rs`, `lifted`). Entering it again defines the local and nothing
more. A memo may only save work, so what is lost should be found again.
It is not: some answer read through what a lift drops rests on more
than the question asked. Probed: with the search's driver of branch
`feat/search-driver-beside-index` switching `Some(#22)` to `None` and
back around a read that replays no event, `library/arc.lus` gives
LUS3001 (`1 < natural(count)` at line 1111, a hypothesis missing) and
`tokens/match_address.lus` gives LUS2001 at line 70. Without that
round trip both pass. Not read: which of the dropped tables carries
the answer. The final engine makes the same round trip at each run
(`luminus_rules_use_count`, `replay.rs`, `run_engine`), and the index
makes it where a binding was logged under another refinement
(`paths.rs`, `binding_ends_logged`).
