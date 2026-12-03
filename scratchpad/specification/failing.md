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

## 16. The library and the examples, one error each

Each not read to a cause. A file named here passes once its error is
closed, but where a group is named too.

| Program | Compiler |
|---|---|
| `examples/flag.lus` | LUS4019 at 161, `invariant.cancel(handle = fact)`: the whole `Stake` is asked and `_.0` holds a half; the other half went to the thread at 156 and is in what `threads.finish` gives back at 158, unnamed. It was behind groups 3 and 4 |
| `examples/binary_search.lus` | LUS2002 at 160: `Less` standing unapplied in `Sorted(Less, [...])`, whose type nothing in the statement fixes. It was LUS3001 at 161 before. |
| `examples/halves.lus` | LUS4020 at 104: two tokens answer in the branch `.Error(reason = (back, same))` |
| `examples/lend.lus` | LUS4018 at 39, `trade.use()` |
| `examples/widths.lus` | LUS4018 at 167, the last `puts` |
| `examples/tagged.lus` | LUS4005 at 41: `held_bounded` on `at = cell.pointer`, read as no value in hand (`luminus_rules`, `in_hand_value`) |
| `library/chain.lus` | LUS2002 at 162; it was LUS4018 there before |
| `library/logical.lus` | LUS2001 at 2162: after `.Reflexivity` on `Equal(keys.at(key), at)` the type expected still reads `at` |
| `library/arc.lus` | LUS4001 at 723 (`arc.block.value` used twice), 757, 762 (`guards`); LUS2001 at 948 ("a type is expected", `some: ghost { 0 < natural(guess) }`); LUS4001 at 1103 and 1126, a constructor of the result of the tracked lambda given to `atomic.at_step`, `.Last` and `.Dropped(rest = mine + before)`, said erased where a value must exist, not read; LUS3001 at 1253; LUS2002 for `q` at 413, the search's (below) |
| `library/array_list.lus` | LUS4018 at 484; LUS2001 at 671, the mend of `clear`; LUS4005 at 160, LUS4018 at 430 and 597 (group 18), and the fault at 797 |
| `library/linked_list.lus` | LUS4023 at 236; LUS4001 at 420, 492; LUS4020 at 608, 691. The LUS2002 at 340, 391 and the faults at 498 and 643 are gone: the propositions of a call were answered all or none, and one no hypothesis answers kept the others from theirs (`stages.rs`, `answer_all`) |

## 18. A write through a field, mended by the second mend

Kind: a rule built with a defect. memory.md, The mend: "Which mend is
taken is read, not tried: the first where each field holds what the
shell's content has [...]; the second otherwise." Decision 25.

A write through a field of a record, `mutable at.buffer[index] = 5;`,
where the record holds the access to the buffer, leaves in the field
`access` a new token, which the shell does not name. The mend at the end
of the body, asked at `Access(at, after)` with `after` open, asks for the
`tracked` piece only the token the shell names (`luminus_checker_tokens`,
`mend.rs`, `mended_at`, the arm `Piece::Token`, `named_tokens`; read),
finds none and says LUS4018. The second mend at part 1 takes the token of
the field's type in scope, holding what it holds, and `cells` is fixed by
it. A cell written, as `at.first = 1` in a record of two `u64`, is
mended so already (`memory/mend_of_the_fields_as_they_are.lus`).

| Program | Marks | Compiler |
|---|---|---|
| `memory/mend_after_a_write_through_a_field.lus` | accepted | LUS4018 at 13 and 21 |

`library/array_list.lus` 430 and 597 (`set`, `push`) are this cause.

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

## 21. A rule of a goal with no binders

Kind: a rule built with a defect. theory.md, Rules of a goal: "A function
of no binders states a rule too, proved by its call." Decision 29.

`nil_rule = function () -> Gives(Sorted(.Nil)) { nil_sorted };`: a hole of
`Sorted(.Nil)` is LUS2001. The rule is matched and its lemma applied to no
value, which the writer reads as the lemma unapplied (`luminus_writer`,
`applied.rs`, `applied_waiting`: no values is no call), so the proof is
the function and not its result. Found on `build/decided-holes`.

| Program | Marks | Compiler |
|---|---|---|
| `computation/rule_of_no_binders.lus` | accepted | LUS2001 at 11 |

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

## 24. A disjunction with a case of no field

Kind: a rule built otherwise than the text. proofs.md, Decided holes,
Disjunction: "A case whose fields the hypotheses prove is the goal, and
so is a case of no field, which needs no proof." Decision 5.

A hole of `Maybe(n)`, `Maybe = ghost type (n: Natural) { Nothing,
Small(small: n < 3) }`, is LUS2002: the reading of a disjunction takes no
constructor of no field for a case. Not read to the function.

| Program | Marks | Compiler |
|---|---|---|
| `propositions/disjunction_of_any_case.lus` | accepted | LUS2002 at 7 |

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
