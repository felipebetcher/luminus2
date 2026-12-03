# Failing programs

What fails at `59f8ec609`, by cause, with groups 3 and 4 closed since.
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

## 3 and 4. Closed

Groups 3, a name standing unapplied, and 4, the environment of a lambda
its result needs, are closed on `build/function-values`:
`operators/unapplied_with_a_linear_state.lus` and
`concurrency/content_found_by_fill.lus` pass. What the three files that
waited on them say now, checked as the net checks them:

- `examples/flag.lus`: 74 and 156 are gone; LUS4019 at 161, which they
  hid (group 16).
- `examples/arc_shared.lus`: 79 is gone. LUS4018 at 40 (group 9);
  LUS2029 at 61, `arc.new(T = u64, value = 7)`, a constant stuck in the
  copy at its keys, as group 7 says of `array_list.new`; and `arc.lus` 948,
  which it rests on.
- `library/arc.lus`: 667 is gone; the rest as group 16 says.

`luminus check` checks no file as a build, so there `main` is given no
`Mask`, and `flag.lus` 155 and `arc_shared.lus` 61 say LUS4018 for a
token of a type not known: what the net says is the build's.

## 5. What a run reports

`luminus_checker/src/definition.rs` ("a definition that fails gives one
error"). Kind: a rule not built. errors.md, What a run reports: "Every
error that rests on no other error is reported [...]; an error that rests
on another is not".

- A definition stops at its first type error (read).
- A fault the count logged in a statement is not said before an error that
  rests on it (`in_a_type`: LUS3001 where LUS4021).
- A binder whose type reads a binder that failed is checked (LUS4001 at
  52 of `class_errors.lus`), and so is what reads a failed definition's
  value (`table.lus` 43, 48, 60 after the fault at 38).

| Program | Marks | Compiler |
|---|---|---|
| `elaboration/errors_apart.lus` | LUS2001 at 10, 11, 26, 27; LUS1004 at 18 | 11 and 27 missing |
| `actions/local_with_an_address.lus` | LUS2001 at 12, LUS4021 at 16 | LUS3001 at 16 |
| `usage/class_errors.lus` | LUS2017, LUS2018, LUS2019, LUS2031, LUS4001, LUS4002 | LUS4001 at 52 too; LUS2031 at 63, not 64 |

`class_errors.lus` also waits on a decision (`remaining.md`, decision A):
the compiler says LUS2031 at the forward declaration `kept_ahead:
Resource;`, the program marks the definition.

## 6. Traces taken off a log

Kind: a rule built with a defect (the first), and one not built (the
others). syntax.md, Where paths meet, Logs; values.md, How it ends, 4.

- `trace_at_an_exit`: the exit of a loop reads the trace through the one
  door (`luminus_checker_asking/src/heads.rs`, `where_it_stands`), which
  keeps every part of the head the reading met, those of a probe that
  failed too (`log_entries.rs`, `layer`). It must keep only what the
  answer rests on (as read in `failing.md` before; the door is unchanged).
- `trace_after_a_call`: `append(d, .Prepend(.Put, t))` taken off regroups
  by associativity, and the cast written is refused. Not read further.
- `server_after_calls`: a turn is read as a server turn only where the
  taking off read no law of the monoid (`luminus_checker/src/servers.rs`,
  read).

| Program | Marks | Compiler |
|---|---|---|
| `loops/trace_at_an_exit.lus` | accepted | LUS2001 at 14, 21 |
| `loops/trace_after_a_call.lus` | accepted | LUS2001 at 16 |
| `loops/server_after_calls.lus` | accepted | LUS5005 at 12 |

Also part of: `library/system.lus` 1675, 1713 (kept out).

## 7. The copy of `array_list.new` at its keys

`luminus_rules/src/copies.rs` and `luminus_count`, `constant.rs`. Kind: a
rule built with a defect. values.md, Constants and keys. The copy at
`A = memory.malloc` computes a constant stuck at `_`, "a variable that is
no key" (LUS2029). Not read further.

| Program | Marks | Compiler |
|---|---|---|
| `constants/key_copy_of_a_library_call.lus` | accepted | LUS2029 at 10 |
| `examples/heap.lus` | built | LUS2029 at 15 |

## 8. A fact of a branch in a lambda's hole

`luminus_checker_asking/src/unify.rs`, the hypotheses entered for a hole
(`enter_hypotheses`, `hypotheses_in_scope`). Kind: a rule built with a
defect. proofs.md, Hypotheses. A field a pattern of the branch around
binds, `past`, is not among the hypotheses of a hole inside a lambda; a
binder is (`by_binder` passes). Where it is dropped is not read.

| Program | Marks | Compiler |
|---|---|---|
| `arithmetic/branch_fact_in_a_lambda.lus` | accepted | LUS3001 at 8 |
| `library/memory.lus` | accepted | LUS3001 at 2341 |

## 9. A local with an address of a type not `free`

`luminus_checker/src/cells.rs` (`read`, and the write where the local is
bound). Kind: a rule built with a defect. memory.md, A local with an
address: the value is written into the cell where it is bound, and a read
by name is `move_out`. The write is not counted (LUS4001 at the binding).

| Program | Marks | Compiler |
|---|---|---|
| `memory/linear_local_with_an_address.lus` | accepted | LUS4001 at 10, 14 |

Also part of, at a read: `examples/arc_shared.lus` 40 (LUS4018: the access
at `handle` holds `(7, handle✝)`).

## 10. An index through a field whose type names a field before it

`luminus_checker/src/places.rs`, the walk of a path to `no_array`. Kind: a
rule built with a defect. memory.md, Paths. The type of `buffer` is not
read under the fields of the record in the cell, so the index meets no
array (LUS2011). The site was not narrowed.

| Program | Marks | Compiler |
|---|---|---|
| `memory/index_through_a_dependent_field.lus` | accepted | LUS2011 at 12 |

Also part of: `library/array_list.lus` 160, 431, 599.

## 11. `[.Uninitialized; n]` where code runs

`luminus_checker/src/arrays.rs`, `repeated` (read). Kind: a rule not built.
memory.md, A cell and its content: "`.Uninitialized` stands in types, in
`[.Uninitialized; n]` [...]". Where code runs the item is checked at `T`
(LUS2024); an item of `Content(T)` must take the path of `sized`, as where
nothing runs.

| Program | Marks | Compiler |
|---|---|---|
| `memory/uninitialized_as_a_value.lus` | LUS2024 at 11 | LUS2024 at 5 too |

## 12. A rule of a goal with conditions

`luminus_checker_search/src/conditional.rs`, `by_rules`, `applied`,
`decided`. Kind: a rule built with a defect. theory.md, Rules of a goal.
The driver asks the rules at any head now (`deciders.rs`, `asked`).
Probed: the rule with no condition proves the goal, and a hypothesis
`Sorted(x)` proves `Sorted(x)`; the rule with the conditions `sa`, `sb`,
each a hypothesis in scope, leaves the hole open (LUS2002). Not read
further.

| Program | Marks | Compiler |
|---|---|---|
| `computation/rules_of_a_goal.lus` | LUS2051 at 21, 26 | LUS2002 at 16 too |

## 13. Decided equality at a proposition

Kind: a rule built with a defect. proofs.md, Decided equality; theory.md,
Equality: `Equal` at a proposition is `Unit`. The reading now takes a
constructor of a proposition as a member, not as data
(`luminus_checker_search/src/equality.rs`, `Calls`), yet the codes stand.
`told_apart`: the contradiction (`deciders.rs`, `refuted`, then
`equality.rs`, `refuted_by_scope`) proposes `match same { }`, which the
rule of a `match` refuses since `.Reflexivity` fits. `held_apart`: LUS2008,
not read.

| Program | Marks | Compiler |
|---|---|---|
| `equality/decided_errors.lus` | LUS3002 at 33, LUS3001 at 37 | LUS2008 at 33, LUS2014 at 37 |

`propositions/two_constructors.lus` marks today's LUS2014 at `told_apart`;
the session that closes this changes that mark too.

## 14. A `match` where a type is written

`luminus_checker/src/expression.rs`, `written_type` and `type_form`. Kind:
a rule built with a defect. syntax.md, Inductive types, Under a `match`
that does not reduce. A type written with no type expected takes the sort
of the `match`'s first branch, so a branch of another sort is LUS2019. The
checker must walk it at a sort to find, as theory.md, The class, says.

| Program | Marks | Compiler |
|---|---|---|
| `inductive/self_under_a_stuck_match.lus` | LUS5004 at 9 | LUS2019 at 9 too |

## 15. An instance declared ahead, read before its definition

Waits on decision B of `remaining.md`. The compiler takes the first
reading: `used_early` is a block of its own, checked before the block of
the instance, which is not in the table yet (LUS2002).

| Program | Marks | Compiler |
|---|---|---|
| `traits/declared_ahead.lus` | LUS1015 at 27 | LUS2002 at 19 too |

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
| `library/arc.lus` | LUS4001 at 723 (`arc.block.value` used twice), 757, 762 (`guards`); LUS2001 at 948 ("a type is expected", `some: ghost { 0 < natural(guess) }`); LUS4001 at 1103 and 1126, a constructor of the result of the tracked lambda given to `atomic.at_step`, `.Last` and `.Dropped(rest = mine + before)`, said erased where a value must exist, not read; LUS3001 at 1253 (and LUS9003 at 414) |
| `library/array_list.lus` | LUS4018 at 484; LUS2001 at 671, the mend of `clear` (and group 10, LUS9003) |
| `library/linked_list.lus` | LUS4023 at 236; LUS4001 at 420, 492; LUS4020 at 608, 691. The LUS2002 at 340, 391 and the faults at 498 and 643 are gone: the propositions of a call were answered all or none, and one no hypothesis answers kept the others from theirs (`stages.rs`, `answer_all`) |

## 17. A default branch that names a field of a call's result

`luminus_checker/src/rows.rs` (read in part, probed). Kind: a rule built
with a defect. syntax.md, `match`, Refinement: "Any other expression `e`
is first a binding with no name". `match make().made { .Ok(value = v) { }
other { eat(r = other); } }` binds `make()` in front and takes its field
`made`, a part that is no local. The default branch's name takes what the
`match` of the core hands back (`branch`, `Stands::Root`), and the field
counts as not used on that path (LUS4001, `make().made.made`); a local, or
a call bound whole, is mentioned again where the name stands and passes.
Binding such a scrutinee first wherever a row names it (`alias_bound_first`
for every row, not the first alone) passes this program but breaks the
refinement of `matching/refined_call.lus` under `rows-behind-name` with
`order-as-function` (LUS2008 at a hole), so the fix is in what is handed
back, or in the count of it, not in where it is bound. Found by the
meetings of `operators/unapplied_with_a_linear_state.lus`, whose
`rows-behind-name` waits on it (`tests/meetings/waits.txt`).

| Program | Marks | Compiler |
|---|---|---|
| `matching/default_names_a_field_of_a_call.lus` | LUS4001 at 33 | LUS4001 at 10, 18, 31 too |

## The faults of the compiler, LUS9003

Thirteen programs faulted. Nine pass now, and two more fail for what
their row says, with no fault (`fix/faults-wait`). Two still fault:
`arc` and `array_list`.
Here what else each says.

| Program | Besides the fault |
|---|---|
| `examples/table.lus` | no fault now: LUS4005 at 38, the hole `filled: Filled(items)` of `fill()`, whose cells are `update(update(items, truncated_difference(natural(i) + 0, 0), .Uninitialized), natural(i), .Initialized(bit))`, the cut of the cell, then the write. proofs.md, `Filled`: "`update` of filled cells are filled", and `update_of_update_at_one_index_computes` keeps the last write; the decider proves neither here (`luminus_checker_search`, `contents.rs` and `conditional.rs`), not read further. Then LUS2029 at 43, LUS4005 at 48, 60, resting on it (group 5) |
| `library/arc.lus` | group 16 (its line of group 4, 667, is closed). The fault at 414 is a binding by a pattern on `said: With(handles, out, q)`, whose `q` the call before, `weigh(count)`, left open. Its `handle: Handle(id, q) = _` is `logical.Token(counts, id, .(.Free, .Units(0, q)))`, answered by the search where the call is written (no LUS4018 there, and the stage of tokens at the end of the statement never sees it), from the enclosing `handle` of the same type at `q`; yet `q` stays open after it, so the request is answered without its open argument unified with the token's (tokens.md, The address: an argument a request leaves open "is found as any argument left open, from the candidates whose other arguments answer"). A request of the same shape whose former is a `type` of the program, not a `logical.Token`, is answered with its open argument fixed, so the cause is in how the search reads the part of a token of a resource algebra; not read further |
| `library/array_list.lus` | groups 10 and 16 |
| `library/linked_list.lus` | group 16; no fault now. A binding by a pattern whose scrutinee's type holds, in an index, an unknown not fixed yet has no step to wait in, since the rest of its block is walked by the loop of the block (`statements.rs`), not by its rows: keeping it is a step that holds the rest of a block from that statement, its value an unknown, taken up into a sequence of its own once the unknown is solved. No failing program shows it now but `arc.lus` 414, where the unknown is `q` of `weigh`, which a token fixes |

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
and 5057 say nothing. `system.lus` 1675 and 1713 are group 6, as read
before.

## Refused where the text accepts, with no program yet

Run as written here, each at `8053e4ee6`.

- The row of an equality whose second field reads the first. theory.md,
  Equality: accepted, as `(sx, Unit.())` is. LUS2001: the row writes a cast
  with no proof (`luminus_conversion/src/equality.rs`, `fields_row`), which
  quote cannot write back (`luminus_typing/src/quote.rs`).

  ```
  Q = type { (x: Natural, small: x < 10) };
  q_hole = function (a: Q, b: Q, sx: a.x == b.x) -> a == b { (sx, _) };
  ```
