# Failing programs

What fails at `59f8ec609`, by cause. Git keeps what was closed.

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

Kind: a rule built with a defect. syntax.md, What no lambda captures:
"Such a mention, in the body or in what the checker solved there, is
LUS4028"; proofs.md, `Objective`: "an erased field of a record in scope is
one".

The congruence of a call, the first cause, is closed on `build/captures`:
the proof passes the arguments that do not differ through
`congruence_with` and captures nothing (`congruence_of_call`). That opened
`equality/congruence_at_a_type_variable.lus`, `examples/slots.lus` and the
16 LUS4028 of `library/logical.lus`. Two causes remain:

- The facts a capture is judged by are the locals whose type is a fact,
  not the erased fields of a record in scope
  (`luminus_conversion/src/judgment.rs`, `facts_among`, read). Open: it
  needs a reader of the facts of an environment that the rules do not
  have, the options in `remaining.md`.
- What the checker solved inside a lambda is not judged as a capture of
  it: `held: In(v) = _` is accepted where `held: In(v) = seen` is
  LUS4028, under every tuning. Read: a value given to an entry is checked
  aside, and what that check logged is taken back
  (`luminus_typing/src/entries.rs`, `shown`), so no path logs its
  captures. What reading it where its hole stood needs is in
  `remaining.md`. The shortcut that made a
  capture in a solution depend on the tuning (`types`) is fixed on
  `build/captures`.

| Program | Marks | Compiler |
|---|---|---|
| `judgments/objective_in_a_field.lus` | accepted | LUS4028 at 16 |
| `judgments/hole_reads_a_fact_of_a_thread.lus` | LUS4028 at 10 and 13 | LUS4028 at 10 |

## 3. A name standing unapplied

`luminus_checker/src/expression.rs`, `unapplied` (read). Kind: a rule
built with a defect. values.md, A name standing unapplied: the lambda
"calls it with every argument". The lambda passes only the binders of the
type expected that write no default, and by position, so `run_it` gets
`end` for `thread`.

| Program | Marks | Compiler |
|---|---|---|
| `operators/unapplied_with_a_linear_state.lus` | accepted | LUS2001 at 24; LUS2009 at 33 |

Line 33 is the program's own error: `spawn` gives `.Error((back, same))`,
so `(coin = .Of(n)) = reason` names no field; write `.Error(reason =
(back = (coin = .Of(n)), same))`. Also part of: `examples/flag.lus` 156 and
`examples/arc_shared.lus` 79 (LUS2001, `Mask(_, .Top)`).

## 4. The environment of a lambda its result needs

`luminus_checker/src/environment.rs`, `within` (read). Kind: a rule built
with a defect. syntax.md, A lambda's environment: `Kept` is the tokens
the body uses, and the body's result is part of it. The type is solved to
the tuple of the tokens used "where the body ends, before its end meets
the result", so a field the result leaves out, found by the search after,
cannot reach a token of the scope around (LUS4018).

| Program | Marks | Compiler |
|---|---|---|
| `concurrency/content_found_by_fill.lus` | accepted | LUS4018 at 24 |

Also part of: `examples/flag.lus` 74, `library/arc.lus` 667.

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
| `examples/binary_search.lus` | LUS2002 at 160: `Less` standing unapplied in `Sorted(Less, [...])`, whose type nothing in the statement fixes. It was LUS3001 at 161 before. |
| `examples/halves.lus` | LUS4020 at 104: two tokens answer in the branch `.Error(reason = (back, same))` |
| `examples/lend.lus` | LUS4018 at 39, `trade.use()` |
| `examples/widths.lus` | LUS4018 at 167, the last `puts` |
| `examples/tagged.lus` | LUS4005 at 41: `held_bounded` on `at = cell.pointer`, read as no value in hand (`luminus_rules`, `in_hand_value`) |
| `library/chain.lus` | LUS2002 at 162; it was LUS4018 there before |
| `library/logical.lus` | LUS2001 at 2162: after `.Reflexivity` on `Equal(keys.at(key), at)` the type expected still reads `at` |
| `library/arc.lus` | LUS4001 at 723 (`arc.block.value` used twice), 757, 762 (`guards`); LUS2001 at 948 ("a type is expected", `some: ghost { 0 < natural(guess) }`); LUS4001 at 1103 and 1126, a constructor of the result of the tracked lambda given to `atomic.at_step`, `.Last` and `.Dropped(rest = mine + before)`, said erased where a value must exist, not read; LUS3001 at 1253 (and group 4, LUS9003) |
| `library/array_list.lus` | LUS4018 at 484; LUS2001 at 671, the mend of `clear` (and group 10, LUS9003) |
| `library/linked_list.lus` | LUS4023 at 236; LUS2002 at 340, 391; LUS4001 at 420; LUS4020 at 608 (and LUS9003) |

## The faults of the compiler, LUS9003

Thirteen programs faulted. Five pass now, and three more fail for what
their row says, with no fault (`fix/faults-wait`). Five still fault:
`filled_in_a_field`, `measure_with_a_part_left_out`, `arc`, `array_list`
and `linked_list`.
Here what else each says.

| Program | Besides the fault |
|---|---|
| `elaboration/nothing_fixes.lus` | no fault now: LUS2002 at 25, the loop, where the program marks 29, its first exit. syntax.md, A loop's type: "When every exit names such a value, it is LUS2002 with the type the first one makes, to declare". The checker presses the loop's type at the call of its entry (`loops.rs`, `call_loop_at_entry`), and the unknown it says is the loop's: the exit that tried to make the type is not kept. A rule not built |
| `memory/filled_in_a_field.lus` | nothing |
| `memory/padding_read.lus` | no fault now: LUS4005 at 14 as marked. It still fails for LUS2001 at 11, a cause of its own and no group here: in `whole`, the access given back after the bytes of a `Packed` cell are read and the cell read again at its type holds `.Initialized(.(from_numbers(..), from_numbers(..)))`, the record of the numbers of its bytes, where `Access(at, v)` is asked. proofs.md, The bytes of a value: "at the type of `item` its bytes are read back as `item`"; tokens.md, Bytes: from bytes to a value "the content is the value the bytes hold". The move back from the bytes writes the value decoded byte by byte (`luminus_checker_tokens`, `reinterpreted.rs`), and nothing reads it back as `v`; not read further |
| `termination/measure_with_a_part_left_out.lus` | LUS2016 at 7, on the walk again with a fuel, which names binders by place (`measure.rs`); it goes with that walk |
| `examples/table.lus` | no fault now: LUS4005 at 38, the hole `filled: Filled(items)` of `fill()`, whose cells are `update(update(items, truncated_difference(natural(i) + 0, 0), .Uninitialized), natural(i), .Initialized(bit))`, the cut of the cell, then the write. proofs.md, `Filled`: "`update` of filled cells are filled", and `update_of_update_at_one_index_computes` keeps the last write; the decider proves neither here (`luminus_checker_search`, `contents.rs` and `conditional.rs`), not read further. Then LUS2029 at 43, LUS4005 at 48, 60, resting on it (group 5) |
| `library/arc.lus` | groups 4 and 16 |
| `library/array_list.lus` | groups 10 and 16 |
| `library/linked_list.lus` | group 16. The `match none { }` at 498 no longer faults: it waits on `A` of `chain_without_first_is_empty()`, which the stages leave open, and the end of the definition says LUS2002 for it at 497. The binding `.Reflexivity = none` at 643 still faults: a binding by a pattern whose scrutinee's type holds, in an index, an unknown the stages left open (`items` of `chain_without_last_is_empty()`) has no step to wait in, since the rest of its block is walked by the loop of the block (`statements.rs`), not by its rows; keeping it is a step that holds the rest of a block from that statement, its value an unknown, taken up into a sequence of its own once the unknown is solved |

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
