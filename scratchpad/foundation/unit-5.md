# Unit 5: marks and the lowest sort

Rows: a2.29, a7.1, a7.2, a7.10, a5.27, and the library row beside a7.2
(`tracked_argument.lus`, `tracked_binder_linear.lus`).

## Where it stands

Built on `unit/5-5wvfip`, every row passing, `check.sh` passing:
`tests/levels/lowest.lus` (a7.10, a5.27), `tests/usage/marks_inside.lus`
(a7.1), `tests/equality/marks.lus` (a2.29), `tests/usage/tracked_holds.lus`
(a7.2 and the library row). Landing.

## What stands on main and is used

- Kernel `class.rs`: `TypeClass` (two answers and `proposition`),
  `TypeClass::marked`, `refuses`, `Held::of`, `Held::holds`.
- Kernel `count.rs`: `Obligation` and `oblige` (what a rule owes of a
  class, judged now or at the replay), `enter_held` with `held_inside`,
  the replay's `held_position`, `FunctionFrame::tracked`.
- Kernel `convert.rs` `compare_parts` and `equality.rs` `telescopes_one`,
  `row_of_one_shape`, `type_head`: where two function or tuple types meet.
- Kernel `level.rs`: `Found::LOWEST`, `levels_at_most`, `Run::fact` with
  an upper level of none (the lowest), `check_table`; LUS2006 from
  `kernel_refused` (elab `definition.rs`).
- Elab `marks.rs` (`Marking`), `expression.rs` `infer_other` (the
  LUS2018 of a holding mark inside a type).

## Decisions

- **"Holds a type" is no property of the walk.** It is the level. A
  `type` stands at the `max` of the levels of its fields, and a field of
  type `Type` stands one level above some level, so a type that holds a
  type at any depth (a field, a field of a field, an argument of a former
  whose fields hold it, a binder of a function type) stands above the
  lowest level. `lowest tracked Type` is a sort at the lowest level, and
  an argument there asks `level + 1 <= lowest`, which closes a cycle:
  LUS2006 by the check of levels that exists. A walk that asked the same
  would be a second copy of the rule of levels, and would disagree with it
  at the first form the walk reads otherwise (a function type, a former's
  argument, a `match`). The property the plan names is not added.
- **The lowest sort in the terms.** A sort at the lowest level names no
  level, so it has no site, as a mention of a block with no level has
  none: `Form::Sort(class, None)`. It evaluates to
  `Value::Sort(class, Found::LOWEST)`, and quote writes a sort found at
  the lowest level that way. `lowest` parses before a marked sort only.
- **A nested mark.** A holding mark inside a type or at the head of a
  result is read against the class of its operand: where it holds a
  value as the operand's class does, it is the operand and leaves no
  trace; otherwise LUS2018. The rule is the kernel's
  (`TypeClass::changed_by`), owed as an `Obligation` so that a class that
  waits is judged at the replay.
- **Marks of two function or tuple types.** Two binders are one where
  their types are and they hold the value alike at every instance: the
  same mark, or a class known (both answers yes or no) under which the
  two marks give one `Held`. So `(b: free u64)` is `(b: u64)`, `(b: ghost
  u64)` is not, and `(x: T)` is not `(x: linear T)` for `T: Type`. One
  rule (`Check::marks_one`) for conversion, the rows of `Equal` and the
  telescopes; the row of two types whose marks differ under known classes
  is `Empty`, and stays as written where a class is not known.
- **A tracked function.** Its binders, the fields of its result, its bare
  result and the names of its body are held as fields of a value held
  `tracked` (`Held::Tracked.holds`). An argument for a binder of a tracked
  callee is held the same way from any caller, since the callee runs
  nothing: a `free` binder there is erased.

## Mechanisms added that others call

- `Form::Sort(Option<Class>, Option<Site>)`: none is the lowest level.
- `Check::marks_one(left, right, type)`: whether two marks over one type
  are one.
- `TypeClass::changed_by(mark)`.

## Library

`P: lowest tracked Type` on `Invariant`, `Kept: lowest tracked Type` on
`trade.make`, in `library/` and `tests/std`. No `external` is added.
