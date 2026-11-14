# Unit 8: entries of calls, tuples and patterns

The rule is `language/syntax.md`, Application, "One order" and "Names at a
callee that runs" (`be49ac3`). Built in two landings, so that the other
units write their programs by the new rule as early as possible.

## Landing A: the one reading, and every program level with it

Built: `call.rs` reads every list by place (LUS2058, LUS2059, each with
its fix; LUS2011 for `(name)` of a tuple pattern that names no field),
`call_with` reads the entries of a loop's call and of a block's member
through it, and the programs of `tests/`, `tests/std` and
`scratchpad/foundation/audit/` were levelled by the fixes. Rows a1.23,
a2.31 and a2.32 stand in `tests/elaboration/` (`entries_in_order`,
`entries_of_tuples`, `tuple_pattern_of_one_entry`).

## Landing B: the rest of the unit

- a2.33: LUS2023 for a tuple type where a value is expected, LUS2036 for
  a tuple value where a type is expected (LUS2001 today).
- a2.30: a tuple with no type to take names the first field that holds
  the local, and adds no field of its own (it adds an equality today, so
  `tuple_holders.lus:5` is LUS2001).
- a1.24: a proposition of its call is a `ghost` type stated of values,
  marked or not, `type { }` included (`found_in_scope` today takes only a
  `proposition` class or an `external` former). The LUS2053 warning reads
  the same stages.
- a1.25: a proposition with an unknown, answered at the end of its
  statement by the hypotheses that unify, innermost first, the next tried
  where a later proposition is left with no answer.
- A default on a value parameter of a former whose class runs (LUS2022
  today): `audit/library/programs/type_parameter_default.lus`,
  `default_on_parameter_of_former.lus`.
