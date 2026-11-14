# Unit 8: entries of calls, tuples and patterns

The rule is `language/syntax.md`, Application, "One order" and "Names at a
callee that runs" (`be49ac3`). Built in two landings, so that the other
units write their programs by the new rule as early as possible.

## Landing A: the one reading, and every program level with it

- `call.rs`, `read_entries`: one walk over the entries with a cursor
  over the binders. `name = e` fills its binder, which must stand after
  the cursor; any other entry fills the next written binder after the
  cursor. So an accepted list reads every entry by its place.
  - LUS2058, a new row: a named entry for a binder before the cursor that
    nothing filled, or an entry with no place left while a written binder
    before the cursor is open. One diagnostic for the list. Its fix
    rewrites the entries in order, each where the names say it was meant
    (named entries by their name, the others the open written binders in
    order); no fix where that reading has no binder for some entry.
    `get(index = mid, vector)` becomes `get(vector, index = mid)`.
  - A named entry for a binder an entry before already filled by its
    place is LUS2055, as today: `f(x, a = 1)` against `(a, b)` reads `x`
    as `a`.
  - LUS2059, a new row, one for each entry: at a counted callee, an entry
    that is neither `name = e` nor the bare name of the binder it fills.
    The fix replaces its first token with `name = token`; no fix where the
    entry is the bare name of another binder of the callee. `_` is an
    entry like any other: `.Some(value = _)`, `(first, second = _)`.
  - One entry: a bare name that names a field of a constructor or tuple
    fills that field. A tuple pattern of one bare name that names no
    field is LUS2011 (a2.32); a constructor of one entry is read by place,
    so `.Some(x)` is LUS2059 and `.Successor(k)` at an erased type passes.
  - A lambda's list is read by place as at an erased callee: its bare
    names are new names, and an implicit binder it binds by name stands
    at its place (LUS2058 otherwise).
- `expression.rs`, `call_with`: today a second reading of entries, by name
  then the first open binder, for the calls of a loop (its invariants)
  and of a member a block binds. It becomes the checker's operands as a
  prefix and the written entries through `read_entries`, so one text
  reads every list. A loop is counted, so an invariant with no name is
  LUS2059 with its fix, in place of the LUS2008 of today.
- `luminus_syntax`, `Statement::node_text`: the text of an entry, for the
  fix that reorders.
- `luminus_diagnostics`: rows LUS2058 and LUS2059.
- The programs, by the fixes, applied in rounds by a script over
  `luminus check --format json` (in the scratchpad, not committed):
  `tests/` (282 files), `tests/std` (and the reorders of `7e0868d` where
  it copies `library/`), and `scratchpad/foundation/audit/` (733 files).
  By hand: the bare names of another binder, and marks a fix moves. A
  check of `library/` and `examples/` cross-checks #965's classes: no
  LUS2058 or LUS2059 should appear there.
- Rows closed: a1.23 (`bare_names_one_reading`), a2.31 (`names_in_place`),
  a2.32 (`tuple_one_entry`), their programs judged again against
  `be49ac3` and moved into `tests/elaboration/`.
- The empty code block after the example of Application goes.

## Landing B: the rest of the unit

- a2.33: LUS2023 for a tuple type where a value is expected, LUS2036 for
  a tuple value where a type is expected (LUS2001 today).
- a2.30: a tuple with no type to take names the first field that holds
  the local (LUS2001 today, `tuple_holders.lus:5`).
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
