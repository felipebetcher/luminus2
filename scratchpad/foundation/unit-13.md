# Unit 13: places

Decision 1.11, as the structure of `s2 f2` and `s3 f1`. Rows: a4.4 (the
`move_field` half), a4.8 to a4.14, a4.31; also
`a6/p2/defect_after_operand.lus` and the message of
`s3/probes/param_ptr.lus`.

## What each program says today (tests/std as root)

- `a4/m2/paths.lus`: LUS9003 at 10, 14, 18, 25, 31, 42; LUS7001 at 34;
  LUS2038 at 44 as marked; at 3 and 46 `at_cell` and `index` are not in
  `tests/std`.
- `a4/m2/binder_cells.lus`: LUS9003 at 8, 16; LUS2011 at 12; LUS3001 at 25.
- `a4/m2/move_field.lus`: LUS9003 at 10 (a term the checker's own rules
  refuse); LUS4005 at 13, the variant half, not this unit's.
- `defect_after_operand.lus`: LUS9003 "this after an operand".
- `param_ptr.lus`: LUS9003 "the address of a field of a local" at 3, 4.

## The cut of the plan

- **a4.13, line 25 of `binder_cells.lus`, goes to unit 14 with a4.3.**
  `total` there already has a cell: it is bound by a statement and its
  address is taken in the loop that follows. The LUS3001 is the second
  read of a cell not being the first value, which is "reading is
  knowing" (a4.3, `reading_is_knowing.lus`, which fails the same way in
  straight code). The map itself names that row as the cause. The
  program goes into `tests/` with that function marked LUS3001, and unit
  14 removes the mark.
- **`index`, `at_offset`, `at_cell`, `retype` and
  `element_fits_in_array_of_one` are copied into `tests/std/memory.lus`**
  from `library/memory.lus`, as written there. `paths.lus` and
  `param_ptr.lus` need them; each `external` already has its row in
  `model/README.md`. `library/` and `model/` do not change.

## The structure

**The place.** `places.rs` reads an operand's path once into
`Place { root, steps }`:

- the root: a local with no cell (a value held in the program), the cell
  at an address (a local with a cell, or `e.dereference`), or a value in
  no place (a call, a `.pointer`);
- the steps: `Field(token)`, `Index(node)`, `Dereference`.

A walk takes the steps in order and stands at one of three:

- `Value(v)`: in no cell; a field is a projection;
- `Cell(a)`: the cell at the address `a`; a field is `field_address`, a
  term;
- `Element(a, i)`: element `i` of the array at `a`, not yet reached.

Each step decides by its kind and the type it stands at, never by
looking ahead. A field or an index at a `Pointer` goes through it:
at a `Value` the address is the value, at a `Cell` it is loaded first
(`read`, bound in front). So `vector.buffer[i]`, `p.dereference.x`,
`at.left.pointer.dereference` and `h.items[i]` are no cases of their own.
An index of a value in no place binds it to a cell for its statement,
which ends after the statement. A step after an element reaches it by
`index` (the address), or reads it whole where the use is a read and it
is copied.

Three consumers then match on where the walk stands:

| | `Value` | `Cell(a)` | `Element(a, i)` |
|---|---|---|---|
| read | the value (`records.rs` for fields written) | `read` / `move_out` | `read_at` / `move_out_at` |
| write | `records.rs`, fields at any depth | `write` | `write_at` |
| `.pointer` | LUS2038 | `a` | `index(a, i).cell`; erased, `at_cell(a, natural(i))` |

In an erased position no load is written: a load step is LUS2011 as
today, and an address path stands as a term.

This replaces the path part of `operand` (`expression.rs`, the seven
prefixes, `ends_in_pointer`), `loops::write`'s case tree with
`written_through`, `cells::element` and `cells::written`. `records.rs`
stays as the write consumer at `Value`, taking a path of fields in place
of one field (`mutable w.pair.left = 5` today names a step never
written). The steps stay apart from `addresses::Step`: those are the
erased side read back from a term, by field number; unit 33 widens them.

**A binder with a cell.** Whether a binder has a cell is answered once
for every binder of a statement by the walk `blocks.rs` already makes of
it (the scopes of rustc's resolver): it keeps the token of the binder
of each name, and a mention `x(.f)*.pointer`, `x(.f)*[i]` or `mutable
x(.f)*[i]... = e` marks the binder it resolves to. One more output of
that walk, beside `writes`, in `OfStatement`; O(the nodes). The
elaborator asks it by the binder's token where it binds: a statement's
local, a pattern's field (a binding and a branch), a parameter of a
function or a lambda. A statement binder gets its cell after its
statement, as today; one whose scope is a body (a parameter, a field of a
branch) at the head of that body. `cells::address_taken`, its scan of the
rest of the block at each binding (quadratic), and the
`Elaboration::address_taken` set go. So does "a type that holds an
`Array`" (`holds_array`, and its clause in `blocks::writes_cells`): an
array local that is only used whole is a value, as in Rust and C.

**A whole write** of a local with a cell checks the value against what
the cell holds, not infers it alone: that is the LUS7001 of
`paths.lus:34`. `move_field.lus:10`, the fault, I find in the read of a
`linear` field at a field address and fix at its cause.

**`expression.rs` split by subject (`s2 f5`)**, after the place is out:
casts and equal types, blocks and statements, functions and lambdas,
signatures, tuples, constructors, each a module. It is a move with no
change. Unit 8 rewrites calls and entries in the same file, so I make the
split last, after rebasing on unit 8's first part, and tell units 1, 6
and 8 which functions moved where.

## Programs in `tests/`

- `tests/memory/paths.lus`: `paths.lus` (with `defect_after_operand`'s
  two reads), entries named as unit 8 has them.
- `tests/memory/binder_cells.lus`: with `param_ptr`'s three functions;
  line 25 marked LUS3001 for unit 14.
- `tests/memory/move_field.lus`: the `handle` half.
- Existing programs that assumed an array local is a cell are read
  again; where one changes it is because the rule changed.

## Order

1. The table of binders with a cell in `blocks.rs`, used by statement
   binders; `address_taken` and `holds_array` go. Run `tests/memory/`.
2. `places.rs` with the read and the address; `operand` calls it.
3. The write; `loops::write` and `written_through` go.
4. Binders of a body: parameters, branch fields, lambda parameters.
5. `make()[i]`, the erased `x[i].pointer`, the LUS7001, `move_field`.
6. Rebase on `origin/main`; split `expression.rs`; `check.sh`; the
   closing run.

Size: about 3,000 lines changed in `compiler/crates`, the split aside.
