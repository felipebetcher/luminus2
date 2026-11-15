# Unit 14: the rest of paths

## What it stands on

- `luminus_elaborator/src/places.rs`: `Place { root, steps }`, the walk
  (`reach`, `taken`, `At`) and its three consumers.
- `expression.rs`, the walk of postfixes, which makes the root of a place.
- `measure.rs` (`gap`), the candidates a loop's tests give.
- `tokens.rs` (`thawed`), a `Frozen` that answers a request, and the
  `Frozen` of an address in read-only static data.
- `addresses.rs` (`read`, `Relation`) and `pieces.rs`, the cut and the
  mend by field.
- The kernel's `cells.rs`: `field_address`, the frame of a cell type,
  `FieldCell`, `Piece`.
- `literals.rs` (`constant_address`) and `constant_frozen` of
  `tests/std/memory.lus`.

## The LUS5005 of the loop is a read

The candidate `truncated_difference(natural(n), natural(total))` was never
made. `gap` typed the operand `total` by the local the name binds. For a
local with a cell, that local is the cell's address, so walking the read
`total` at `Pointer(u64)` failed. The fix: the operand that is a name is
walked first, by inference, and the other operand at the type it reads.
The row stays here. `binders.lus` `looped` and both halves of
`reading_is_knowing` pass.

A read of an element did not take its equation apart. Now every read
ends in `places::known_read`: a cell read through `expression::read_at`,
and an element read through `element_read`. So
`read_element_is_content.lus` passes (#965).

Landed in step 1: `a25f8fc`, rows a4.3 and a4.13, and the library
program.

## What is left, by step

1. **A constant as a root.** A constant named with steps that reach memory
   becomes a root of the place. `.pointer`, an index and `.dereference`
   all reach memory. The walk starts at the cell `constant_address(c)`
   (`At::Cell`):
   - a field step is the `field_address` term;
   - an element at any index is read through the `Frozen` by `read_at`,
     owing `i < n`;
   - the address of an element is `at_cell(address, natural(i))`, a value
     form;
   - `.dereference` is read through the `Frozen`.

   This replaces the case `.pointer` of a constant in `expression.rs`
   and its LUS9004 "a step after the address of a constant". Rows a3.41,
   a3.42 and a3.43, and a5 `frozen.lus:30`.
2. **A `Frozen` at the root answers below it.** `thawed` reads a
   `Frozen` at the root of the asked address (`addresses::read`), and
   the cut takes the access it gives down to the field. Then a `Frozen`
   of a record answers a read of its field. That covers `frozen.lus`
   `field` and the fields of a constant.
3. **A `tracked` or erased field at a cell.** A field with no cell
   (`FieldCell::None`) is the projection of the content the access
   holds. The walk then stands at a value. Where that value is used, the
   cut takes the token out (`Piece::Token`). Row a4.20.
   - a4.19 (`swap`) passes as it stands, and its program goes into
     `tests/`.
4. **`outer`.** The kernel gets a rule for the call of the role `outer`:
   - where `field` normalizes to `field_address(r, f)`, the call is typed
     `Pointer` of `r`'s cell type, and it converts to `r`;
   - any other `field` is LUS2011.

   `outer` goes into `tests/std/memory.lus`. Row a4.45.
5. **A packed record.** `Unaligned` goes into `tests/std/bytes.lus`.
   - At a cell of `Unaligned(R)`, a field step reaches the cell of
     `Unaligned(F)`: the frame of `R` at alignment 1.
   - A read at the end of such a path unpacks, and a write packs.
   - The cut of an access to `Unaligned(R)` by field goes through to
     `R`'s fields.

   Row a4.48.

## What others call that changes

- `places::Root` gains the constant root (units 26, 36, 37, 38, 46 and
  47 build on places).
- `thawed` reads by the root (`tokens.rs`, units 16 and 26).
- The kernel's frame of a cell type reads `Unaligned` (unit 39, layouts).
