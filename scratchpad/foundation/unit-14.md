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

Landed in step 1 (`c1b37fc`): rows a4.3 and a4.13, and the library
program.

## What is built

- **A constant as a root** (`places.rs`, `Root::Constant`, `At::Constant`).
  An element is read in place through the constant's `Frozen`. The
  address of an element at a closed index is `at_cell`, a constant the
  checker computes. At any other index the address is made by `index`.
  Rows a3.41, a3.42 and a3.43, and `frozen.lus:30`.
- **A `Frozen` above the address asked** answers a request: thawed at its
  own address and cut down (`tokens.rs`, `thawed`). A read that thawed
  freezes again right after itself, in front of its statement
  (`places::known_read`, `tokens::refrozen_in_front`).
- **The kernel's value forms of addresses**
  (`luminus_terms::Known::AddressForm`, `constant.rs`):
  `constant_address`, `text_address`, `at_offset` and `retype`, each
  given value forms, and the address of a field inside one.
- **A field with no cell** is read off the content
  (`cells::content_field`, `tokens::token_of_field`). Rows a4.19 and a4.20.
- **`outer`** (`Known::Outer`, `typing.rs`, `outer_result`; `equation.rs`).
  Its call is typed as the record's address and converts to it. A
  `field` that is no field address is `Wrong::NotAFieldAddress`, LUS2011.
  Row a4.45.

## What is left

- **A packed record** (a4.48). `Unaligned` goes into
  `tests/std/bytes.lus`. The kernel's frame of `Unaligned(R)` is `R`'s at
  alignment 1: each field's cell holds `Unaligned(F)`, with
  `pack(field(unpack(v)))` as its value. That needs `pack` and `unpack`
  known to the kernel (roles), with `unpack(pack(x))` and
  `pack(unpack(x))` computing, so that a cut and a mend give back the
  content. A read at the end of such a path unpacks, and a write packs.
  This meets unit 37's `constructor_fields` in the kernel's `cells.rs`
  (it sits in front of that call), and unit 48's `rep` at `Unaligned`.

## What others call that changes

- `places::Root` gains the constant root (units 26, 36, 37, 38, 46 and
  47 build on places).
- `thawed` reads by the root (`tokens.rs`, units 16 and 26).
- The kernel's frame of a cell type reads `Unaligned` (unit 39, layouts).
