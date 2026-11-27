# Unit 36: some-types

The rows: a1.27, a1.28 (`a1/p2/some_pointer.lus`); a4.5, a4.15, a4.21,
a4.25 (`a4/m2/some_type_cell.lus`); a4.22, a4.23, a4.24
(`a4/m2/views.lus`); a7.21 (`a7/m2/some_type_layout.lus`); and
`library/programs/some_type_by_name.lus`. Unit 33 left one: the cut
through `Divisible` of a field that mentions another.

## The design

1. **One reader of a some-type.** A some-type is a tuple type whose
   binders are erased but the last, the value, by its shape: no name
   (`self` is a label, not the identity). One kernel reader,
   `Check::some_type`, read by the frame of a cell (`cells.rs`), the
   layout, and the elaborator (`some.rs`, `fields`), which today reads
   the name `self`.
2. **Where a some-type is formed and packed.** A bare former where any
   type is expected, not only where a type is written
   (`expression.rs`, `check_form`); a value of the full type packed
   where a content of a some-type is expected (`initialized`).
3. **`x.pointer`.** The cell of a local of a `type` applied is at the
   some-type that leaves out its positional value parameters, but those
   its layout reads.
4. **Views.** The address of a cell of a some-type `S` viewed at values
   `q`: `Primitive::View`, its parts the address then `q`, its type
   stated `Pointer(B(q))` as a field address states its; its value an
   elimination that keeps its type and `q`. An address grants nothing,
   so the rule checks only that the type is `B` at `q`; who proves the
   view is right is the move that makes a token at it.
   The two moves, one kernel rule `Primitive::Viewed { into }`, as the
   cut is: into the view, an empty cell at any `q`, a full one only at
   the parameters its content packs; back, either. No declaration of
   the library can state them for every some-type (the binders left out
   are a telescope), so no `external`, no row of the model.
   The search: a step `View` of an address (`AddressStep::View`,
   `addresses::Step::View`), its relation, its cut (the full move only)
   and its mend (the move back).
   The elaborator views an address where `Pointer(B(q))` is asked and
   `Pointer(S)` found: in an erased position `q` by unification; where
   code runs, from the access in scope, the parameters its content
   packs, or, of an empty cell, by unification, the move made there.
   A field whose type mentions erased fields only is viewed the same
   way, the view of the address of its cell.
5. **From unit 33.** The cut through `Divisible` of a field that
   mentions another: its piece is the family at the field's cell, the
   some-type.

## Research

- Rust: a pointer to an unsized type is fat, its metadata (length,
  vtable) carried at run time. Here the parameters are erased, so the
  pointer is thin and the layout is the same at every value of them,
  as `compilation.md` says; what Rust keeps at run time is kept in the
  access, a ghost value.
- ATS: a view `[n:nat] array_v(a, l, n)` is an existential over the
  index, opened and closed by proof functions; those are the two moves
  of a full cell. `a? @ l` at any type of the size is the move of an
  empty cell.
- Low* and KaRaMeL: a field `Ghost.erased` takes no bytes, so a
  dependent pair whose first component is erased is laid out as the
  second; that is the layout of a some-type.
- VST `field_at` and Cogent have no dependent record field: VST's
  `reptype` fixes each field's type by the struct alone. Here a field
  that mentions others has a cell of a some-type, and a view gives it
  its type at values only where an access states them.

## What stands

- Item 2: a1.27, a4.5, a7.21 and the library program pass.
- a4.21 (`p.value` through a cell of a some-type) passed already.

## What is left

Items 1, 3, 4, 5; a1.28, a4.15, a4.22 to a4.25; the programs into
`tests/`.
