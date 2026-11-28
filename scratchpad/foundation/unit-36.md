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

## The trusted list

The forms the checker has built in are listed in `language/README.md`
(What is trusted, the memory built into the checker) and in
`model/README.md` (The forms the checker has built in), each with its
lemma. The view adds two, in the commit that builds them, each in both
lists:

- the address of a view, `Primitive::View`: the address of a cell of `S`
  at the values `q`, of type `Pointer(B(q))`. Its rule checks that the
  type is `B` at the values it names; it trusts nothing more than the
  address of a field does, the same address at offset zero, and its
  lemma is of the kind of `field` in `builtin.v`.
- the two moves, `Primitive::Viewed { into }`. The model owes, written
  `owed` until a lemma is:
  `access l S (Init (q, v)) p ⊣⊢ access l (B q) (Init v) p` and
  `access l S Uninit p ⊣⊢ access l (B q) Uninit p`, which hold since a
  some-type is laid out as its value (erased fields take no bytes). The
  rule checks that one token is an access at `S` and the other at its
  view, at one address and part, that the view's type is `B` at the values
  the move names, and, for a full cell, that those values are the ones
  the content packs. It takes on trust only that the two accesses are
  one.

## Why the address of a view is a form of its own, not `retype`

`retype(T = S, U = B(q), at, fits)` adds nothing to trust, but its
premise `fits: size(U) <= size(T)` asks a layout of `S` wherever the
view stands, and a view needs none: an address grants nothing. So it
refuses a program the text allows, the smallest a ghost address of a
some-type whose layout reads its parameter, viewed at the full type:

```
Sized = type (n: Natural) { (items: Array(u8, n)) };
f = function (p: ghost Pointer(Sized)) -> ghost Pointer(Sized(2)) { p };
```

`size(Sized)` is stuck, so `fits` cannot be proved. Asking the premise
only where the view runs does not help, since it is a binder of the
`external`, asked wherever `retype` stands. Whether the library or the
examples have that shape is not checked yet: grep for a `Pointer` of a
`type` whose layout reads a parameter, standing where nothing runs.
A form of its own costs one row of the built-in forms, proved as the
address of a field is, and about ten places of the kernel that match a
primitive (`form.rs`, `store.rs`, `typing.rs`, `evaluate.rs`, `quote.rs`,
`convert.rs`, `copies.rs`, the printer, the oracle's `copy.rs`), as
`FieldAddress` does. It refuses no program, and `language/` keeps its
text. Decided: the form of its own.

## What stands, on `main`

- Items 1, 2 and 3: a1.27, a4.5, a4.15, a4.21, a7.21 and the library
  program pass, in `tests/memory/some_type_cells.lus` and
  `some_type_layout.lus`. `Check::some_type` is the one reader of a
  some-type; `some::of_cell` and `Check::lays_out` the cell of a local.

## What is left

- Item 4, the views: a1.28, a4.22, a4.23, a4.24, a4.25. In order:
  1. `Primitive::View`, its parts the address then the values `q`, its
     type stated; its value an elimination that keeps its type and `q`
     (`Elimination::View`, beside `Elimination::Address`), so quote
     writes it back.
  2. `AddressStep::View { from: S, values }` read off it in
     `Check::address_step`.
  3. `Primitive::Viewed { into }`: the draft rule is
     `unit-36/viewed.rs` beside this file, which still reads the view's
     address as `retype`; read `from` and the values off the new step
     instead, and the values of a move can then be read off the address
     in place of being parts. Every site that matches `Primitive::Cut`
     treats `Viewed` as a move (`Head::Unopened`).
  4. The search (`addresses.rs`): `Step::View`, its relation by
     conversion of the values, its cut (`tokens/address.rs`, `cut_down`:
     the full move only, so a4.24's LUS4018 holds) and its mend (the move
     back, in `tokens/mend.rs`, `piece_at` and `by_address`, where no
     shell is). Unit 34 adds the cut and mend of a range and a cell to
     `Step` beside it, `Relation::Covers` with a window: whoever lands
     second merges the other's arm.
  5. The elaborator views an address where `Pointer(B(q))` is asked and
     `Pointer(S)` found (`expression.rs`, `check_inferred`): where nothing
     runs, `q` by unification; where code runs, from the access in
     scope, the parameters its content packs, or, of an empty cell, by
     unification with the empty move made there. A field whose type
     mentions erased fields only is viewed the same way, the view of the
     address of its cell.
  6. The rows into `tests/memory/`, the two rows of trust, the lines of
     `compiler/architecture.md` and the crates' `CLAUDE.md`.
- Item 5, from unit 33: the cut through `Divisible` of a field that
  mentions another, its piece the family at the field's cell, the
  some-type (`divided.rs`, `divided_fields`).

## What the documents do not say

- `some::formed` walks the head to tell whether a former is a some-type;
  where it is none, the head is given up (`some::given_up`), or the
  checker reports LUS9003.
- A new test that makes a pair of features meet changes
  `tests/meetings/pairs.txt`: run `-- net=meetings write-table` before
  landing.
- `/tmp/unit36/rows.sh` was this session's script to check the row
  programs; `luminus check --root std=library FILE` does the same.
