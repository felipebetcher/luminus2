# Unit 39: niches

Row a7.18 (`a7/m2/niche.lus`), `s3 f6`, and the oracle mutants unit 10
left owed for `InstanceGrows`, `NoLayout` and `CopyFails`.

## What stands on `main`

- `layout.rs` builds a `Layout` value; `rep.rs` and elab `valid.rs` read
  one back. Each numbers the twelve constructors of `Layout` and the
  kinds of `Scalar` on its own (`layout.rs:65`, `rep.rs:40`,
  `valid.rs:64`), and `known.rs` (`is_layout`) checks the library's
  `Layout` against a fourth list, of field shapes.
- The niche of an unsigned field is read by `bound_of`: four forms,
  `NaturalLessOrEqual` of `natural(f)` and a numeral either way round, one
  step of a definition. `f != 0` and `f == c` give nothing, and a tuple
  takes no niche (`declared.is_some()`). The rule (`compilation.md`,
  Layout) already says the general form.

## How others do it

- **rustc** (`rustc_abi`). A scalar carries a `WrappingRange` of valid
  values; a layout keeps its `largest_niche`, the scalar with the most
  invalid values, and an enum reserves values next to the valid range
  (`Niche::reserve`). The ranges come from the type: `bool`, `char`, a
  reference, a tag, and `NonZero*` through an attribute only the standard
  library may write (`rustc_layout_scalar_valid_range_start`); pattern
  types (`u32 is 1..`) are the way a program would state one. One range
  per scalar, never a set. Two choices make layouts hard to predict: a
  struct's fields are reordered to put the largest niche at an end, and
  an enum is laid out both tagged and niche-filled and the smaller is
  kept. Cost: O(fields) per layout, held by a query.
- **Swift.** A type has a count of extra inhabitants (bit patterns no
  value has: low pointer values, a `Bool`'s 254) and spare bits (bits no
  value sets). A single-payload enum uses the extra inhabitants, a
  multi-payload one the spare bits all payloads share. Under resilience
  the count is read at run time from the value witness table, so the
  layout of a generic type is not known where it is compiled.
- **What stated refinements add.** A refinement is a ghost field the
  arithmetic already reads, so a range is whatever the program states and
  decided arithmetic reads to a comparison of the field's number with a
  closed number. No attribute, no list of forms, and the layout follows
  from the type as written. What stays out, to keep it predictable: no
  reordering, no choice by size between shapes (the niche shape applies
  where its condition holds), and no search: a fact that relates two
  fields, or that the arithmetic would need to combine facts to bound,
  bounds nothing. The facts' set is one interval less some points, so its
  least wrapping range is found in O(k log k) for k points, never by
  searching values.

## What the unit builds

1. **One decoder** (`kernel/src/rules/layout_node.rs`, new):
   `LayoutNode<V>` with a variant per constructor of `Layout` and its
   fields by name, `ScalarKind<V>` (`Number { signed }`, `Byte`,
   `Address`, `Code`), the one place their numbers are written (`from` /
   `parts` and the shapes `known.rs` checks). `Check::layout_node(value)
   -> Result<Option<LayoutNode<Value>>, Wrong>` and
   `Check::scalar_kind(value)` read a value at its weak head;
   `Check::layout_value(LayoutNode)` writes one. `layout.rs` writes
   through it, `rep.rs` and `valid.rs` read through it, `known.rs` checks
   the library's `Layout` against its shapes. Called by units 36, 48,
   49, 56 by that shape. About 150 lines removed.
2. **The niche of a field read by decided arithmetic.** `reading.rs`
   gains `Check::read_facts(hypotheses) -> Reading` (the hypotheses of
   `read_hole` without a goal; `read_hole` calls it). `laid_record` reads
   every ghost field of a record, a constructor or a tuple once: each
   fact and difference of one unknown that is `natural` of an unsigned
   field (`reads_number_of`) bounds or removes values; an `Equal` or its
   negation at the field's own type with a closed side
   (`fixed_relation`, the reader decided arithmetic already uses for
   group 1) is the same comparison through the view. The values left are
   an interval less some points; the niche leaves out the longest
   wrapping run of left-out values, the lowest of equals. A proposition
   the reading cannot read (an unknown of the run) leaves the layout
   stuck, so an answer never depends on what was not read. `bound_of`
   and `natural_less_or_equal` go. The facts are read at the arguments
   of the type, not as declared: the layout of `T(200)` is a layout of
   its arguments already, and a bound by a parameter is then closed.
   Facts that leave no value make no niche (a clause in
   `compilation.md`). Cost: one reading per ghost field of a record laid
   out, kept with the layout in the cell of the call.
3. **A tuple takes niches as a record does**: the same path, with the
   tuple's own telescope for the variables. `tests/memory/layouts.lus`
   `loose` becomes 1 byte.
4. **The mutants owed** (`luminus_cli/tests/oracle`), each with its
   licence read off the block:
   - `NoLayout`: a definition that runs, that no member of its block
     calls, gains a last binder of type `Poison` (a declared type of
     class `free` with no layout) in its type and its function alike.
   - `CopyFails`, `InstanceGrows`: the operators unit 10 named, written
     once I have read `copy.rs` for what an argument can be rewritten to;
     where one needs a program that gives it a place, the program is
     added beside the row.

Rows: a7.18 by `tests/memory/niche.lus` (the audit program), and the
cases of 2 (`!=` and `==` at the field type, a definition read to a
comparison, two bounds, a wrapping run, a fact relating two fields
ignored) in `tests/memory/layouts.lus`.

## What others meet

The decoder replaces the three numberings: unit 36 (some-types) and
unit 38 build on `layout.rs` after this, and unit 48/49 read layouts
through `layout_node`. I tell #494 when it lands.
