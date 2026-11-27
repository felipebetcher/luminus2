# memory.md against the compiler, after the rewrite

The text is `language/memory.md` at the head of `main` (`0023f25`). The
compiler is the binary of `map.md`. Each program is in `m2/`, and passes
when its rule is built: accepted, or refused with the marks it carries.
`run.sh` runs a program with `tests/std` as the root `std`. With `-l` it
uses `library/`, for `index`, `slice`, `outer`, `Aligned`, `std.simd` and
`std.bytes`'s `Unaligned`, which `tests/std` does not hold. The programs
that need `-l` say so on their first lines.

Only the rows that are not `whole` are listed.

| Rule | State | What is missing | Program | Mechanism |
|---|---|---|---|---|
| Addresses: `0 < a` and `a + size(T) < 2^64` of every `Pointer`, with or without an access | part | `placed` gives the bound with an access; with no access, a `Pointer` in hand is not shown `Bounded` | `m2/address_bound.lus` (LUS3001 today) | own |
| A cell and its content: a content is full when `.Initialized(v)` holds no array with a cell not full | part | a variable of a variant type, or of a `linear` type, is never shown full | `m2/full_variant.lus` (LUS4005 at 6, 7, 10) | 1.9 |
| `Access`: the value read is the content, by conversion ("reading is knowing") | part | two reads of one cell are two values: a fact on the first does not hold of the second, in straight code and in a loop. `map.md` had this `whole`; the program is new | `m2/reading_is_knowing.lus` (LUS3001 at 8, 15) | own |
| `Access`: a read at a type of class `linear` moves out and leaves `.Uninitialized` | part | a variant cannot be moved out (row above); moving a field used once out of a record in a cell fails | `m2/move_field.lus` (LUS9003 at 10, LUS4005 at 13); `m2/full_variant.lus` `whole_coin` | 1.11 |
| `Access`: a cell of a some-type takes any value of it, and the access says which | none | `Pointer` of a some-type is refused (syntax.md, Some value of a type) | `m2/some_type_cell.lus` (LUS2001 at 7) | own |
| Forgetting: a cell asked empty, by an access or by `content_at(cells, i) == .Uninitialized`, has its `free` content forgotten | part | the equation form is not forgotten, so `write_at` over a full `free` cell is refused. `tests/memory/cells.lus:91` marks that refusal as expected and changes with the rule | `m2/forgetting_at_index.lus` (LUS3002 at 6, 11) | 1.3 |
| At an index: a write at an index over a `free` content forgets the cell first and leaves `update(cells, i, value)` | none | the row above | `m2/forgetting_at_index.lus` | 1.3 |
| Paths: every path that types is read, written by `mutable path = e;`, and gives `.pointer` | part | a write through an index (of an address, of a local array) and through a field then an index is not read | `m2/paths.lus` (LUS9003 at 18, 25, 31) | 1.11 |
| Paths: a field or index step goes through any number of `Pointer`s (`vector.buffer[i]`) | part | field steps are read; an index after a field is not | `m2/paths.lus` (LUS9003 at 10) | 1.11 |
| Paths: `p.dereference.x` is `p.x` | none | a field after `.dereference` is not read | `m2/paths.lus` (LUS9003 at 14) | 1.11 |
| Paths: an index of a value in no place, `make()[i]`, binds it to a local for its statement; `.pointer` of it stays LUS2038 | none | the index is not read; LUS2038 for `.pointer` is given | `m2/paths.lus` (LUS9003 at 42; 44 as marked) | 1.11 |
| Paths: in an erased position `x[i].pointer` is `at_cell(x.pointer, natural(i))` | part | refused in a result type, accepted in a body | `m2/paths.lus` (LUS2016 at 46) | 1.11 |
| A local with an address: every kind of binder has a cell where `.pointer` of it or of a field is taken, or it is indexed | part | a local of a statement has one. A parameter, a field a pattern binds and an indexed parameter array do not. A written variable whose address is taken in the loop body loses its facts (row "reading is knowing") | `m2/binder_cells.lus` (LUS9003 at 8, 16; LUS2011 at 12; LUS3001 at 25) | 1.11 |
| A local with an address: a read by name reads through the access, `mutable x = e;` writes through it | part | a whole write of a local array whose address is taken is refused by the kernel | `m2/paths.lus` (LUS7001 at 34) | 1.11 |
| A local with an address: `x.pointer` is a `Pointer` of its type with the positional value parameters left out | none | `Pointer` of a some-type is refused | `m2/some_type_cell.lus` (LUS2001 at 11) | own |
| Records: a value of several constructors is taken apart by a binding or a `match`; in the branch `.C` of a `match` on `v`, `v.f` names a field of `.C` | none | a variant value has no path in its branch | `m2/records_branch.lus` (LUS2011 at 8) | own |
| Records: in the branch `.C` of a `match` on `v`, the paths of `v` are counted in that branch | none | follows the row above | `m2/records_branch.lus` (LUS2011 at 14, where LUS4001 is owed) | own |
| Records: a use of `v` as a whole is the constructor at its fields as they are, dependent fields replaced one after the other | part | after a write of a field another field's type reads, the whole is refused, even where the fact holds, and with LUS2001 where LUS3001 is owed | `m2/records_dependent.lus` (LUS2001 at 7, 12, 16) | own |
| A record in a cell: a path to a `tracked` field is a projection of the content | part | reading a `tracked` field by its path is refused as if it were `.pointer` | `m2/record_cell.lus` (LUS2038 at 15) | 1.11 |
| A record in a cell: a field is read or written while the others stand | part | after a field is read and then written from another field, that other field's access is lost | `m2/record_cell.lus` (LUS4001 at 11, 12) | own |
| The cells of the fields: the cut of a cell of a some-type goes through to the fields of its value | part | blocked by `Pointer` of a some-type; a field that mentions others is read (`tests/memory/fields.lus` `data_of`, `grown`) | `m2/some_type_cell.lus` (LUS2001 at 16) | own |
| Views: a field's address and cell have its type at the values the access states | part | the field is read at the view; its address is not typed there | `m2/views.lus` (LUS2001 at 6) | own |
| Views: the two moves between a cell of a some-type `S` and its full type `F(p)` | none | neither move is made | `m2/views.lus` (LUS2001 at 13) | own |
| Views: a view is valid while an access states it; a use after the mend into an empty cell at the some-type is LUS4018 | none | cannot be reached while the moves are missing | `m2/views.lus` once its two functions pass | own |
| Views: in an erased position the address of a cell of a some-type is an address of the full type | none | blocked by `Pointer` of a some-type | `m2/some_type_cell.lus` | own |
| The shell: `kept` is `.Some(n)` where a write started constructor `n` | part | the start is not built, so no shell keeps a constructor | `m2/variants.lus` `started`, `record_started` | own |
| The cut: a `tracked` field comes out below part 1 where its former has a `Fractional` instance, scaled by `part_product` | part | the compiler reads a fixed list of formers (`peeked` of `tests/memory/fields.lus` passes for `Access`); no `Fractional` trait exists | Declarations: the trait `Fractional` of `memory.lus` with instances for `Access`, `Allocation`, `Stake`, `Device`, `Seen` and `A.Owned` | 1.3 |
| The mend: a token holds what the shell has if it is the one the shell names, or its type has one value as its former declares | yes (26b) | whether a type has one value is the judgment `OneValue`, a former by its instance | `Access`, `Allocation` and `Stake` state the instance, each proved by `token_one_value`. The `Open` of a descriptor (`system.lus`) is a `type` of one constructor and no field, one value by eta with no instance. `Opened` is never stored, so no mend meets it, and `Shell` has no reading in a content in the model: neither states one, and no record of `library/` or `examples/` holds either in a cell | 1.2 |
| The mend, second: at part 1 a `tracked` field must be the one the shell names | part | a token of the field's type that is not the named one is accepted. The text gives the refusal no code; the program marks LUS4019 until it does | `m2/mend_named.lus` (accepted today) | 1.3 |
| An index: a record whose one constructor refines an index is cut and mended as any other | none | such a record in a cell has no field cells | `m2/index_record.lus` (LUS2011 at 6, 10, 13) | own |
| An index: a token inside a content is used by following its path, `vector.buffer[index]` | part | field after field is followed; an index after a field is not read | `m2/paths.lus` (LUS9003 at 10) | 1.11 |
| A variant in a cell: where the access states `.C`, the cell is the record of `.C`, cut and mended with a shell that keeps the tag | none | no cut of a variant cell, no `match` on an address | `m2/variants.lus` (LUS2013 at 9, LUS2011 at 18) | own |
| A variant in a cell: `p.f.pointer` names `f` of `.C`, at the constructor of a `match` on `p`; LUS2011 where none is stated | none | | `m2/variants.lus` (LUS2013 at 23, LUS2011 at 28 as marked, but only because no variant path exists) | own |
| A variant in a cell: the tag is written by a write of the whole cell, which asks the whole access emptied or forgettable | part | the whole write works (`p/variants.lus` `retagged`); a field moved out keeping the tag from being written is not reached | `m2/variants.lus` `written` (LUS2011 at 18) | own |
| A variant in a cell: a write with `.Uninitialized` fields starts `.D`; a record, a local and a cell of an array are started the same way; LUS4005 for an empty cell beside a full one | none | `.Uninitialized` is not read as a field of a write | `m2/variants.lus` (LUS2024 at 31, 36, 40, 48) | own |
| A variant in a cell: a `match` on the address reads the tag through `Shell(p, .Initialized(v))` at the tag shape; LUS4018 with its fix at the niche shape | none | no `match` on an address | `m2/variants.lus` (LUS2011 at 56) | own |
| Arrays: the count of a local, a field or a tuple entry is a closed term or a key, LUS6002 otherwise | part | a key count is refused, and an open local count is LUS2001, not LUS6002 | `m2/arrays.lus` (LUS2001 at 4, 8) | own |
| Arrays: a `List(T)` where a `List(Content(T))` is expected is `contents(items)`, which unification and decided equality invert | none | | `m2/arrays.lus` (LUS2001 at 12) | 1.5 |
| Arrays: a value in hand has its cells full wherever a type names it | part | reads of an array in hand work (`p/in_hand_read.lus`); a hole of `Full` of a parameter, a field of one, a record holding one or a tuple of them fails | `m2/in_hand.lus` (LUS4005 at 2, 4, 5, 6) | 1.9 |
| The length of a content: stepped by the rules the library states over the functions of lists | part | the compiler steps a fixed set of functions by name (`contents.rs`) | Declarations: the length laws of `append`, `take`, `drop`, `update`, `replicate` and `contents` as rules of computation in the prelude (1.8) | 1.8 |
| At an index: the laws of addresses are rules of computation `memory.lus` states | none | the laws are declared as plain externals, and nothing reads them as rules | Declarations: the three laws of `memory.lus` as rules of computation (1.8) | 1.8 |
| At an index: an access to an array is cut where a cell or a range is asked, the pieces spelled by the table, any number of them mended in order of address | none | the search cuts records only | `m2/array_cut.lus` (LUS4008 at 6, 13, 21) | 1.3 |
| Floats: each operation computes on literals, with the precision a key found from an operand | part | `to_precision` of a literal passes the budget; a literal where the precision is a key is not read | `m2/floats.lus` (LUS9002 at 5, LUS9003 at 6) | 1.7 |
| Vectors: a list literal of `count(lanes)` items builds a vector, `[e; n]` with `n` the count is `splat(e)`, another count is LUS2001, and `lane` of a literal is its item | none | | `m2/vectors.lus` (LUS2001 at 5 to 9) | own |
| The record of a field: `outer` is typed as a `Pointer` of the record, is its address by conversion, and `field` must be the address of a field (LUS2011) | none | `outer` is read as its declared type | `m2/outer.lus` (LUS2001 at 7, 10; 12 accepted where LUS2011 is owed) | own |
| The number of an address: `Aligned(T, at)` lets decided arithmetic decide that the low bits of the number are zero | part | `placed` gives `Aligned` (`p/aligned.lus`); the arithmetic passes its budget on the bits | `m2/aligned.lus` (LUS9002 at 4, 5) | own |
| Bytes: `copy_bytes` and `freeze_bytes` | none | not read: they work on accesses at `bytes_of`, which needs the moves of tokens.md, Bytes, and `library/bytes.lus` fails at those definitions (1851, 1855, LUS2029) | A call of `copy_bytes` between two cells of `u32`, once the moves of tokens.md, Bytes, are built | own |
| Bytes: a packed record is read and written by its fields at alignment 1 | part | `pack` and `unpack` stand as calls; a field of a packed record has no path | `m2/packed.lus` (LUS2011 at 7, 10) | 1.11 |

## Counts

memory.md now states 104 rules: the 116 of `map.md`, less the 16 that
moved to other chapters, plus 4 new ones. The new ones are: an address
outlives its cell, a cell of no size is at any address, one list of the
forms that make a `Pointer`, and `.Uninitialized` as a value is LUS2024.

| State | Rules |
|---|---|
| whole | 56 |
| part | 27 |
| none | 21 |

The 16 that moved belong to the maps of their chapters:
- to syntax.md: a `Pointer` of a some-type, rebinding, the path through a
  some-type, a lambda's captures, a path that is no pattern;
- to theory.md: eta, the erased local;
- to values.md: the loop's cell, a NaN in comparisons;
- to compilation.md: `Option(Pointer)`, the backend's check of layouts;
- to proofs.md: equal array types;
- to tokens.md: the moves of bytes, the narrower cell;
- to the library: `round` and `std.rounding`, `load_lanes` and the
  vector's crossing to C.

## Defects

These are to fix before anything else is built.

1. **Accepted where the text refuses.**
   - `m2/mend_named.lus`: the mend takes an `Answer(3)` the program made
     in place of the one the shell names.
   - `m2/outer.lus:12`: `outer` with a `field` that is no field address.
2. **LUS7001.** `m2/paths.lus:34`: `mutable a = [3, 4];` on a local array
   whose address is taken; the kernel refuses what the checker wrote.
3. **LUS9003, a term the checker's own rules refuse.**
   `m2/move_field.lus:10`: a field used once moved out of a record in a
   cell.
4. **LUS9003, "the compiler does not read … yet".**
   - An index after a field or a call: `m2/paths.lus:10`, `:42`.
   - A field of a cell after `.dereference`: `m2/paths.lus:14`.
   - A write through a field or an index: `m2/paths.lus:18`, `:25`,
     `:31`.
   - The address of a field of a local, given for `.pointer` of a
     parameter and of a field a pattern binds: `m2/binder_cells.lus:8`,
     `:16`.
   - A float at a precision that is a key: `m2/floats.lus:6`.

Beside these, a defect of the suite: `tests/memory/cells.lus:91` expects
LUS3002 for a write at an index over a full `free` cell, which the text
now accepts.
