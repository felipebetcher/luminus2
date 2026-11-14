# Phase 23a: `Valid` and bytes

`language/proofs.md`, `Valid`, taken whole, and the two owes of
`phases.md`.

## What stands today

- `rep` is an external of the prelude that nothing computes. `Filled`
  of a record with no array has one value by eta, which is all
  `contents.rs` uses; `Filled` of an array is stuck. The two lines of
  `waits.txt` are that.
- Nothing names `Valid`, `Kept`, `Plain` or `to_bytes`. LUS3005 exists
  and is raised nowhere.
- `library/bytes.lus` checks against `tests/std` with 27 errors: 8
  names `tests/std/memory.lus` lacks, 11 list lemmas the test prelude
  lacks, `BoundedScalar` refused as no type (356), three `.Reflexivity =
  equal_yes_gives_equal(..)` not inferred (LUS2002), `Filled` of an
  array (2711) and of `Unaligned` (2759), which need `rep`, and one
  budget passed (2728, 16 s of the run).
- The owed read through a local: `z: ghost Array(u8, 3) = update(..);`
  then `content_at(z, j)` fails, while `z = update(..)` with no type
  passes. The binding through a written array type is the cause to
  find.

## The design

A proof of `Valid` is a term the elaborator writes and the kernel types
as any term: the six fields of the record. No rule of `Valid` is in the
kernel. What makes that cheap is that `Reads`, `whole`, `Bounded`,
`Filled` and `serialize` are definitions of the library over `layout(T)`
and `rep(value)`: once `rep` computes, each is computed by conversion,
and a proof of one is a proof by computation (proof by reflection, as
Rocq's `decide`, and CompCert's `decode_encode_val` stated over the
same three kinds of byte: undefined, a number, a piece of an address).

1. **`rep` computes** (`luminus_kernel`, `Known::Rep`, beside
   `layout.rs`), read where a rule that compares opens the call, as
   `layout` is. By the layout of the type: an integer is
   `fixed_integer_bytes(x)`, a `Byte` is `[b]`, an address
   `address_rep(at)`, whatever the value; an array is `rep_cells(cells)`;
   a record the nested `(head, tail)` of `rep` of each field with bytes,
   `()` at the end; a type of several constructors, where the value is
   a constructor, `.Error` for each one before it and `.Ok` of its
   record (`Last` alone for the last). `fixed_integer_bytes` and
   `address_rep` are of `bytes.lus`: the block states the members it
   read, as it does `from_bits` (`Run::literal_of_bits`); `rep_cells` is
   stated by the prelude. Stuck where the layout is, or where the value
   of a type of several constructors is no constructor.
   This closes the second owe: `Filled` of an array converts to
   `FilledCells` of its cells, so `contents.rs` asks the cells where the
   type is an array, and `held` of an array in hand is that proof.
2. **The read through a local**: found at its cause in
   `contents.rs`/`through_sized` with the written array type.
3. **`tests/std/bytes.lus`**: the declarations of `library/bytes.lus`
   the programs need, as written there, and the list lemmas of
   `library/prelude.lus` they name added to the test prelude. Each error
   above weighed against `language/`: fixed in the library where it is
   wrong, in the compiler where it is.
4. **The hole of `Valid`** (`luminus_elaborator`, `valid.rs`, a stage of
   the decisions of proofs, as `contents.rs` is), in the order of
   `proofs.md`:
   - `whole(layout(T))` evaluated: `.Yes` or LUS3005 (no bytes are a
     value, or the layout is not known);
   - `long` a goal of decided arithmetic, with the steps of the lengths;
   - `to_bytes(item)` at its own type: `to_bytes_reads_back`,
     `length_of_bytes_is_size`, `Filled` as its hole, `held_bounded` of
     a value in hand;
   - otherwise the bytes are evaluated to their spine, a cell at a time
     to its weak head, so `append`, `replicate`, `fit`, `serialize` and
     `to_bytes` at another type are read by the definitions themselves
     and no reader of my own; the spine ends in `.Nil`, or in
     `contents(numbers(values))` read by index, or is stuck there
     (nothing past it is read);
   - the value read by the layout of `T`: an integer the literal of
     closed numbers, or `from_numbers` of the `u8`s where they are not
     closed; a `Byte` the byte; an address `address_as(of, T = T)` of
     eight pieces of `of` in order; an array the list of its cells; a
     record its constructor or tuple; a tag from closed numbers, or from
     a `u8` of the scope as the `match` on `t == i` of `proofs.md` with
     `tag_after`, `tag_past`, `tag_past_last`; a niche from closed
     numbers;
   - `read` by computation: one prover for a type that computes to
     `Unit`, a tuple of such, or an `Equal` whose sides convert, the
     lemmas `numbers_read_as_integer`, `numbers_at_read_as_integer`,
     `number_at_reads_as_byte`, `pieces_of_retyped_address_are_same` at
     the scalars that do not compute;
   - `filled` by `contents.rs`, `bounded` by `held_bounded`, the two
     `retyped_*` lemmas, or the two goals of arithmetic of an address
     not in hand.
   LUS3005 names the byte or the field that failed.

   **The cost** follows the layout of `T` and the bytes as written,
   never the count of an array:
   - `to_bytes(item)` at its own type: three lemmas, O(1).
   - Bytes that are `contents(numbers(values))` at a plain type go
     through the hole of `Plain(T)` at `values`, and at an array that is
     `array_of_plain_is_plain`, by recursion in the library: O(the nodes
     of the layout of the element), whatever `n` is, closed or not.
     `Array(u8, 1 << 20)` over numbers is one lemma and the hole at
     `u8`.
   - `whole` at `Array(E, n)` with `n` not closed does not compute
     (`whole` matches on `n`); it is `array_of_whole_is_whole`.
   - Bytes written out cell by cell cost the cells written, read in a
     loop. Where every one is a closed number, the list is taken as
     `contents(numbers(l))` of a literal `l` (one node, which converts
     with it) and goes the way above, so no proof nests per cell.
   - Bytes of other forms read cell by cell build a value of that many
     cells and a `read` of that many fields: a nested tuple, which the
     kernel types nesting per cell, so its stack is the bound and a long
     one is refused at it. That is the case of a large array of
     addresses or of tagged values over bytes written out one by one.
5. **`Kept` and `Plain`**: `.Alone` where the part converts to `1`,
   `.Exact` otherwise with `same` by computation or
   `read_and_padded_bytes_are_to_bytes`; `Plain(T)` the hole of `Valid`
   under its two binders, at an array `array_of_plain_is_plain`.
6. Programs in `tests/memory/` (no new folder, so no new feature), the
   oracle's operator for what the kernel now checks (`rep`), and the
   two lines of `waits.txt` out.

Built and committed in that order, each a commit with its programs.
