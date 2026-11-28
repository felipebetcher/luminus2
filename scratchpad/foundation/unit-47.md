# Unit 47: bytes

The plan of the unit while it runs. Its rows are in `audit/plan/plan.md`,
entry 47: a5.20, a4.47, a3.52, a6.28, a6.29.

## What was found

- `library/bytes.lus` checks today and already holds the four moves
  (`as_bytes`, `as_full_bytes`, `as_value`, `as_uninitialized`),
  `copy_bytes` and `freeze_bytes`, each an `external` whose row of
  `model/README.md` is proved ("same"). Nothing in the compiler writes
  the moves: a request at `bytes_of(at)` with the access at `at` held is
  LUS4008 ("not of one type").
- The laws of `retype` were facts only, so nothing read
  `value_at(T, bytes_of(at))` as `at`. Three defects stood in the way,
  each fixed at its cause:
  - the closure of decided equality explained two calls that differ only
    at a proof (a skipped position) as a congruence with no argument,
    which the writer cannot write: a panic. Now a step of its own,
    `By::Converts`, written `.Reflexivity`;
  - decided equality did not read a rule of computation on the head of
    a call of an external (`equality.rs`, `computed`, a rigid value);
  - the worklist of conditional rules skipped the arguments of a call
    with no rule on its head, though its top said they are visited, and
    did not visit a call of a definition as the closure reads it, opened.
- Counts before the unit: 380 externals, 49 rows owed
  (`model/rows.sh --count`).

## Research

- CompCert (Leroy, Appel, Blazy, Stewart, *The CompCert memory model,
  version 2*, 2012): memory is `memval`s, `Undef | Byte b | Fragment v q
  n`; `encode_val`/`decode_val` go between a value and its bytes by its
  chunk; a pointer decodes only from its own fragments, all of them, in
  order, else `Vundef`; `loadbytes`/`storebytes` copy memvals as they are
  (memcpy keeps fragments and undefined bytes). Taken: `Byte` is a
  number or a piece of an address, `.Uninitialized` is `Undef`, a
  pointer only from its eight pieces in order, `copy_bytes` copies as
  they are. Differs: CompCert decodes to `Vundef` and goes on; here a
  value from bytes is a proof (`Valid`), and bytes that are no value
  are an error where they are read as one.
- Miri and the Rust validity invariant (Jung, *Understanding and
  evolving the Rust programming language*, thesis 2020, ch. on
  validity; Miri's `validity.rs`): a typed copy checks the validity of
  the type on the bytes; padding is uninitialized after a typed copy;
  an integer read from uninitialized bytes is UB; transmute is a typed
  copy at the other type. Taken: `as_value` owes `Valid`, padding is
  free, a read of bytes that are no value is refused. Differs: checked
  statically, by a hole the kernel checks, not at run time.
- RustBelt (Jung et al., POPL 2018): a type is a predicate over lists of
  values of its size (`ty_own`), `size_eq`; ownership of a cell is
  ownership of its bytes at its size. RefinedC (Sammler et al., PLDI
  2021): `value`, `uninit n` and typed ownership are one memory seen
  two ways, moved between by layout. Taken: an access to a cell is an
  access to its bytes, and the move between them is one more step of an
  address, with its cut and mend.

## The design

- **The step.** `retype(U, at)` is one kind of step of an address,
  `Retype(U)`: the first `size(U)` bytes of the cell at `at` seen as a
  `U` (`language/memory.md`, Bytes). `bytes_of` and `value_at` are
  `retype`s, and so is a narrower cell. The kernel's one reader,
  `Check::address_step`, gives `AddressStep::Retype { to }` for a
  `retype` that is not the cell of a range of one; the search's `Step`
  gains `Retype(Value)`, with its relation (`Same` where the types
  convert, otherwise in doubt), its cut and its mend.
- **The laws** are rules of computation of `memory.lus`, read where
  they are needed and asked nothing new of the model (each lemma is a
  definition over an `external` already proved): `retype_same_computes`
  and `address_retype_computes` with no condition (conversion), and
  `retype_retype_computes` and `offset_zero_is_retype_computes` with a
  condition (decided equality).
- **The trait.** `Reinterpretable(Token)` of `bytes.lus`, over the
  token as a function of its cell's type, address, content and part, as
  `Sliceable` is: `as_bytes`, `as_full_bytes`, `as_value`,
  `as_uninitialized`. Its instance at `Access` is a definition, `.(as_bytes
  = as_bytes, ...)`, each field an `external` proved in `model/`: no
  `external` is added. A program's own former with an instance is seen
  as bytes as an access is. Each move is a call through it
  (`tokens/moves.rs`, `moved_through`), in a module of its own,
  `tokens/reinterpreted.rs`.
- **The cut** (`cut_down`, a step `Retype(U)` below a token at `a` of
  type `T`):
  - `U` is `Array(Byte, size(T))`: `as_bytes` at part 1, else
    `as_full_bytes` (`Filled` a hole; a content not `.Initialized` below
    part 1 is LUS4019);
  - `T` is `Array(Byte, n)` with `n` the size of `U`: `as_uninitialized`
    where the content is all `.Uninitialized` or the request asks the
    cell empty (the bytes forgotten first), else `as_value` (`Valid`,
    `Kept`, `Aligned` holes);
  - `T` is `Array(Byte, n)`, `size(U)` below `n`: the range of the first
    `size(U)` bytes cut first (`tokens/sliced.rs`), cast to
    `retype(Array(Byte, size(U)), a)`, then as above;
  - any other `T`: to its bytes first, then as above.
- **The mend** (a token at `retype(U, a)` and the cell at `a` asked):
  the move back at `T`, `as_value` or `as_uninitialized`, after the
  token at `U` goes to its bytes. A narrower cell's way back mends the
  range of its bytes with the rest: **this needs unit 34's mend by
  range**, which is in work. Where it is not on `main` when I get
  there, the narrower cell is read and written in its row's program,
  and its way back to the wider cell waits for that mend, said so in
  the report.
- **`copy_bytes` and `freeze_bytes`** are calls whose accesses are at
  `bytes_of(at)`: the cut above answers them.
- **The checker's memory** (a3.52): the content of an access is in its
  type, so `bytes_of` of a cell gives the access whose content is
  `content_bytes(.Initialized(v))`, which computes to the numbers of a
  closed `v`. What is owed: `value(number(n))` read as `n` (a rule of
  computation of `bytes.lus` over `value_number`), a piece of an
  address of the checker's memory stuck, and `freeze_bytes` computed
  where the checker runs it.

## Mechanisms stood on

`addresses.rs` (`Step`, `relation`, `step_relation`), `tokens/address.rs`
(`by_address`, `cut_down`, `cast_to`), `tokens/moves.rs`
(`instance_of`, `moved_through`, `forgotten`), `tokens/sliced.rs`
(`cut_by`), `valid.rs` (the holes of `Valid` and `Kept`), `contents.rs`
(`Filled`), kernel `cells.rs` (`address_step`). Added for others:
`AddressStep::Retype`, `addresses::Step::Retype`, `Role::Reinterpretable`
with its trait and instance.

## State

Open. Two parts landed on `main`: the moves (`e9cb6fb41`), and a3.52,
the checker's memory (this branch, `unit/47-bytes`). a3.52 stands as:

- `from_numbers` is a definition of `bytes.lus`, `wrapping_convert` of
  `little_endian(values)`, each step a wrapping form whose equation
  names its value: on closed numbers it is the literal. The external
  went, its law `bytes_from_numbers` stands over the same definition
  (`widths.v`, `from_numbers_int`). Counts: 380 externals and 49 rows
  owed before, 379 and 49 after.
- `freeze_bytes` names `values == frozen(cells, undefined)`, `frozen` a
  definition of `bytes.lus`, `undefined` a ghost field of the call; the
  facts `stays` and `pieces` are lemmas (`frozen_keeps_number`,
  `frozen_keeps_piece`). The model states it over `frozen`
  (`std/bytes.v`, `frozen_of`).
- `equation.rs` reads a result whose first field a later equation names,
  `r == v`, with each field between left to the call (a projection
  nothing opens, `left_to_call`); such a call computes only under a
  projection of another field.
- `tests/constants/checker_memory_bytes.lus`: an integer read from
  numbers, the bytes of a value frozen, an empty cell frozen and an
  address of the checker's memory frozen (both LUS2029).

What is left: a5.20, the narrower cell's way back into the wider cell.
Unit 34's mend by range is on `main` (`2125c17bc`, `tokens/sliced.rs`,
`mended`). `mended` in `reinterpreted.rs` takes the narrower token to
its bytes, mends them with the rest by `sliced::mended`, then
`as_value` at the wide type. Unit 41 changed `reinterpreted.rs`
(`from_bytes` reads through `heads::where_it_stands`, `2a3cadd88`).
The program: `narrower` in `tests/memory/bytes.lus`, its `drop`s
replaced by the cell read back whole.

What the documents do not say:

- The facts of tokens (`placed` and the four others) are not stated by
  the checker yet (unit 35), so `Aligned` of a cell is no hypothesis: a
  move from bytes to a cell owes it, and a program states it.
- A role's expected type cannot leave a hole inside a field's result
  (`Token(_, _, _, 1)` does not fit); `-> _` whole does.
- The search's move cannot leave a hole open that the moved token's type
  names (`valid` in `valid.value`): a cast in front of it is then stuck
  (`Refusal::Stuck`). Such a premise is proved where the move is written
  (`tokens::prove`), as `reinterpreted.rs` does for `Valid`.
- `Role::Layout` is the type `Layout`; the function `layout` is
  `Role::LayoutOf`.
- The meetings with every pair took over 30 minutes at a load of 23 on
  10 cores; give the background run a limit of two hours.
