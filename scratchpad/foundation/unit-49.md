# Unit 49: vectors

Branch `unit/49-vectors`, cut from `refactor/kernel-shape` at `2ac1da66`.

## Rows and their programs

- a3.8, a3.39, a4.44: `a4/m2/vectors.lus`, moved to `tests/literals/vectors.lus`.
- a7.20: the layout of a `Vector`, in `tests/memory/layouts.lus` or a
  program of its own beside it.
- a7.30, its LUS6015 half: `tests/externals/c_crossing.lus` gains a vector
  of 32 bytes, alone and in a struct, and one of 16 that crosses.
- `simd.lus` readable: it checks today (`luminus check` on it says
  nothing). What it lacks is the roles that the forms read.

## What it stands on

- The role table and its expected types: `luminus_elaborator/src/roles.rs`,
  `definition.rs` (`laid_out_former`, `state_role`); the kernel checks the
  shape of each `Known` in `luminus_kernel/src/rules/known.rs`
  (`is_in_table`, `stated_known`).
- The row of a former of the backend's table: `Table` in
  `luminus_terms/src/form.rs`, read by `layout.rs` (`laid_former`), as
  `Float` is.
- The C type of a layout and what does not cross: `luminus_kernel/src/rules/crossing.rs`
  (`CType`, `Prototype::refusals`), reported by
  `luminus_elaborator/src/crossing.rs`.
- A call the elaborator writes for a form: `expression::call_written`,
  as `[e; n]` writes `replicate`.
- A part met with its type, cast where the two are one function at
  arguments proved equal: `expression::checked`, as an array literal at
  a count other than the one expected.
- The equation of an external's result, read where a rule compares:
  `luminus_kernel/src/rules/equation.rs` (`called_value`, `one_side`).
- Value forms: `luminus_kernel/src/rules/constant.rs` (`stuck_at`), as a
  float literal is one.

## What it adds

1. **`Table::Vector`** (`luminus_terms`), stated by `#[role(Vector)]` on
   `Vector` of `simd.lus`. `is_in_table`: a `Sign`, a `Width` and a type
   of six constructors of no field, the counts 2 to 64 in order, as a
   float's precision is two constructors read by their place.
   `layout.rs`: `count × bytes of the width`, aligned to the lesser of
   that and 16, as `.Scalar(.Number(.No), size, align)`: what its bytes
   spell is one unsigned number, `vector_bits`, as a float is the
   unsigned integer of its width. `laid_scalar` takes the alignment
   apart from the size. No niche. Stuck where the sign, the width or the
   count is no constructor.
2. **`CType::Vector { lane: u8, count: u8, signed }`** and
   `CrossingRefused::Vector` (LUS6015) for a vector of other than 8 or
   16 bytes, at any depth of a parameter or of the result: a struct
   that holds one crosses no better (System V puts a 32-byte vector in
   memory without AVX and in registers with it; AAPCS64 has no short
   vector of 32 bytes). Unit 59 maps the C type per target
   (`uint32x4_t`, `__m128i`).
3. **The lanes of a vector computed by the statements of what made it**
   (`luminus_kernel/src/rules/equation.rs`, beside the equation of a
   result). `#[role(lane)]` states `Known::Lane`: the reading a vector
   is known by, as the number is of an integer. A call `lane(v, i)`
   where `v` is, at its weak head, the field of a call of a declared
   function: each field of that call's result whose type is
   `function (j, conditions...) -> lane(.., j) == e`, or `lane(.., t) == e`
   with no binder, is read with the index given to its one binder that
   is no proposition, each condition proved on closed numbers as
   `one_side` proves one, and the left side compared with the call. The
   first that holds gives `e`. So `lane` of `splat`, of `insert` and of
   every operation of `simd.lus` computes at a closed lane, by the
   statement the library declares and `model/` proves; nothing is read
   by the name of an operation.
4. **A vector literal** (`luminus_elaborator/src/literals.rs`, `vector`):
   where a `Vector(s, w, l)` is expected, `[a, b, ..]` is
   `insert(.. insert(splat(lanes = L, x = a).v, 1, b).result ..)` and
   `[e; n]` is `splat(lanes = L, x = e).v`, with `L` the constructor of
   `Lanes` whose count is the number of items, or `n` closed; at an `n`
   that is not closed, the lanes expected where `n` converts to their
   count. The literal is met with the type expected by `checked`, so a
   count that differs is LUS2001, and one at lanes that are a key is
   the cast whose hole cases decide. A number of items that is no count
   of lanes is LUS2001 at the literal. Roles `splat` and `insert`, with
   their expected types.
5. **A vector literal is a value form** (`constant.rs`): the field 0 of
   a call of `splat` or `insert` (`Known::Splat`, `Known::Insert`) whose
   arguments in the program are value forms, as `from_bits(p, bits).x`
   is. So a literal of closed items is one constant vector, which unit
   58 emits as one LLVM constant (`ConstantDataVector`).

## Research, and what differs here

- LLVM (`DataLayout::getAlignment`): a vector with no `v` entry in the
  data layout is aligned to its size rounded up to a power of two, with
  no cap; neither the arm64-apple nor the x86-64 string has an entry.
  rustc (`rustc_abi`, `vector_type_layout`, `rust_vector_align`) does
  the same, and Zig's LLVM backend too. Here the alignment is capped at
  16, as `language/compilation.md` fixes, so that `malloc` gives it and
  every target lays a vector out alike: the backend states the
  alignment on each load, store and field rather than taking LLVM's.
- rustc refuses a vector by value to `extern "C"` where the target
  feature that decides its register is off (`abi_check.rs`,
  `do_check_simd_vector_abi`: 128 bits needs SSE or NEON, 256 AVX).
  Here 8 and 16 bytes are in vector registers on both targets with no
  feature (SSE2 is in x86-64, NEON in arm64), and any other size is
  refused: what a 32-byte vector crosses as would depend on a feature,
  which is no part of the type.
- LLVM builds a vector of values as a chain of `insertelement` and a
  splat as `insertelement` and `shufflevector`; a constant is one
  `ConstantDataVector`. The literal here is `splat` then `insert`, as
  `simd.lus` says, and its lanes come from their statements.

## From unit 50

Nothing. The layout of a vector and LUS6015 are the same on every
target; what depends on the target is only the C name of an 8- or
16-byte vector, which the backend reads off `CType::Vector`.
`std.target` should not make the layout of a vector depend on it.

## From unit 25b

A vector has no operator where code runs (LUS2016, `values.md`,
Operators): its operation is no instruction of the eight integer types.
Where nothing runs, an instance of `Addition` at `Vector` with its three
binders reaches the path unit 25b left; a program of `tests/traits/`
shows it.

## Cost

The layout and the C type: O(1) beside the walk. A literal of `n`
items: `n` calls and `n - 1` holes of `i < count(lanes)`, each decided
by computation. A lane: one field read per step, so a lane of a literal
of `n` items costs at most `n` steps, each the binders of one field.
