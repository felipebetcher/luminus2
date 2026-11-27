# Unit 33: steps of an address

Branch `unit/33-steps-of-an-address`, from `origin/main` at `203d008e`.

## What exists, measured

- `tests/tokens/cells.lus` (new): two cells the same by arithmetic, a cell
  of a range, two roots one equation links, all pass today, through
  decided equality of the whole address. Two cells apart (`i` against
  `i + 1`) is LUS4008: nothing reads a cell as a step, so nothing proves
  them apart.
- `tests/tokens/device_fields.lus` (new): a `Device` of a record asked at a
  field is LUS9003. The search cuts it with the kernel's cut of an
  `Access` (`tokens/address.rs`, `cut_down`, which reads no former), and
  the kernel refuses the term. The mend from the registers is LUS4018.
- The message names a field by number: `Device(at.1.pointer)`.

## The design

1. **One reader of a step, in the kernel.** `Check::address_step(value)`
   gives what an address is a step of and the step: `Field(u32)`, the
   address of a field (`Elimination::Address`), or `Range { from, count }`,
   a call of the role `AddressAtOffset` (`at_offset`), with `retype` over
   a range of one at the element type read as `Cell(index)`. It replaces
   `address_of_field`. The search (`addresses::read`) and what the
   checker computes (`constant.rs`, a static address at an offset) read
   through it. No count reads a step today.
2. **The steps in the search** (`addresses.rs`): `Step` is `Field`,
   `Cell`, `Range`, each with its relation, its cut and its mend.
   `relation` walks the steps of the two addresses from the root:
   fields by number; a cell or a range by decided arithmetic over the
   starts and counts (conversion first, then a quiet decided goal): `Same`,
   `Inside(steps)` (the token covers the request), `Covers` (the request
   covers the token), `Apart`, `Overlap`, `Doubt`. A cell is a range of
   one at the element type. The roots are compared by conversion, and
   where they differ the whole addresses go to decided equality, which
   writes the proof the cast reads. VeriFast decides where a chunk falls
   by its prover over offsets; Viper's quantified permissions the same.
3. **The cut and the mend by field of a former other than `Access`.**
   A trait of `memory.lus`, `Divisible(Token)`, over the token as a
   function of its cell's type, address and part, whose constructor only
   `memory.lus` writes, so an instance elsewhere is an `external`, an
   assumption with its row in `model/`. `Device` has one. The cut gives
   the token at the address of each field in the program at the same
   part, the mend takes all of them: two rules of the kernel whose parts
   are the instance, the type, the address, the part and the token (or
   the pieces), and whose pieces' types the rule derives from the frame
   of the record, as it does for the cut of an `Access`. They cannot be
   fields of the instance: their result is a tuple that the fields of
   the record decide, which no declaration can state for every record.
   So a move is one of two kinds, and the step says which: a field step
   is a rule of the kernel (the access with its shell, or through
   `Divisible`), and a range, a cell or the bytes are calls of the fields
   of an instance (`moves.rs`, `moved_through`), whose types a
   declaration states. Units 34 and 47 add the instances.
4. **`Field`, `Cut`, `Mend`, `Sized` and `Array` as one form** (`s1 f7`):
   `Form::Primitive { primitive, type_, parts }`, a walk that reads only
   children treats it once, and the rule dispatches on `Primitive`. The
   two rules of 3 are two more primitives, not two more forms. GHC's
   primitive operations and LLVM's intrinsics are held so.
5. **The class of an address.** Links between roots are read as now, but
   with every step taken off, so `Equal(at_cell(a, i), at_cell(b, j))`
   links `a` and `b`. Where the roots differ, decided equality compares
   the whole addresses: the congruence closure decides each pair, and the
   union of roots says which tokens are read. The closure's classes are
   of equal terms, and a token at `a` is no term equal to `at_cell(b, j)`:
   the union of roots is the relation the request needs, which the
   closure does not compute.

## Rows

- a6.20: `tests/tokens/cells.lus`.
- a5.16: `tests/tokens/device_fields.lus`.
- Phases 24d, an equation of two addresses with no local:
  `two_roots` of `tests/tokens/cells.lus`.

## What others call

- `addresses::Step`, `Relation`, `relation`, and `Step::cut` /
  `Step::mend` (units 34, 36, 38, 47 add a kind of step there).
- `Check::address_step` (kernel), the one reader of a step.
- `Form::Primitive` and `Primitive` (`luminus_terms`).
- `Divisible` (`memory.lus`, role) and `Known::Divisible`.
