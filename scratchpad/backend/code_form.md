# The code form

The form between the erased copies and LLVM text (`design.md`, 3). Row
B.5 of `scratchpad/plan.md`. Nothing of it is built. Each decision says
its reason and where it was read; "recalled" marks what was not read in
this round.

## Bottom line

- **The hypothesis holds, with five changes.** The form is first order,
  monomorphic, SSA with block parameters over scalars, and a record is its
  leaves. The changes: a variant is the scalars of its layout, with no
  variant type; the form holds no layout and no struct; a conditional
  branch carries arguments and a switch's targets take none; a comparison
  gives a condition that is never a leaf; each block names a dominator, a
  certificate the verifier checks in linear time.
- **One layout.** The lowering reads every offset, alignment and scalar
  from the rules' `Layout` in the erased copies and writes them into
  instructions as numbers. The form has no type of memory to get wrong.
  Seven of the old backend's target fixes came from its second layout and
  its variant type (section 7). Neither exists here.
- **Ours, because LLVM cannot recover them:** the matched callee in place,
  one end of a turn, the tail calls of a cycle, the facts of the proofs,
  and later the copies of held values elided. Everything else is LLVM's.
- **The erased copies can feed the form.** Two things go beside them, from
  the run and not from the walk: the row of the backend's table of each
  library external a copy calls, and the C symbol of each other one. Two
  rows of B.4 must say more (section 6).
- **The moves:** ten rows, B.6 to B.15: about 8,000 to 13,000 lines
  without the benchmarks, and B.15 a design first. `hello.lus` runs at
  the end of B.8, `binary_search.lus` at the end of B.10, as fast as its
  C at the end of B.12.

## 1. What the form is

**A program** is its functions, its C symbols, its data and its
signatures. The lowering makes one function for each copy of the erased
copies, one for each function written in a body that is called other than
in tail position, and one C entry for `main`, for each symbol of the root
module and for each function used as a value.

**Types.** A value has one machine type: an integer of 8, 16, 32 or 64
bits, a float of 32 or 64, a vector (lanes and their width), a byte, an
address, a code address, or a condition. An integer has no sign: the
operation says it, as in LLVM and the old IR (read: `rir.rs`, `Ty`).
`Byte` stays apart from an 8-bit integer: a byte may be a piece of an
address or undefined, and a cell of `u8` holds a number, never a piece of
an address (`memory.md`, line 920). Both are `i8` in LLVM. A
condition is what a comparison gives and what a branch and a `select`
read. It is never a leaf, so it is never a parameter of a block or a
function, nor a result. A decision held across a join is its type's tag,
an integer of the layout's width. Reason: the old backend held a
two-constructor tag as `i1`, and LLVM took the comparison for the tag and
set it on every turn of the search (read: fix `1861cc0f2`).

**A record is its leaves.** A value of a record type is its scalars in the
order of their offsets, each its own SSA value. A projection is no
instruction. MLton's SSA selects from tuples and flattens them (read:
`ssa-tree.sig`, `Select`; `deep-flatten.fun` and `local-flatten.fun` by
name only). A value of more leaves than the bound (4,096) is held in a
slot and passed by its address. The lowering reads that bound in one
place (`code/c_layout.rs`, `MOST_LEAVES`).

**A variant is the scalars of its layout.** There is no variant type and
no `make` instruction. The lowering reads the shape the rules chose:

- *Tag shape:* the tag, an integer of its bytes, then the payload slots.
  Two leaves of two constructors share a slot where they have the same
  offset and the same machine type. A slot the constructor in hand does not
  write is `undefined`, LLVM's `poison`.
- *Niche shape:* the scalars of the held constructor. Each other
  constructor is a value of the niche scalar, and every other scalar is
  `undefined`. A `match` is a switch on the niche scalar, one case for each
  other constructor and the default for the held one. No arithmetic.
- *No tag:* the indices leave one constructor at each copy, so the value
  is that constructor's record.

This is rustc's choice for a `ScalarPair` enum, carried to any number of
scalars: the scalars come from the layout, and a scalar some variant
leaves undefined is a `Union` scalar, which never gets `noundef` (read:
`rustc_abi/src/lib.rs`, `BackendRepr`, `Scalar::Union`). Zig puts every
aggregate in memory and leaves it to SROA (read: `codegen/llvm.zig`,
`isByRef`, `max_fields_byval = 0`); so does clang. We keep scalars for two
reasons: a tail call of a cycle may not take the address of the caller's
frame (LangRef, `musttail`, read in `design.md`), and the matched callee
in place reads constructors as values. The prototype shows the result at
1.00 of C (`design.md`, 4).

**Held values.** A value whose layout has more leaves than the bound,
counted through every field and cell, is held: one leaf, the address of
a block of its size and alignment whose bytes are its layout, as a cell
holds it (`compilation.md`, Layout). A record, an array or a variant
with such a part is held whole. Its laid shape names its parts and
their offsets, never its leaves, so an array of a million cells is one
entry. Four facts carry the design:

1. *A block is never written once its value is made.* Values do not
   change: `mutable` binds a new value. So a held value is shared by
   address wherever it goes, with no copy: a binding, a field of it (the
   address stepped by the field's offset, a view), an arm of a `match`
   (the tag loaded from the block, each field a view or the loads of its
   leaves), an argument, a phi of a join. A part that is not held is
   read from the block by one load for each leaf, by the code of a read
   of a cell (`lower/memory.rs`).
2. *A block is written only where it is made*, and each place that makes
   one has its own slot of the frame: a construction, the result of a
   call, a read of a cell. A slot is written again only when its place
   runs again, so a value made there must be dead by then. Within one
   turn of the body that holds. A value that crosses a turn is the one
   way an older value lives on, so at each turn the walk copies each
   held written variable into a block of the loop's. The copies of a
   turn are a parallel move: two variables may trade places
   (`mutable a = b; mutable b = a;`), or one's new value may be a part
   of another's, so a copy into the one block of a variable could
   overwrite what a later copy of the same turn reads. So each held
   written variable has two blocks, and a turn copies its new value
   into the one its current value is not in: one comparison of
   addresses and a choice. A value of the turn is the current value of
   a variable, a value made in the turn or before the loop, or a view
   into one of them, and none of these is in the other block of any
   variable, which holds a value of two turns before or nothing. So no
   copy of a turn writes a block another copy of it reads, in any
   order. That copy is the one the design keeps: a block is copied into
   another only where one of the two is written while the other is
   still read.
3. *A result is given into a block its caller passes*, C's `sret`: the
   slot of the call's place. A construction that is the function's value
   is made in that block directly, the named return of C++ and the
   return place `_0` of rustc's MIR; a call whose value is the function's
   value, a tail call among them, is given the block the function was
   given; any other value given back is copied into it. The walk knows a
   value goes back from the function where the work after the one that
   makes it is the return.
4. *A value is made in the block it goes into*, Zig's result location:
   the result's block, the place of a field in a held value being built,
   or the block the arms of a `match` meet in. A held value's block is
   chosen before its parts are made, so each held field is made at its
   offset by its construction, its call or its `[e; n]`, and a field
   made before, as a value bound to a name, is copied into its place.
   Arms that meet with a held value that goes into a block put it there
   and jump with nothing.

Arguments go by address, since no callee writes a block it is given:
where it gives a parameter an address, its cell is a new block, written
by one copy, as a cell of any value. The one exception is a tail call of
a cycle, whose frame is gone when the callee reads: there a held
parameter is `byval`, which LLVM copies into the argument area a
`tailcc` callee takes over. LLVM copies each such argument straight into
that area, so an argument that is the caller's own `byval` block at
another place is overwritten before it is read: checked on arm64 with
clang 21, a tail call that swaps two gives the wrong blocks at `-O2`.
So the emitter writes a tail call by first copying each held argument
into a slot of the caller, and passes a caller's own block at its own
place as it is, which LLVM leaves where it is: a tail call is found
where the return is written, and the emitter is where it is said to
LLVM (rustc's `become` copies an
indirect argument into the caller's slot for it, for the same reason).
Checked: a million calls passing a 40,016 byte block along, and a
million and one trading two, in constant stack at `-O2`, the one level
the command builds at. The code form says how each held parameter is
passed (`HeldParameter`): the result's block, copied, or by its address
alone.

**A value whose leaves share bytes.** `compilation.md`, Values: a value
of no tag whose constructor the copy does not tell is moved whole, "a
read and a write move the bytes of the layout that a leaf of some
constructor covers, each once". Where two of its leaves share a byte at
two types, as `x: u32` and `y: u64` at offset 0, no set of leaves stores
each byte once.

- *What it is.* Such a value is held: one leaf, the address of a block
  of its bytes, its records at offset 0 and nothing in it that says the
  constructor (`laid.rs`, `Says::Nothing`). Not scalars that cover its
  bytes each once, for three reasons. A covering scalar joins two
  types: an address and an integer at one offset make the address an
  integer, which loses LLVM's provenance of it, and a float and an
  integer cost a conversion at each construction and each arm. Covering
  scalars cut the bytes at every edge of every member, so a
  construction writes a field by pieces and an arm reads it by shifts:
  a second layout, computed by the lowering. A block reuses all of held
  values: a construction in place, a field as a view, the result in the
  caller's block, the two blocks of a loop's variable, `byval` in a tail
  call, and a move as one copy of its size, which writes each byte once.
  LLVM's SROA splits a block whose bytes are read at one type into
  scalars, and where two types read the same bytes it takes one integer
  for them and converts, which is what clang relies on for a union. The
  one program of the suite with such a value,
  `matching/a_value_of_no_tag_takes_the_arm_its_type_leaves.lus`, is 7
  instructions at `-O2` on arm64 with leaves and with the block.
- *When.* A variant of no tag whose slots, one for each offset and
  machine type, share a byte. The layout is the type's, so a value whose
  copy tells its constructor is held too, at the cost measured above.
  The tag and the niche shapes keep their leaves: a tag tells the
  constructor at every copy, so no arm reads a byte at a type its
  constructor did not write it at, and the niche's other constructors
  have no bytes. As a held part makes its record held, a record, an
  array or a variant around such a value is held. The C layout says the
  same of a C type (`c_layout.rs`, `held`): a union of no tag whose
  members share a byte, and whatever holds one.
- *At a call of C.* The block is the bytes of C's union, so it crosses
  as C passes the union. The ABI classifies the union by its layout, as
  it does today. In memory, it is the block's address, `byval` or not,
  as any held value. In registers, the block is copied into a slot of
  the parts' extent, since a part may read past the value, `[2 x i64]`
  of a union of 12 bytes, and each part is loaded from the slot. A call
  through a function value is the same call to a code address.
- *A result in registers* is stored part by part into a slot of their
  extent, and the slot's first bytes, the size of the type, are copied
  into the block the call is given, the result's block as `sret` is
  given. SROA removes the slot, as it removes clang's own temporary of
  the coercion.
- *At an entry C calls*, a parameter in registers is stored part by part
  into a slot of the entry, and its leaf is the slot's address; the
  entry never writes it. A held result in registers is made in a slot of
  the entry, and the return loads each part from it.
- *A variant with a tag whose slots share a byte*, as `Either` of
  `u32` and `f32`, keeps its leaves in the program. The emitter lays it
  into the slot of C's bytes, as it lays every variant: it stores each
  slot, frozen. A slot that shares a byte with another is stored where
  its constructor is the one the tag says: for each variant around it,
  the frozen tag equals the number of the member that holds the slot.
  The store goes through `select` of the slot's address or of a scratch
  slot, so no block is added. Read from C, every slot is loaded, as
  today: each reads the bytes C wrote, and only the constructor's are
  read by an arm. It is not held at the crossing: the C signature's
  leaves would then differ from the program's at every entry and every
  function written in a body, and the program that runs it today in
  registers would pay a block.
- *What the tests compare with clang.* `clang -S -emit-llvm` on both
  targets is the oracle: `union { uint32_t x; uint64_t y; }` crosses as
  `i64` on both; `struct { uint8_t tag; union { uint32_t w; float r; }
  u; }` as `i64` on both; `union { uint64_t a; struct { uint64_t b;
  uint32_t c; } p; }` as `[2 x i64]` on arm64 and `i64, i32` on x86-64.
  `luminus_backend/tests/c_abi.rs` compares each declaration with
  clang's, unions of no tag and with a tag whose members share bytes
  among them, alone, in a member of another and as the cells of an
  array, and calls each both ways: the C maker sets each tag to a
  member's number, the code form replaces each slot of a member the
  value does not hold that shares a byte with a junk from C before it
  crosses, and each checker compares the tag and the scalars of the
  member it says. A store of such a slot unguarded fails 26 of its
  1,087 calls. Programs of `tests/externals` with a C file beside them,
  run by `luminus_cli/tests/command.rs`, cross a union of `u32` and
  `u64` both ways, through a function value and at an entry C calls,
  and the tagged `Either`.

**A fault of LLVM at `-O0`.** Apple clang 21.0.0 (clang-2100.4.1.1),
arm64-apple-darwin: after a call of a `tailcc` function with a `byval`
argument, which pops its argument area, the caller reloads a value it
spilled before the call at an offset from `sp` before it takes the area
back, and so reads the wrong slot. One `byval` argument is enough. The
smallest text that shows it exits 10 at `-O2` and 4 at `-O0`:

```llvm
define tailcc i64 @take(ptr byval([8 x i64]) align 8 %a) {
  %x = load i64, ptr %a
  ret i64 %x
}

define i32 @main(i32 %argc) {
  %a = alloca [8 x i64], align 8
  store i64 3, ptr %a
  %k = add i32 %argc, 6
  %r = call tailcc i64 @take(ptr byval([8 x i64]) align 8 %a)
  %t = trunc i64 %r to i32
  %u = add i32 %t, %k
  ret i32 %u
}
```

At `-O0` the call is `bl _take`, then `ldr w9, [sp, #76]` (the reload of
`%k`), then `sub sp, sp, #64`: the reload reads 64 bytes above its slot.
The command builds at `-O2` alone, where the fault does not show; a build
at `-O0` would meet it on every tail call of a cycle that passes a held
value.

How the others do it, and what is taken. rustc passes a large argument
`PassMode::Indirect` and copies it into a scratch slot unless the
operand is a move, since its callee owns and may write the place
(`rustc_codegen_ssa/src/mir/block.rs`, `codegen_argument`, `by_move`);
a call writes its result into its destination place, given as `sret`
(`make_return_place`); the callee's `_0` is the `sret` parameter
(`mir/mod.rs`); and the copies MIR building leaves are merged by
destination propagation, by liveness (`rustc_mir_transform/src/
dest_prop.rs`). clang copies an indirect aggregate argument only where
the ABI asks or the alignment falls short (`CGCall.cpp`, `EmitCall`),
marks one the callee destroys `dead_on_return`, and gives a call the
slot of the expression it initializes (`CGExprAgg.cpp`,
`withReturnValueSlot`, `ReturnValueSlot`); a local returned by name is
made in the return slot (`CGDecl.cpp`, `isNRVOVariable`). Zig hands an
expression a result location, a pointer to store into
(`AstGen.zig`, `ResultInfo.Loc.ptr`, `ret_ptr`), only where a part is
written through it (`AstRlAnnotate.zig`), and a construction that reads
its own destination then reads it half written. Taken: the result
location of a construction and of a call, and the return slot. Not
taken: the copy of a non-moved argument, which rustc and clang make
because a callee may write its arguments and ours writes none; and
destination propagation, whose work the rule of fact 2 does by
construction. Zig's half-written reads cannot happen here: a result
location is only the caller's fresh slot or the slot of the return,
never a block a value still being read lives in. The one value that
lives in a result's block before the result is made is a parameter
given back in place, below, and its field is the one no end writes.

A held variant's block says its constructor as its layout does: its
tag at offset 0, the number of its niche at the niche's offset for each
constructor but the held one, or, with no tag, nothing, the indices
leaving one constructor at each copy. A `match` loads that scalar, and
a value of no tag is taken apart by one arm with no load.
A held value crosses to C as C passes a struct of its size. As an
argument it is copied into a slot where the ABI gives the callee the
place to write (the address of a caller's copy on arm64) or asks more
alignment than the block has, and is passed by its address where
`byval` makes the copy already (x86_64), as clang does (`CGCall.cpp`,
`EmitCall`). A held result is given in the block the call passes first,
`sret`, which is the call's destination, as for a call of the program.
An entry C calls takes the block of a held argument at the address C
gives, since it writes none, and gives a held result in C's `sret`
block. A held state of a thread is copied into the thread's block and
read there by `run`, and a held result copied over it, which `join`
copies out before it frees the block (`lower/threads.rs`). What a row
gives at a held shape, as `spawn` gives the state back in its `.Error`,
is made in the block it goes into, as a construction is. A held value
a device reads or writes is moved one leaf at a time, a volatile load
or store at the width of each, the cells of an array by a loop over
them, since the text asks one access for each leaf; a held variant
there waits (LUS9004). A
static cell of a held type is laid as its bytes, as any other. A held
value that is closed, a number, a tuple, a record or the items of an
array, each closed, as a constant is at each mention, is its bytes in
read-only data, once, and its value their address: its block is never
written, so no mention copies it. One that holds `[e; n]` stays `n`
stores of `e`, and one that holds a variant its tag and its
constructor's leaves, no other byte (`compilation.md`, Values), so the
bytes laid in the program follow the numbers written: clang copies a large initializer of
a local from a private constant, and sets one of a repeated byte by
`memset` (`CGDecl.cpp`, `emitStoresForConstant`, recalled).

A parameter given back in place (`compilation.md`, Values) is held in
its field of the result's block. The walk of copies marks a parameter
that no node of the body writes and that every end gives in the same
field of its tuple (`luminus_rules`, `copies/given_back.rs`): the rule
reads what the body gives, so `(y = x)` is in place as a bare `x` is,
and an end that gives the field a new value leaves no mark, the copy
made as for any value. Where the parameter and the field are held and
of one shape, the copy's function takes no leaf of it and reads it at
its offset in the result's block. A call chooses its result's block
before its arguments are made, so the argument is made in its place
there or copied there, the copy the text gives `f(x)`; the end that
gives the field writes nothing, as two addresses of one base and one
offset are one place (`BlockWriter::place_of`). No call made at an end
writes the whole block while the parameter is in it: every end of such
a copy is a tuple, whose other fields are other bytes. An entry C calls
copies the argument C passes into its place. C++ forbids eliding this
copy, since the caller owns a parameter's storage
([class.copy.elision]), and Rust copies through `sret`; here the
convention between copies is ours.

**Blocks and joins.** A function is its blocks; the first is the entry and
its parameters are the function's. No block jumps to the entry, as in
LLVM and Cranelift (read: Cranelift `verifier/mod.rs` header). A block is
its parameters, its instructions and one end:

- `jump(block, arguments)`;
- `branch(condition, then: block and arguments, else: block and
  arguments)`, the two blocks different;
- `switch(value, cases, default)`, where each target takes no argument
  and a missing default is unreachable;
- `return(values)`, `tail_call(function, arguments)`, `unreachable`.

The arguments of a jump or a branch are the one join: a block parameter
is a phi (Appel, "SSA is functional programming", read: a phi is a
formal parameter and each operand an actual one). This is Cranelift's rule:
`brif` carries block arguments and a jump table's blocks take none (read:
`ir/instructions.rs`, `BlockCall`; `verifier/mod.rs`, "All blocks in a
jump table must take no arguments"). LLVM needs one phi entry for each
predecessor, and a switch may reach one block from two cases, so its
targets read the values they need from the scrutinee, which is in scope.
Lean's `case` binds nothing either and fields are projections (read:
`IR/Basic.lean`, `FnBody.case`; Ullrich and de Moura, section 3).

**No SSA construction.** The source is already functional. A write to a
local is a new binding (`architecture.md`, A sequence), and a loop, a
label and a function in a body are join points whose parameters are the
written variables (`join.rs`; Maurer et al., read in
`reference/papers/compiling-without-continuations.md`). So every join
point is a block and every call of one a jump with arguments, with no
search for where a phi goes. Braun et al. is for imperative input: it
looks a variable up backwards through the graph (read: sections 1 and 2).
We have no variable to look up.

**Functions and calls.** A call of a function of the program is an
instruction with any number of results. A C symbol is held at a
prototype, the rules' `CType` of each parameter and of the result, one
symbol for each name and prototype, so a variadic function is one at each
prototype its declarations give; its signature is the scalars of each
value, in the order of their offsets. A call of one carries those
scalars, and the LLVM emitter writes them where the target's ABI reads
them. A variant crosses as the slots of its C layout, the leaves the
lowering lays it as, and a held value as its block. A call through
a code address carries a signature. Each function has a convention:

- *internal* (`fastcc`): every copy outside a cycle of tail calls;
- *cycle* (`tailcc`): every function of a strongly connected part of the
  calls whose functions call each other in tail position;
- *C*: the entries. An entry calls its internal function and LLVM inlines
  it. So no copy ever has two conventions.

A tail call is a call followed by a return of exactly its results, to a
function of the same cycle. The builder writes it where the return is
written, so the rule reads the form after erasure, with every cast and
ghost field gone. The old lowering missed a call whose result the checker
had bound and given back field by field (read: fix `88426d776`); on the
form that call is a call and a return of its results, and is found.

**Memory.** An address is computed by `offset(base, bytes)`, a constant,
and `element(base, index, size, facts)`. `load` and `store` move one
scalar, with its alignment and whether it is volatile. A read of a record is one load for each leaf, and a write of a
variant stores its tag and its constructor's leaves and no other byte
(`compilation.md`, Values), under a switch where the constructor is not
known. `slot(size, alignment)` is a cell of the frame, written in the
entry block. `copy(to, from, bytes)` moves a held value. `expose` and
`from_exposed`, `freeze` of a byte and the stack of `alloca` are
instructions of the table (B.14).

**Atomics.** An atomic `load`, `store`, `compare exchange` (the integer
held, then whether it was the one expected), `update` (add, subtract,
or, and; the integer held) and `fence` are each one instruction at the
order of C11 the program wrote, and the verifier refuses an order the
instruction does not admit (`atomic.lus`). How LLVM keeps it is the
emitter's (`llvm/atomics.rs`): a read whose order does not acquire is
written at `acquire`, so that it passes no later store
(`compilation.md`, Atomics).

**Operations on values** are the rows of the backend's table: one
operation for each row, with its keys (sign, width, order) as immediate
fields. A constant is an instruction, one value for each shape in a
function, defined in the entry block; the LLVM emitter writes it in place.
A row of `fixed_integers.lus` reads its sign and its width from the
prototype of the declared function that plays it, and carries only the
facts its text gives (`lower/rows.rs`). A byte and an 8-bit integer go
between each other by `bits`, a `bitcast` of `i8` to `i8`; the number of
an address is `ptrtoint`, which exposes more than `address` does, as
LLVM 21 has no `ptrtoaddr`. A row of `floats.lus` reads its precision
the same way and is one float instruction or intrinsic with no flag of
fast math, as no sentence of the library gives one. A decision, of
integers or of floats, is one comparison, `icmp` or `fcmp`, or a class
of a float, `llvm.is.fpclass`, and the tag of `.Yes` or of `.No` chosen
by it. A checked form is the operation and a condition that it misses:
`llvm.sadd.with.overflow` and its kin (`Overflowing`), or comparisons
joined by `and` and `or` of conditions, which a condition is never a
leaf to need otherwise; the leaves of `.Ok` and of `.Error` are chosen
by it leaf by leaf, at the result's shape. A row of `simd.lus`
is the operation of integers at the vector type its prototype carries,
or `splat`, a lane read or written, a mask, `select` or a reduction.

**Data.** Read-only constants and string literals, each object once by
its bytes and the addresses inside it; cells of static memory; declared
values, which are data symbols. A constant that holds a function value or
the address of another constant holds a relocation, not bytes.

**Where a layout stands:** in the erased copies only. The form keeps the
numbers the lowering read from it, and the `CType` of each C parameter,
which is the rules' too (`luminus_rules_layout`, `layout.rs`, `CType`).
The shape of a value is read from its layout and from nothing else: the
copies keep the layout of each value that crosses, beside the prototype
of a declared function and of a function value. A `CType` says how the
bytes cross to C, and never the shape, since a variant of the niche
shape and one of no tag are one C union.

## 2. How it is held

Flat arrays with `u32` indices, one set per function, written once in
order and frozen when its verifier says yes. Cranelift keeps the same
tables but links instructions in lists, because its passes edit in place
(read: `ir/layout.rs`, `ir/dfg.rs`). Ours never edits a function after it
is written, so a block's instructions are a contiguous range:

- `blocks`: parameters (a range of values), instructions (a range), and
  the claimed dominator (a block of smaller index);
- `ends`: the end of each block, beside it. An end names blocks and a
  block names no end, so the types read down with no ring;
- `instructions`: an operation of at most 16 bytes (two operands, or a
  range in `operands`, and immediates), and the first of its results;
- `values`: one machine type each. Where a value is defined is not
  stored: the verifier derives it in one pass;
- `operands`: the pool of every list of values (call arguments, jump
  arguments, cases), as Cranelift's `ValueListPool` (read: `dfg.rs`).

The lowering is one loop over a stack of work, as the walk of copies is.
A block is opened, written to its end and closed, so only one is open at
a time and its instructions stay contiguous. A block that jumps name
before it is written (the join after a `match`, a loop's head and its
end of a turn, a label) is reserved with its parameters at the first
jump to it, and the block open where its construct began is its claimed
dominator: a join no path reaches is never made. A block left to write
another is paused and taken up where it stopped.
That is lexical scope: what a scope binds dominates what is written
inside it (Appel, read). Every jump to it comes from inside the
construct, so from a descendant of that block. Nothing recurses on the thread's stack, so a body of a hundred
thousand statements is a hundred thousand iterations.

**Equal by shape is one object.** A machine type is a small `Copy` value
and is its own shape. Signatures, C types and data objects are interned
in tables of the program, by shape. A function is one per copy, which the
rules already made one per instance (E4). Names, bodies and places stand beside:
the name of each function in a table the printer and the emitter read,
its body in another, set once by the verifier's `define`, so what a
program declares names no body,
and later a place for each instruction, for debug information. A C symbol
is no name of ours: the linker reads it, so it is in the program's table
of symbols.

**Cost.** Building a function is O(the nodes of its erased copy + the
instructions of each callee put in place), and once more O(its body)
where a call is matched. Space is about 24 bytes an
instruction, 4 a value, 4 an operand and 32 a block. Callees are lowered
before their callers, in the order of the strongly connected parts of the
calls, so a callee put in place is already finished.

## 3. As fast as C

**Ours**, each because LLVM cannot know it:

1. **A matched callee in place.** LLVM inlines `decide` but keeps the tag
   it makes: 1.46 of C straight, 1.10 in place (`design.md`, 4). A
   block whose last instruction is a call and whose end switches on one
   of its results is that call matched, read in the form after erasure
   once the body is whole, so a result bound to a name or taken out of a
   record is the same value as one matched at once. Where every other
   read of the call's results is under a block of the switch, the
   finished callee's arrays are copied to the call, each block of the
   switch takes the results as its parameters, and each return jumps to
   the block of its constant with the leaves it returns. A block no
   return reaches is dropped, which is the old fix `a76862756` made a
   rule of construction. The callee's
   parameter facts that are facts of a value (nonnull, range) are stated
   on the arguments where it is put, in that one function (the old fix
   `3d3284cbf`). Only a callee in no cycle and under a size bound; the
   bound changes speed, never meaning.
2. **One end of a turn.** Every turn and every way out of a loop body
   meets in one block, with a flag, and that block goes to the top or out.
   1.10 to 1.00 (`design.md`, 4). It is how the lowering writes a loop.
3. **The tail calls of a cycle** are `musttail` under `tailcc`: the
   language promises constant stack, so no optimization may decide it.
   A call while a block that holds a cell is open, of a local with an
   address or of `alloca`, is no tail call (`compilation.md`, Control):
   the cell ends after the call comes back, and the callee may read it,
   which `musttail` would leave undefined. A
   function's tail call of itself is written the same way: LLVM turns it
   into a loop and vectorizes it (`self_tail_call.ll`, this round).
4. **The facts of the proofs** (table below).
5. **Copies of held values elided** (B.14, Held values in section 1):
   a held value is shared by address, made in the block it is given
   back in, and copied only across a turn, which LLVM's `memcpyopt`
   cannot know: it does not know a block is never written again.

**LLVM's**: inlining, SROA, value numbering, hoisting, unrolling,
vectorization, CFG simplification, constant folding, instruction
selection and registers. The form folds nothing: the erased copies hold
only what runs, and the rules already decided every `match` on a key.

**The facts.** Each is a field of what it qualifies, written into the
form by the lowering from a row of the table or from the layout. The
emitter writes them through one function, which `--no-attributes`
turns off.

| Fact | From | LLVM | Sound because |
|---|---|---|---|
| no unsigned or signed wrap | the row: its declaration takes `fits` | `nuw`, `nsw` on `add`, `sub`, `mul`, `shl`, `trunc` | the operation is defined only where the proof holds, and the checker checked it |
| element in bounds | the row of `index`: it takes `inside` | `getelementptr inbounds nuw` | the access token says the cells exist |
| field offset in bounds | a field step of a cell | `getelementptr inbounds` | the field is inside the cell its token holds |
| the scalar's values | the niche of its layout leaf: a tag, a `Pointer`, a field bounded by ghost facts | `!range` on a load, `range(...)` on a parameter, `nonnull` | a load at a type reads a value of that type: the token says the content is one |
| defined | every leaf but a `Byte` and a shared slot some constructor leaves out | `noundef` | a value that runs is initialized; a byte may not be (`freeze`) |
| the tag holds a constructor's number | a match of the tag shape: every constructor has a case, or cannot be built (rule 5) | a switch with no default, `unreachable` | the rules laid the tag as the numbers of the constructors, and proved a path of no case empty |
| makes progress | `Termination` of the member, not `unbounded` | `mustprogress` | checked per definition |
| returns | that, and every call it makes returns: a copy that does, or a row known to return; no C call, and not `exit` | `willreturn` | a C function may loop or end the process; found bottom-up over the cycles, once |
| does not unwind | the language has no unwinding | `nounwind` | as clang writes it on every C function |
| what a proof says | a proof in scope where it comes into scope, read by the arithmetic (`facts.md`, 2): a bound, an order, a difference of numbers that run, a power of two by the role `power_of_two`; none that names a parameter of a loop or a label | `llvm.assume` of an `icmp`, or of `ctpop(x) == 1` | a proof in scope holds where its point runs (`compilation.md`, Values); `buckets` reads its remainder as a mask, as C does |
| no alias, read only, dereferenceable | B.15 | `noalias`, `readonly`, `dereferenceable` | designed in `facts.md`, 1, not built: its rule has a hole to mend first |

C has `nsw` only for signed types, `inbounds` for `a[k]`, and none of the
rest without a hand annotation (`design.md`, 4).

## 4. The verifier

It runs on every function in every build. A refusal is a fault of the
compiler, LUS9003, naming the function and the check. It checks:

1. The claimed dominators: each block's is of smaller index, so the
   claim is a tree; and for each edge `u -> v`, the claim of `v` is an
   ancestor of `u` or `u` itself. With that, every claimed ancestor of a
   block dominates it. (Proof: take a path from the entry to `v` that
   avoids an ancestor `a`. Let `x_j` be the first of the path's last run
   of descendants of `a`. Its claimed parent descends from `a`, and the
   edge `x_(j-1) -> x_j` makes `x_(j-1)` a descendant too, which
   contradicts the choice of `j`.) So the lowering hands in a certificate
   and no dominator tree is computed. Georgiadis and Tarjan certify the
   whole dominator tree this way (recalled); we need only the sound half.
2. Every block other than the entry is reached, and none jumps to the
   entry.
3. Each use is of a value defined in a claimed ancestor, or earlier in
   the same block: O(1) with preorder intervals of the claimed tree.
4. Types: each operation's operands and results; the arguments of each
   jump and branch against the target's parameters; the cases of a switch
   distinct and inside the width; each return against the function's
   results; each call against its callee's signature. A condition is never
   a parameter or a result.
5. A tail call targets a function of the same cycle and convention, with
   the same results.
6. Facts against types: a range inside its width, `in bounds` only on an
   element, `defined` never on a byte.
7. Data: each relocation names an object or a function that exists.

Cost: O(blocks + edges + instructions + operands + c log c for c cases)
for a function, O(functions + calls) for the program. Space: two numbers
a block for the intervals and one a value for its place.

## 5. LLVM text

The emitter is one loop over each function's blocks, and writes:

| Form | LLVM |
|---|---|
| program | `target triple` and `target datalayout` from the backend's table of targets |
| integer, float, vector, byte, address, code, condition | `iN`, `float`/`double`, `<n x iW>`, `i8`, `ptr`, `ptr`, `i1` |
| function | `define internal fastcc` or `tailcc`; an entry `define` with the C convention; no result `void`, one its type, several a literal struct |
| block parameters | a `phi` at the head, one entry for each jump or branch that reaches it, collected in one pass over the ends |
| jump, branch, switch | `br label`, `br i1`, `switch iN ... [ ... ]`; a missing default is one shared block that is `unreachable` |
| return, tail call | `ret`, with `insertvalue` for several; `musttail call tailcc` then `ret` |
| call | `call fastcc` and `extractvalue`; a C call written by the ABI of the target |
| constant, undefined | the literal in place; `poison` |
| offset, element | `getelementptr inbounds i8, ptr %b, i64 c`; `getelementptr inbounds nuw [s x i8], ptr %b, i64 %i` |
| load, store | `load`/`store` with `align` and `volatile` |
| atomic load, store, compare exchange, update, fence | `load atomic`, `store atomic`, a strong `cmpxchg` and `extractvalue`, `atomicrmw`, `fence`, at the order and at the alignment of the integer; a read that does not acquire at `acquire` |
| data | `private unnamed_addr constant` of a packed struct of byte runs and pointers |

`clang -O2 -ffp-contract=off` reads it (`design.md`, 2 and 3).

**LLVM's alone**, in the emitter and nowhere else: the C ABI of each
target (which struct is coerced to registers, which goes `byval` or
`sret`, as `clang -S -emit-llvm` writes it; LLVM leaves this to whoever
emits, read in `design.md`, 2); the conventions' names; a function of a
cycle with more than three result scalars gives them through an address
(the old fix `ac55137d0`); the phis; the shared `unreachable` block; the
names of facts; the arm64 barriers.

**A second emitter** reads the same form. Of it, C needs: labels and
`goto`, block parameters as variables assigned before each jump, `0` for
each `undefined` (C may not read an uninitialized local), each cycle of
tail calls as one function with a `switch` (Lean's C does only a
function's call of itself, read: `EmitC.lean`, `isTailCall`), and the
`CType`s, which the form keeps, so the C compiler does the ABI. QBE needs
phis from block parameters, the `CType`s for its aggregate types, and a
cycle as one function, since it promises no tail call (recalled). Cranelift has block parameters, `return_call` and
its own ABI (recalled for `return_call`). So the form keeps the cycles,
the `CType`s, the explicit `undefined` and facts by meaning, not by LLVM
name. Nothing is built for any of them.

## 6. What it needs of the erased copies

| Needed | Why | In B.3 and B.4 |
|---|---|---|
| each copy's body, only what runs, as flat nodes; its member | the lowering walks it once | yes: B.3.2, B.3.4 |
| sequence, bind, local, constant, call, erased part | the forms of `hello.lus` | yes: B.3.2 |
| `match` with each arm's constructor; loops, labels and each turn and break with its join point and arguments; tuples and projections; casts; functions in a body; function values | blocks, joins, tail calls, lifted functions | yes: B.4.1 |
| at a call, the copy called, or the declared function and its prototype, and the arguments that run in the callee's order | calls and signatures | yes: B.3.4 |
| the key arguments of a declared function as value forms | the keys of a row (sign, width, order) | yes: B.3.4, "a constant's value" |
| the layout of each binder, parameter and result, as data | leaves, offsets, the variant's slots | yes: B.4.2 |
| **each scalar's machine kind: integer width and sign, float precision, vector lanes and width, byte, address, code** | `Layout` writes a float as an unsigned integer (`design.md`, 5.4) | B.4.2 says "the kind of each scalar"; it must say floats and vectors |
| **each layout once by its shape, named by an index** | the leaves and slots of a layout are computed once | B.4.2 does not say it |
| the niche of each leaf | `!range`, `range`, the niche shape | in `Layout` (`Niche`) and `Laid` |
| **a constant's addresses: a function value or the address of another constant inside its value** | relocations; bytes cannot hold an address | B.3.2 says bytes; B.4.1 must say the addresses |
| cells: which binders have an address, with their layout | slots | B.4.1, "the primitives of memory" |
| `main` and the symbols of the root module with their prototypes | entries | yes: B.3.3, B.4.3 |
| one copy for each instance | one function each | yes: B.4.4 |

Derived by the backend, not needed from the walk: tail position (the
structure of the nodes), the cycles (the strongly connected parts of the
calls, an iterative Tarjan over the copies), termination (`Termination`
on the member, in `luminus_terms`, a base crate), and the size of each
callee.

Not needed: classes (what is erased is absent), proofs and tokens (the
row says what a proof gave), types beyond layouts.

**Beside the copies, from the run.** Two answers are not the rules':
which row of the backend's table a library external is, and the C symbol
of any other declared function. Both live in `luminus_names` (the roles,
`role_table.rs`; the symbols, `outside.rs`, `symbol`), which the rules
and the backend cannot read. So `luminus_cli`, which reads both, hands
the backend a table from each declared member the copies call to its row
or its symbol. Nothing changes in what B.3 and B.4 write. The rows need
a row of their own (B.6): of 295 `external`s in the library files of
the table, 85 play a role today (counted by `grep` over `#[role` before
each). `puts`, which `hello.lus` calls, and `exit` play none.

## 7. What the old backend met, made impossible

Read: `git log` of `lus_backend` by area, the subjects and bodies of its
fixes.

| Fix | What went wrong | Here |
|---|---|---|
| `a03a48d99` | a constructor laid out as a flat list of leaves: a field after a padded record too early | no layout in the backend: every offset is read from the rules' |
| `a00968ddd` | a vector aligned wrongly | the same |
| `a8d39dcfb` | a float in a variant moved as a word, and LLVM refused the module | a slot has the machine type of its leaf; no "word" payload exists |
| `1861cc0f2` | an `i1` tag, set on every turn | a condition is never a leaf; a tag is the layout's integer |
| `c854ebcf6` | `noundef` on a slot a constructor leaves undefined: a miscompiled program | `defined` comes from the leaf, by the same reading that makes the slot |
| `822c046b2`, `801567dde` | two limits of nesting, a variant of many scalars refused | no nesting in the form and no variant type; one bound of leaves, in the lowering |
| `e355b5b3d`, `693166a1b` | the verifier followed stack addresses into tail calls | a cell's token ends before the path gives its value (`architecture.md`, A sequence), so no address of a live cell reaches a tail call; nothing to follow |
| `88426d776` | a tail call missed behind a bind | the rule reads the form after erasure (section 1) |
| `a76862756` | unreached arms after a callee put in place | a block no path reaches is dropped where a callee is put in place |
| `3a7d7fb7c`, `b73642281`, `05c360044` | three fixes of `rir`'s text form and its reader | no parser: a test is a program (`tests/CLAUDE.md`) |

Kept as a rule, in one place: `ac55137d0` (results of a cycle past three
scalars, in the emitter) and `3d3284cbf` (facts at a callee put in place,
in the one function that puts it). The other fixes of `lower` were
erasure, instances and layout, now the rules' (`design.md`, 1).

## 8. The moves

Rows B.6 to B.15 of `scratchpad/plan.md`, each with what it holds and
where it ends. Each is sized from the parts of this design and from our
code: `copies.rs` (1,239 lines) is a walk of this kind with our density
of comments; `layout.rs` (1,066) is a reading of `Layout`; rustc's C ABI
of our two targets is 547 lines (`aarch64.rs`, `x86_64.rs`), and its
shared part comes on top.

| Row | Holds | Lines |
|---|---|--:|
| B.6 | the rows of the table, by role; the run's table of rows and symbols beside the copies | 250 to 450 |
| B.7 | the form, its builder, verifier and printer; the lowering of `hello.lus`'s forms | 1,500 to 2,250 |
| B.8 | the LLVM emitter, the driver of `clang`, `build` and `run`, the runner's mark | 900 to 1,450 |
| B.9 | values and control | 1,650 to 2,650 |
| B.10 | memory | 1,100 to 1,800 |
| B.11 | the C ABI of structs and vectors | 700 to 1,100 |
| B.12 | as fast as C | 700 to 1,200 |
| B.13 | the benchmarks, written again | 1,700 to 4,000 |
| B.14 | the rest of `compilation.md` | 1,350 to 2,300 |
| B.15 | the facts of accesses | a design first |

## 9. What I am not sure of

- **Sharing payload slots by offset and type.** It is rustc's rule for
  two scalars and the old backend's for any number. Whether LLVM cares
  whether two constructors share a register is not measured. It changes
  speed, never meaning, and it is one function.
- **`!range` on every load.** It is sound only if no load at a type reads
  a cell whose token says something else. The old backend wrote no range
  on a bounded field, because its language let a field be written before
  its proof was checked again. Ours reads at a type only where the token
  says the content is a value of it; the row of B.12 must check that
  against `retype` and `value_at`, which are no instruction.
- **The size of B.6.** Up to 210 library externals need a row, fewer
  where an `external` is a lemma that does not run. Whether a
  row can cover a family (each `fixed_integer_*` at its keys) or each
  needs its own is decided there.

## Sources

Read in this round:

- The erased copies: `design.md` whole; `luminus_rules/src/copies.rs`
  header, at `fa3ad59e6` (now the folder `copies/`); `luminus_rules_layout/src/layout.rs` header, `Laid`, `CType`;
  `luminus_terms/src/known.rs` (`Known`, `Table`, `Instruction`);
  `luminus_names/src/role_table.rs` header, `outside.rs` (`symbol`);
  `luminus_checker_report/src/copies.rs`; `library/prelude.lus`
  (`Scalar`, `Layout`); `language/compilation.md`; `language/values.md`,
  `loop`; `architecture.md` (the table, A sequence, Depth).
- The old backend: `rir.rs` (types, `Op`, `End`, `Function`), and the
  fixes named in section 7.
- Cranelift (cloned here, sparse): `ir/dfg.rs`, `ir/layout.rs`,
  `ir/instructions.rs` (`BlockCall`), `verifier/mod.rs` header,
  `dominator_tree.rs` header.
- MLton: `ssa/ssa-tree.sig` (`Exp`, `Transfer`, `Block`), the list of
  `ssa/` and `backend/`, `backend/rssa-tree.sig` (`Operand`, `Statement`,
  `Transfer`).
- rustc: `rustc_abi/src/lib.rs` (`BackendRepr`, `Scalar`),
  `rustc_codegen_ssa/src/mir/operand.rs` (`OperandValue`),
  `mir/analyze.rs` (`non_ssa_locals`), `rustc_middle/src/mir/syntax.rs`
  (`TerminatorKind`).
- Lean 4: `Compiler/IR/Basic.lean` (`IRType`, `FnBody`).
- Zig: `src/Air.zig` (the head and `block`), `codegen/llvm.zig`
  (`isByRef`).
- Papers: Appel, "SSA is functional programming", 1998, whole; Braun et
  al., "Simple and efficient construction of SSA form", CC 2013, pages 1
  to 4; Ullrich and de Moura, "Counting immutable beans", IFL 2019, pages
  1 to 3; Maurer et al., "Compiling without continuations", through the
  note of `reference/papers`.

Read for held values: rustc `rustc_target/src/callconv/mod.rs`
(`PassMode::Indirect`), `rustc_codegen_ssa/src/mir/block.rs`
(`codegen_argument`, the tail call's temporaries, `make_return_place`),
`mir/mod.rs` (the return place), `rustc_mir_transform/src/dest_prop.rs`
(head); clang `CGCall.h` (`ReturnValueSlot`), `CGCall.cpp` (indirect
arguments, `dead_on_return`), `CGExprAgg.cpp` (`withReturnValueSlot`),
`CGDecl.cpp` (`isNRVOVariable`); LLVM `LangRef.md` (`sret`,
`dead_on_return`); Zig `lib/std/zig/AstGen.zig` (`ResultInfo.Loc`),
`AstRlAnnotate.zig` (head). Recalled, not read: Zig's issue of a result
location read while it is written.

Recalled, not read: Kennedy, "Compiling with continuations, continued"
(three addresses tried: Microsoft Research gave a 502 page, the other two
no PDF); Georgiadis and Tarjan on certifying dominators; Cranelift's
`return_call`; QBE's IL and its tail calls.
