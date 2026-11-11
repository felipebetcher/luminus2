# Compilation

What runs is what is of class `free` or `linear` at the instance. Every binder
held at `ghost` or `tracked` is erased, and so is every erased definition,
every tracked function and every token: none is code, and none is in a frame, a
prototype or a symbol. A call of a total definition whose result has no size
and whose body reaches no `external` is no code, and neither is building or
taking apart a value of no size ([No size](proofs.md#no-size)). A function
whose result is `constant` runs in the checker, and what runs receives its
value ([Constants and keys](values.md#constants-and-keys)).

**Layout.** `size(T)` and `layout(T)` are the layout these rules give `T`
([Cells and paths](memory.md)).

- A record is its fields in the program, in the order they are declared,
  laid out as a C struct of the target: each field at the next offset its
  alignment divides, and the size rounded up to the largest alignment. A
  tuple is the same. With no field in the program, the size is 0 and the
  alignment 1. A field of no size takes no byte and keeps its alignment.
- A field held at `ghost` or `tracked` has no byte, and so has a field whose
  type is of class `ghost` or `tracked` under the parameters of its type as
  they are declared. A type of no constructor has no byte.
- The types of the backend's table:
  - `FixedInteger(sign, width)` is its width in bits, aligned to its size.
  - `Float(precision)` is the unsigned integer of its width, its bits lowest
    first.
  - `Vector(sign, width, lanes)` is `count(lanes)` times the bytes of the
    width, aligned to the lesser of that size and 16, lane 0 lowest. Where
    the width or the count is not a constructor, `layout` of it is stuck.
  - `Byte` is one byte, at alignment 1.
  - `Pointer(T)`, `Thread(R)` and a function value are one word, aligned to
    the word, whatever their types name.
  - `Array(T, n)` is `n` times `T`, aligned as `T`.
  - `Unaligned(T)` is `T` at alignment 1.
  - `Text` has no size of its own, and neither has any other declared type
    of class `free` or `linear` ([Definitions](syntax.md#definitions)).
- A type of one constructor is its record, with no tag.
- A type of several constructors in which every constructor but one has a
  field of a type of no constructor is laid out as that one alone. The others
  are never built, and a branch that takes one is unreachable code. Only the
  declared constructors of the head of the field's type are read, never its
  indices.
- A type of several constructors whose indices leave one constructor at each
  instance ([No size](proofs.md#no-size)) has no tag: the record of each
  constructor is at offset 0, and the size is the largest of theirs, rounded up
  to the largest of their alignments.
- Any other type of several constructors has a tag. It has the niche shape
  where that applies and its definition does not say `#[tagged(W)]`
  ([Definitions](syntax.md#definitions)), and the tag shape otherwise.
- The tag shape has the tag at offset 0: the place of the constructor in the
  declaration, from 0, as an unsigned integer of the smallest of 1, 2, 4 and
  8 bytes that holds the last one, or of `W`. The record of each constructor
  starts at the first offset after the tag that the largest of their
  alignments divides. The alignment is the largest of the tag's and theirs,
  and the size is that start plus the largest record, rounded up.
- The niche of a scalar is the range `lo ..= hi`, which may wrap, of the
  values it can hold: of a `Pointer` or a `Thread`, `1 ..= 2^64 - 1`; of a
  tag, `0 ..= n - 1` for `n` constructors; of a field `f` of unsigned integer
  type in a constructor of a named `type`, the values left by every field of
  that constructor held at `ghost` whose declared type is
  `NaturalLess(natural(f), c)`, `NaturalLessOrEqual(natural(f), c)`,
  `NaturalLess(c, natural(f))` or `NaturalLessOrEqual(c, natural(f))`, `c` a
  numeral; of any other scalar, every value. A tuple takes no niche from its
  proofs. The niche of a layout is the niche of one scalar in it, at its
  offset: of a record, that of the field that leaves out the most values, the
  first of equals; of `Unaligned(T)`, that of `T`; of the tag shape, its tag;
  of the niche shape, its scalar with the values it takes. An array and a type
  with no tag have none.
- The niche shape applies where every constructor but one, `held`, takes no
  byte, and the niche of `held` leaves out at least as many values as there
  are other constructors. It is the record of `held`, aligned to the largest
  alignment among the records. With `k` others, the `j`-th other in the
  declaration, from 0, is the value `lo - k + j` of the scalar, modulo
  `2^(8 width)`; every other value is `held`; and the scalar then holds
  `lo - k ..= hi`. So `Option(Pointer(T))` is one word, `.None` the zero;
  and where the tag of `Error` holds `0 ..= 20`, `type { Failed(error:
  Error), Cancelled, TimedOut }` puts `.Cancelled` at 254 and `.TimedOut` at
  255.
- A some-type is laid out as the tuple of its fields, the parameters left out
  erased ([Tuple types](syntax.md#tuple-types)).

The type of every binder of class `linear` or `free` has a layout once the
`Type` arguments and the keys are known, and it is LUS6002 where it has none:
a type stuck on an erased value; a field whose type mentions a `Type` the
same constructor or tuple binds; an `Array(T, n)` held by value whose `n` is
not closed; a type that holds itself, or a type of its cycle of forward
declarations, at the same or a larger type, in a field not behind a
`Pointer`; `Text` and any other declared type with no size; and a type of
`2^64` bytes or more. Such a type is refused wherever the build lays it out,
behind a `Pointer` too, and so is a call that needs its size, as `index`,
`slice`, `allocate_array`, `move_array` or `size_word` of `memory.lus` at it.

**Instances.** Every `Type` binder, every key
([Constants and keys](values.md#constants-and-keys)) and every binder whose
type is a function type to `Type` is monomorphized, from `main` outwards. A
generic definition is compiled once per instance, and a binder whose type is of
class `ghost` or `tracked` at the instance is erased there. Two instances that
differ only in a variable of the program are one. A call whose type arguments
erase a binder that the body of the callee reads, by handing it to an
`external` at a binder in the program or by matching on it with more than one
branch, is LUS6008. Every instance is reached from `main` in finitely many
steps ([Constants and keys](values.md#constants-and-keys), LUS6004).

`main` is the C `main` of the program: it receives nothing and returns 0. A
`main` that gives an `Exited` never returns, since `exit` ended the process.

**Control.**

- A `match` reads the tag, or the scalar of the niche, and jumps; it reads no
  field. A `match` on a key, on a top-level definition whose value is a
  constructor, such as `target` ([System library](library.md)), or on a value
  that is not in the program (rule 5 of [Rules](theory.md#rules)) is its
  branch, and reads nothing at runtime. The body of a row reached on two paths
  is one block ([`match`](syntax.md#match)).
- A call in tail position to the enclosing definition, or to one of its
  cycle of forward declarations, is a jump, so such calls run in constant
  stack. A recursive call anywhere else uses the stack in a `function` and is
  LUS5002 in a `loop`.
- A `loop` is compiled in place: its written variables are in registers, a
  call of its name jumps to the top, and a call of its `break` past its end.
  The code after a `match`, block or loop that a call of a loop jumps out of
  is a label its ends jump to, not a function ([`loop`](values.md#loop)).

**Values.**

- A `free` value is copied bit by bit, and a `linear` one is moved. There is
  no reference counting and no garbage collector.
- A read is one load for each leaf of its type, and a write one store for
  each. A field step is a constant offset, and `index` and `slice` are an
  addition. A write of a variant stores its tag and the leaves of its
  constructor, and no other byte.
- A local is a register, or, when it has an address, a slot of the frame from
  its binding to its `}` ([Cells and paths](memory.md)). `alloca` is a
  variable-length array, whose cell ends at the `}` of its block, and in a loop
  at the end of each turn
  ([The stack](library.md#the-stack)).
- A parameter in the program that the result names, a bare name after `->`,
  is given back in place: nothing is copied. `f(x)` copies a `free` value of
  any size, and `f(at = x.pointer)` passes one word. A call through a
  function value, and a call from C, pass such a binder as its leaves and get
  it back as its leaves.
- An array, a record or a variant of more than 4096 leaves, a variant with
  no tag, and a variant one of whose constructors holds such an array are
  held in memory and passed by their address. A function gives one back into
  a slot its caller passes, as C's `sret`. One block is copied into another
  only where one of the two is written while the other is still read.
- `[e; n]` is `n` stores of `e`, and `[.Uninitialized; n]` is nothing.
- A function value is a code address. A lambda is a closed top-level function,
  with no captures and nothing allocated ([Functions](syntax.md#functions)). A
  call through a function value is indirect, but a call of a field of an
  instance given as a key is a direct call
  ([Constants and keys](values.md#constants-and-keys) and
  [Traits and instances](tokens.md#traits-and-instances)).
- A mention of a top-level definition that is not a function is its value form,
  never a call ([Constants and keys](values.md#constants-and-keys)). A constant
  and a string literal are in read-only static data, once. A cell of static
  memory and a declared value are data symbols
  ([Definitions](syntax.md#definitions)). A field path on a module is the
  field.

**Symbols.** The root module is the file named on the command line of `lus
build` or `luminus run`, the one that holds `main`. Each `public` definition of
it that runs is a symbol whose C prototype is read as that of a declared
function is (below), but one with a `Type` binder or a key, or that takes or
gives an array by value or a code address, is no symbol. A `public` constant
is no symbol. A `public` definition whose value names a function of the
program is an alias of its symbol, and one whose value names a declared
function is the C symbol itself.

**Atomics.** An instruction of `atomic.lus` is one atomic instruction of the
target, at its order of C11: `.Relaxed`, `.Acquire`, `.Release`,
`.AcquireRelease` for `acq_rel` and `.Sequential` for `seq_cst`
([Atomics](concurrency.md#atomics)). An instruction over a sequential cell is
at `seq_cst`. An atomic cell has the layout of the cell it was made from, and a
`SequentialCell` has no bytes. A read whose order does not acquire never passes
a later store: on Arm, POWER and RISC-V a branch on the value read follows it.
On arm64 an instruction that writes a sequential cell is followed by `dmb ish`,
and one that reads it is preceded by `dmb ishld`.

**Declared functions.** A declared function that runs is an instruction
where the backend's table has it, and a C symbol otherwise.

An instruction is lowered in place at its instance, with no call. The table
holds the operations of `fixed_integers.lus`, `floats.lus`, `simd.lus`,
`memory.lus`, `bytes.lus`, `atomic.lus` and `device.lus`, and
`prophecy.resolve`, which is nothing. `retype`, `bytes_of`, `value_at`,
`bytes.pack` and `bytes.unpack` are no instruction. `size_word` and
`align_word` are constants of each instance; for `Array(T, natural(count))`
the size is the count times `size_word(T)`, checked. `device.read` and
`device.write` are volatile. An
operation on floats has no flag: none reads or changes the floating-point
environment, nothing is fused or reordered, and a fused multiply-add is only
where the program names one. Some instructions call C:

- `allocate` and `allocate_array` call `malloc`, size 0 too, and a null is
  `.None`; `resize_array` calls `realloc`, and on failure the block stays
  where it was; `deallocate`, `deallocate_array` and `deallocate_libc` call
  `free`; `move_array` calls `memmove` and `copy_bytes` `memcpy`;
- `puts` and `exit` call the C functions of those names;
- `spawn` and `join` call `pthread_create` and `pthread_join`, with one block
  from `malloc` for each thread, which `join` frees. Where `malloc` or
  `pthread_create` fails, `spawn` gives the state back.

A C symbol is called with the C convention of the target. Its C prototype
has its binders in the program that have a size, in order, and its C result
is the fields in the program of its result; tokens and erased binders are
absent. An unsigned integer of `N` bits is `uintN_t`, a signed one `intN_t`,
a `Byte` `unsigned char`, an `f32` `float` and an `f64` `double`, a
`Pointer(T)` `T *` that is never null, an `Option(Pointer(T))` a `T *` that may
be, and a `Pointer(Text)` `char *`; an `Unaligned(T)` is `T`,
and a record with such a field the packed C struct; a tuple or a variant is
the C struct of its layout, and a value held in memory inside it crosses as
its bytes. A vector of 8 or 16 bytes crosses, alone or in a struct, as the C
of the target passes one of that size: `uint32x2_t` and `uint32x4_t` on
`arm64-apple`, `__m64` and `__m128i` on `x86_64-linux`. An array (LUS6010), a
code address (LUS6011) and a vector of any other size (LUS6015) do not cross
by value. The symbol is the name written after `=` in
the declaration, or else the name of the `external`, and it has one C type
(LUS6006). A declared function is called, and never used as a function
value (LUS6014).

A declaration written with `...` is a C function that takes more arguments
than it names. Its C type is what stands before `...`, followed by `...`,
and each call passes after them the binders written after `...`, where the
target passes the arguments of `...`. Several declarations may name one
symbol, `= "open"`, where they agree on what stands before `...` and on the
result (LUS6006). A binder after `...` that C would promote, an integer
narrower than 32 bits, a `Byte`, a variant or an `f32`, is LUS6013.

No C header is read: each C function and type a program uses is declared by
an `external`. The linker finds a symbol in the C library of the target, or
in what `luminus build` and `luminus run` are given: a library by `-l NAME` in the
directories `-L DIR` adds, and C files, objects and static libraries by their
paths, in that order.

The compiler tells LLVM what the checker proved of the accesses of a `Pointer`
parameter, as `noalias`, `readonly`, `dereferenceable` and `nonnull`. None
changes what a program means, and `luminus build --no-attributes` drops them; the
attributes of [Definitions](syntax.md#definitions) stay.

## References

- Protzenko et al., *Verified Low-Level Programming Embedded in F\**, ICFP
  2017. Erasure at extraction.
