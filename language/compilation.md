# Compilation

What is held `free` or `linear` at the instance is in the program: it has a
layout, and a binder of it a place in a frame. Every binder held at `ghost` or
`tracked` is erased, and so is every erased definition, every tracked function
and every token: none is code, and none is in a frame, a prototype or a symbol.
A call is code wherever it stands outside erased or tracked code
([Rules](theory.md#rules)), whatever the class of what it gives back:
`puts(text = "hello");` gives back only a token, and runs. A call of a total
definition whose result has no byte and whose body reaches no `external` is no
code, and neither is building or taking apart a value of no byte
([No size](proofs.md#no-size)). What a `constant` computes is computed by the
checker ([Constants and keys](values.md#constants-and-keys)).

## Layout

`size(T)` and `layout(T)` are the layout these rules give `T`
([Layout](memory.md#layout)).

- A record is its fields in the program, in the order they are declared,
  laid out as a C struct of the target: each field at the next offset its
  alignment divides, and the size rounded up to the largest alignment. A
  tuple is the same. With no field in the program, the size is 0 and the
  alignment 1. A field of size 0 takes no byte and keeps its alignment.
- A field held at `ghost` or `tracked` has no byte, and so has a field whose
  type is of class `ghost` or `tracked` under the parameters of its type as
  they are declared. A type with no constructor that can be built (rule 5 of
  [Rules](theory.md#rules)) has no byte.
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
  - `Text` has no layout of its own, and neither has any other declared type
    of class `free` or `linear` that the table does not hold
    ([Definitions](syntax.md#definitions)).
- A type of one constructor is its record, with no tag.
- A type of several constructors of which exactly one can be built (rule 5
  of [Rules](theory.md#rules)) is laid out as that one alone. A branch that
  takes another is unreachable code.
- A type of several constructors whose indices leave one constructor at each
  instance ([No size](proofs.md#no-size)) has no tag: the record of each
  constructor is at offset 0, and the size is the largest of theirs, rounded up
  to the largest of their alignments.
- Any other type of several constructors has a tag. It has the niche shape
  where that applies and its definition does not say `#[tag(W)]`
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
  type in a record, a constructor or a tuple, the values its fields held at
  `ghost` leave, each read by
  [Decided arithmetic](proofs.md#decided-arithmetic) as a comparison of the
  number of `f` with a closed number (`f != 0`, `natural(f) < 200`, `f == c`,
  or a definition the arithmetic reads to one), read as the declaration of
  its type writes it, at the `Type` arguments and the keys of that type and
  at the fields beside `f`, every other argument unknown: a fact counts where
  the arithmetic, given it as its one hypothesis, bounds the number of `f` by
  closed numbers, whatever the fact is written as; a fact that relates two
  fields bounds neither. A type has one layout in every copy that holds it
  and under every equation a proof gives, and a copy is made for the `Type`
  arguments and the keys alone ([Instances](#instances)), so a value written
  in a type that is neither of them bounds nothing, closed or not where the
  type is written. `type { (index: u64, small: natural(index) < 200) }`
  leaves a niche wherever it is held, and a type of a key `n` whose fact is
  `natural(index) < n` leaves one at the copy of each `n`. `index <
  length(items)` of an `items` that is no key leaves none, and neither does
  a fact written in a tuple type, as `(index: u64, small: natural(index) <
  200)`, which a proof of `n == 200` makes the tuple written with `n`: a
  tuple takes a niche from a field of a declared type, or from a declared
  type handed its field that bounds it. Where they leave
  values in more than one run, it is the least range that may wrap and
  holds them all, which leaves out the longest run of values left out, the
  lowest of equals; where they leave none, every value. Of any other
  scalar, every value. The niche of a layout is the niche of one
  scalar in it, at its offset: of a record, that of the field that leaves out
  the most values, the first of equals; of `Unaligned(T)`, that of `T`; of the
  tag shape, its tag; of the niche shape, its scalar with the values it takes.
  An array and a type with no tag have none.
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
- A some-type is laid out as a tuple of the parameters left out, erased, and
  the value ([Some value of a type](syntax.md#application)).

The type of every binder of class `linear` or `free` has a layout once the
`Type` arguments and the keys are known, the result of a function that runs
among them ([What runs](values.md#constants-and-keys)), and it is LUS6002 where it has none:
a type stuck on an erased value; a field whose type mentions a `Type` the
same constructor or tuple binds; an `Array(T, n)` held by value whose `n` is
neither closed nor computed from keys, and so a type whose key is given such
a value; a type that holds itself, or a type of
its cycle of forward declarations, at the same or a larger type, in a field
not behind a `Pointer`; `Text` and any other declared type with no layout; and
a type of `2^64` bytes or more. `Pointer(T)` is one word whatever `T` is:
only a read, a write or a call that needs `size(T)` lays `T` out, and such a
call at a type with no layout is LUS6002, as `index`, `slice`,
`allocate_array`, `move_array` or `size_word` of `memory.lus` at it.

## Instances

Every `Type` binder, every key
([Constants and keys](values.md#constants-and-keys)) and every binder whose
type is a function type to `Type` is monomorphized, from `main` outwards. A
generic definition is compiled once per instance, and a binder whose type is of
class `ghost` or `tracked` at the instance is erased there. Two instances that
differ only in a variable of the program are one. Two lambdas made from one
lambda of the source are one code where what they captured is one; their
bodies are not compared. A call whose type arguments
erase a binder that the body of the callee reads, by handing it to an
`external` at a binder in the program or by matching on it with more than one
branch, is LUS6008. How many instances a cycle may make is in
[Constants and keys](values.md#constants-and-keys).

`main` is the C `main` of the program: it receives nothing and returns 0. A
`main` that gives a value of a type with no constructor that can be built, as
`Exited`, never returns: the path that gives it has ended (rule 5 of
[Rules](theory.md#rules)).

## Control


- A `match` reads the tag, or the scalar of the niche, and jumps; it reads no
  field. A `match` on a key, on a top-level definition whose value is a
  constructor, such as `target` ([System library](library.md#system-library)), or on a value
  that is not in the program (rule 5 of [Rules](theory.md#rules)) is its
  branch, and reads nothing at runtime. The body of a row reached on two paths
  is one block ([`match`](syntax.md#match)).
- A call in tail position to the enclosing definition, or to one of its
  cycle of forward declarations, is a jump, so such calls run in constant
  stack. A call that stands in a block one of whose cells is still live, that
  of a local with an address or of an `alloca`
  ([The stack](library.md#the-stack)), is not in tail position: the cell ends
  at the `}`, after the call comes back, so the call may read it, and it uses
  the stack. A recursive call anywhere else uses the stack; where a call of a
  loop may stand is in [`loop`](values.md#loop).
- A `loop` is compiled in place: its written variables are in registers, a
  call of its name jumps to the top, and a call of its `break` past its end.
  The code after a `match`, block or loop that a call of a loop jumps out of
  is a label its ends jump to, not a function ([`loop`](values.md#loop)).

## Values


- A `free` value is copied bit by bit, and a `linear` one is moved. There is
  no reference counting and no garbage collector.
- A read is one load for each leaf of its type, and a write one store for
  each. A field step is a constant offset, and `index` and `slice` are an
  addition. A write of a variant stores its tag and the leaves of its
  constructor, and no other byte. A value of a type with no tag (Layout) is
  written so where the copy tells the constructor it holds, by its type there
  or by a test that ran. Where nothing at the copy tells it, as for a value
  bound from a parameter of that type, the value is moved whole, as C copies
  a union: a read and a write move the bytes of the layout that a leaf of
  some constructor covers, each once, whatever leaves share them, and those
  the constructor it holds does not cover are bytes of no value.
- A local is a register, or, when it has an address, a slot of the frame from
  its binding to its `}` ([A local with an address](memory.md#a-local-with-an-address)). The cell of
  `alloca` is in [The stack](library.md#the-stack).
- A parameter in the program that a function gives back as it was given,
  in a field of its result at every end, is given back in place: nothing is
  copied, whether the result names it by its bare name after `->` or by
  another. Where an end gives the field another value, as after
  `mutable x = ...`, that is a new value, made where it goes, and the
  parameter is not in place. `f(x)` copies a `free` value of any size, and
  `f(at = x.pointer)` passes one word. A call through a function value gets
  such a binder back in its result.
- A proof in scope at a point holds there whenever that point runs, of the
  values it names that run, and the compilation may assume it there: a bound
  proved of an index, the fact of a field (Layout), an alignment. It is
  assumed where the proof comes into scope and on no path that does not
  pass there, and nothing is assumed of a value that does not run. What a
  declared function gives is assumed as its type says
  (Declared functions, below); what calls a symbol from outside proves
  nothing, so nothing is assumed of a symbol's parameters.
- `[e; n]` is `n` stores of `e`, and `[.Uninitialized; n]` is nothing.
- A function value is a code address, and a lambda a top-level function
  ([Functions](syntax.md#functions)). Every function used as a value follows
  the C convention of the target (Declared functions, below). A call
  through a function value is indirect; what a call through a key is, is in
  [Constants and keys](values.md#constants-and-keys).
- A mention of a top-level definition that is not a function is its value form,
  never a call ([Constants and keys](values.md#constants-and-keys)). A value
  of `constant T` where code runs is its value form: at class `free`, an
  immediate at each mention, a function its code address, and a table copied
  at each mention, which `table.pointer` reads in place; at class `linear`, a
  new value at each mention, a constructor with no token inside; at class
  `ghost`, nothing. A constant
  and a string literal are in read-only static data, once. A cell of static
  memory and a declared value are data symbols
  ([Definitions](syntax.md#definitions)). A field path on a module is the
  field.

## Symbols

The root module is the file named on the command line of `luminus
build` or `luminus run`, the one that holds `main`. Each `public` definition of
it that runs is a symbol whose C prototype is read as that of a declared
function is (below), but one with a `Type` binder or a key, or that takes or
gives an array by value, is no symbol. A `public` constant
is no symbol. A `public` definition whose value names a function of the
program is an alias of its symbol, and one whose value names a declared
function is the C symbol itself.

## Atomics

An instruction of `atomic.lus` is one atomic instruction of the
target, at its order of C11: `.Relaxed`, `.Acquire`, `.Release`,
`.AcquireRelease` for `acq_rel` and `.Sequential` for `seq_cst`
([Atomics](concurrency.md#atomics)). An instruction over a sequential cell is
at `seq_cst`. An atomic cell has the layout of the cell it was made from, and a
`SequentialCell` has no bytes. A read whose order does not acquire never passes
a later store.

## Declared functions

A declared function that runs is an instruction
where the backend's table has it, and a C symbol otherwise.

An instruction is lowered in place at its instance, with no call. The table
holds the operations of `fixed_integers.lus`, `floats.lus`, `simd.lus`,
`memory.lus`, `bytes.lus`, `atomic.lus` and `device.lus`, and
`prophecy.resolve`, which is nothing. `retype`, `bytes_of`, `value_at`,
`bytes.pack` and `bytes.unpack` are no instruction. A declaration written
`#[operation_on_values]` ([Attributes](syntax.md#definitions)) is in the
table, and is lowered to one instruction or none that reads and writes no
memory: the operations of `fixed_integers.lus`, `floats.lus` and `simd.lus`
that take no token, and those of `memory.lus` and `bytes.lus` that compute an
address, a size or a value from values. `size_word` and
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
its bytes. A function value is the C function pointer of its binders in the
program and its result. A vector of 8 or 16 bytes crosses, alone or in a
struct, as the C of the target passes one of that size: `uint32x2_t` and
`uint32x4_t` on `arm64-apple`, `__m64` and `__m128i` on `x86_64-linux`. An
array (LUS6010) and a vector of any other size (LUS6015) do not cross by
value, and the vector does not in a struct either: how a target passes one
of another size hangs on its features, as AVX on x86-64. The symbol is the name written after `=` in the declaration, or else
the name of the `external`; several declarations may name one symbol where
they agree, and a symbol has one C type (LUS6006, at the declaration that
comes later in the order of the errors of the run,
[What a run reports](errors.md#what-a-run-reports)): what a pointer points
at is no part of it, since it changes no call and no link, as C's own
`void *` shows. A declared function used
as a function value is the lambda that calls it
([Operators](values.md#operators), A name standing unapplied), so a C symbol
is passed as a C function pointer and an instruction as the function that
holds it.

A type whose bytes the program handles is defined, not declared: a C struct
that crosses by value is a `type` with the same fields in the same order. An
opaque C type is a `ghost Type` behind a `Pointer`, and a function declared
to return one by value is a false prototype. `Text`, a declared `free Type`,
is the bytes of a string ending in a zero byte, with no layout of its own, so
it is held behind a `Pointer`.

A declaration written with `...` is a C function that takes more arguments
than it names. Its C type is what stands before `...`, followed by `...`,
and each call passes after them the binders written after `...`, where the
target passes the arguments of `...`. Several declarations may name one
symbol, `= "open"`, where they agree on what stands before `...` and on the
result (LUS6006). A binder after `...` that C would promote, an integer
narrower than 32 bits, a `Byte` or an `f32`, is LUS6013. A tuple or a variant
is a C struct, which C does not promote, and crosses after `...` as the
target passes a struct there.

The C prototype of a declared function is read at each instance a call
reaches, its `Type` arguments and keys known ([Instances](#instances)):
LUS6010, LUS6013 and LUS6006 are checked there, so `external release:
function (T: free Type, value: T)` called at `u64` and at a record is two C
types of one symbol, LUS6006 at the second. A binder whose layout stays
stuck at the instance is LUS6002.

No C header is read: each C function and type a program uses is declared by
an `external`. The linker finds a symbol in the C library of the target, or
in what `luminus build` and `luminus run` are given: a library by `-l NAME` in the
directories `-L DIR` adds, and C files, objects and static libraries by their
paths, in that order.

## References

- Protzenko et al., *Verified Low-Level Programming Embedded in F\**, ICFP
  2017. Erasure at extraction.
