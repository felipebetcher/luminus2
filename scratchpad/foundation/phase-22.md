# Phase 22: Cells and paths, first part

The plan, for the coordinator to read before anything is built.

## Where things stand

`luminus check --root std=library library`: 142 errors, 48 s. `memory.lus`
has 28. Of those, 17 are an `Array(T, n)` read where a `List(Content(T))` or
a `Content` is asked (phase 23), 5 are tokens the search does not find (phase
24), 2 are `-> constant Heap` (here), 1 is `constant Pointer(T)` as the
result of `static` (here, LUS2018 today), 2 are arithmetic over `size` that
stays an atom (here), 1 is `malloc` (a record whose fields a later phase
reads).

Nothing computes `layout`. No path steps through a `Pointer`: `.dereference`
and `.pointer` are LUS9003, and so is `mutable v.f = e;`. There is no float,
no string, no address value and no function the checker runs.

## What the research found

- **The earlier compiler** (`/Users/me/dev/luminus/compiler`) ran the
  checker's memory as a store: `lus_core/src/strict/memory.rs` (2,800 lines),
  cells that split into fields and elements when a place inside was
  touched, addresses as symbols with a path. The kernel had its own copy
  (`lus_kernel/src/strict/cells.rs`, 2,700 lines), and the elaborator kept
  what each cell held and which parts were empty
  (`lus_elab/src/memory.rs`, 7,800 lines). Its largest class of defects
  was the two machines drifting: different step counts, one reading
  `at_cell` the other not, allocator arguments read at other places
  (7af7e4175, efe2474d4, 1a0ba40b6, d5b52317c). The escape check, a walk
  of the value form that refuses any symbol, was sound. Its layout was
  one function used by conversion, `3.1` and `Valid`, with a copy in the
  kernel, and needed a memo keyed by the shape of the type after one
  program laid out half a million types (59e1b66ff).
- **rustc's CTFE** (`rustc_const_eval/src/interpret`) keeps bytes with a map
  of provenance and an init mask; a typed read decodes bytes. At the end,
  `intern.rs` walks the pointers of the result and refuses a dangling or a
  mutable one. **Zig** (`Sema/comptime_ptr_access.zig`, `mutable_value.zig`)
  keeps typed values, and reinterprets through bits only in a view
  (`Sema/bitcast.zig`); a result that reaches a comptime allocation is
  "runtime value contains reference to comptime var". **C++20** constexpr
  keeps typed objects with lifetimes, and `bit_cast` is the one view. None
  of them re-runs the evaluation: rustc and Zig trust their interpreter.
  Lean keeps effects out of its kernel.

## A. The checker's memory: the contents are in the types of the tokens

The language already says what a cell holds where it says what an access
is: `Access(at, content)`, and a read gives the content ("reading is
knowing", `memory.md`). Every operation on a cell takes the content as an
argument the elaborator wrote, found from the access: `read` and
`move_out` their `content`, the array forms their `cells`, `bytes_of` its
`content_bytes`. So when the checker runs a function, the content of each
cell is already a value of its run, carried in the erased arguments.
The checker's memory needs no store:

- `read` and `move_out` compute by the equation of their result, read off
  the signature as `equation.rs` reads the externals of the fixed
  integers: `same: .Initialized(got) == content` with `content` at
  `.Initialized(v)` names `got` as `v`, by the injectivity of a
  constructor. `write` gives its token. A token's value is nothing anyone
  reads (two tokens of one type are one), so it is a new variable, as
  the proof of an equation is today.
- `allocate`, `allocate_array` and `deallocate` of malloc are names the rules
  know: in a run of the checker an allocation never fails and gives a new
  variable of origin `Allocated` for its address and for each token. Two
  allocations are two variables, so never one value; nothing orders them,
  so no counter has to agree between the elaborator and the kernel.
- An address of the checker's memory is such a variable, and it is no value
  form. The walk that reads a constant to its value form
  (`constant.rs`) says LUS2035 where it meets one, in an erased part too,
  as the earlier compiler did.
- `-> constant U`: `Check::known` and `callee_verdict` read the call as a
  closed term; a call is a head that opens by running the body, kept as
  one neutral as a definition is, so it is computed once a check. A call
  stands only on a path the checker decides (LUS2034).

So the elaborator and the kernel run one text, the evaluation they share,
and the elaborator keeps no record of cells. The bound of the memory
(LUS9005) counts the allocations of a run.

What I set aside: a store of cells as the earlier compiler and Zig have. It
would be a second account of what a cell holds beside the type of its
access, which the kernel would have to run again or trust.

## B. Layout in the kernel

`layout(T)` is a step of `compared_step`, as a rule of computation is
(`rules/layout.rs`): the rules of `compilation.md`, one text the elaborator
and the kernel both run. A type is read to its weak head; a record is laid
out as a C struct of its fields in the program, an erased field
`.Erased`; a type of several constructors by the tag it needs (decided once
at the declaration, `needs_tag`), the constructors built, and the niche of
each scalar, with `#[tagged(W)]`. It is stuck where `memory.md` says, and at
a type asked inside its own layout. The value is made of the constructors
of `Layout` the block states (`Known`). `size` and `align` are definitions of
the library over it and compute with it, so `NoSize` is decided by
`.Reflexivity` where the size computes, and `size(T)` stays an atom of the
arithmetic where it does not. `size(Array(T, n))` reduces to `n` times an
atom at an open `T`.

Cost: O(the nodes of the layout); the cell of the neutral keeps it within a
check. A memo across checks, by the shape of the type, waits for a count
that shows the same type laid out again.

`rep` and `to_bytes` stay with `Valid` and bytes (23a): only they read a
scalar as its bytes.

## C. `Full` and `Filled`

`Full(content)` is a goal form: it holds at `.Initialized(v)` with
`Filled(v)`. `Filled(v)` holds at a type that holds no array, by
`value_without_array_is_filled`, at a record field by field, and by a fact
in scope. A stage of the end of a statement, beside the judgments
(`judgment.rs`), writes the proof with the lemmas of the prelude.

Moved to phase 23: **the steps of the contents** and **`Filled` at an
array**. Each reads a list of cells (`content_at`, `update`, `take`,
`drop`, `append`), and only an array gives one: phase 23 makes an array a
value and `Array(T, n)` a list in an erased position. Nothing a program can
write before then reaches them.

## D. Values

- **`Content`.** A `T` where a `Content(T)` is expected is its
  `.Initialized`, a constructor of `T` or a call whose type only that place
  fixes included (a rule of `Check::checked` where the part is mismatched,
  as a cast is). `.Uninitialized` as a value in code that runs is LUS2024.
- **Strings.** One more literal node, its bytes interned, of type
  `Pointer(Text)`, a value form; in an erased position the bytes, a `Text`.
  `Frozen` of it is the search's (phase 24).
- **Floats.** A float literal is one more literal node, its precision and
  its bits, read from the decimal by Rust's `str::parse` for `f32` and
  `f64`, which rounds correctly at each width (no outside library).
  `from_bits(precision, bits).x` at a literal computes to it, and
  `bits_of` of it to its bits: the equation rule names a float by its bits
  as it names an integer by its number. Then the externals of `floats.lus`
  compute on literals by the same rule, through `Gives`. The row of `Equal`
  at two float literals is equal or not at once. The operators and the
  table of instances at `f32` and `f64` are rows of `operators.rs`. A float
  at a precision that is a key is not read (LUS9003), as an integer at a
  key is.
- **Addresses.** `==` and `!=` on addresses are `decide_address_equal` and
  `decide_address_not_equal`. The row of `Equal` at two addresses of the
  checker's memory is equal or not at once.
- **Parts.** The rows of the table of instances at `Part` that phase 20 did
  not write.

## E. Addresses and paths

- A declared value of type `Pointer(T)` is an address: a head nothing
  opens (`Head::Member`), and a value form. A declared value of any other
  `free` type is LUS2031 (`admit.rs`, `declared_class`).
- `blocks.rs`, `reaches`, reports a file that writes `.dereference`,
  `.pointer` or an index step, and `sources.rs` gives it the edge to
  `std.memory`, as it gives those of the bare modules.
- `p.dereference` where a value is expected is `read(at = p)` at a `free`
  type and `move_out(at = p)` at any other, bound in front of its statement
  and taken apart, so the value is `got` and `same` is in scope.
  `p.dereference.pointer` is `p`. `mutable p.dereference = e;` is
  `write(at = p, value = e)`. The access is a token the call leaves out;
  the search (phase 24) finds it and forgets a `free` content. Until then
  each is LUS9003 "does not search for the token", and a call that names
  its access, `read(at = p, access = mine)`, is accepted: that is how the
  tests of this phase read and write.
- `mutable v.f = e;` on a local with no address writes that path: the local
  is bound again to its constructor with the field replaced, the fields
  after it that mention it checked again in one go. A field or index step
  through a `Pointer` is the cut and mend of phase 23 and stays LUS9003.
- **A `match` on an address.** `rows.rs`, `kind`, reads a scrutinee of type
  `Pointer(T)` as the content `v` of the access at `p`: an erased unknown
  that the access the search finds fixes, with each branch refining `v`.
  The term holds the access it reads the tag through, so the kernel takes
  apart an erased content whose branches run only there, and the backend
  knows the load. Positivity refuses it in a type of the block. Until the
  search it is LUS9003 at the token, as a read is.

## Tests

- `tests/memory/`: layouts of records, tags, niches, `#[tagged(W)]`,
  stuck layouts, `size` in arithmetic and `NoSize`; reads and writes with
  the access named; `Full` and `Filled` holding and failing (LUS4005);
  `Content` from a value; `.Uninitialized` in code (LUS2024); a declared
  address and LUS2031; `mutable v.f = e;`; `.dereference` and a `match` on
  an address with the token left out (LUS9003, a line of `waits.txt` for
  phase 24).
- `tests/constants/`: functions the checker runs, an allocation in one,
  LUS2035, LUS2034.
- `tests/literals/`: floats, strings, rows of `Equal` at them, the
  operators and instances at floats.
- A feature of `meetings/features.rs` for the paths and the reads, with
  the programs its row of `pairs.txt` asks.
- The oracle: an operator that changes the access a `match` on an address
  names, one that writes an address of the checker's memory into a value
  form, and the reasons added to `refusals.rs`.

## In the library

Of the 28 of `memory.lus`: the 2 of `-> constant`, `static` and the 2 of
`size`. The rest are phases 23 and 24.

## The order

B, then D (floats and strings), then E, then A, then C, each committed with
its tests. A needs the reads of E.

## While building

- **B built.** `layout` computes (`luminus_kernel`, `layout.rs`); niches of
  addresses, tags and bounded fields. `#[tagged(W)]` waits: no attribute
  is read by the elaborator (LUS1014 and LUS1015 are raised nowhere), and
  no phase owns attributes. It comes with a reading of the attributes in
  one place, later in this phase.
- **A defect of `class.rs`, fixed.** `Box(Box(u8))` was `ghost`: the inner
  mention was read as the type meeting itself at arguments of one class,
  and the cycle that made gave the least class. `List(List(R))` was
  `ghost` wherever `List(R)` had no class kept, so the answer hung on a
  shortcut. A mention whose arguments are parts of those above is now
  expanded (`occurs_within`).
- **A defect of the oracle, fixed.** `DeclaredOnce` wrote a type used once
  under a declaration held `ghost`, which stands; the full run did not
  reach it, since that block was mutated in another program first.
- **For 23a.** With `size` computing, `bytes.lus`
  `array_of_plain_is_plain` (2722) gets past the hole at 2726 and spends
  the bound of steps in 11 s at 2728, in `unify::finish`, comparing two
  `match`es through `arithmetic::cancelled`. That file is `Valid` and
  bytes.
- `memory.lus` `offset_zero_is_retype` wrote `T: Type` where `Array` asks
  `linear Type`; fixed in the library.
- **Floats built.** A literal is `from_bits(p, bits).x`; `bits_of` is a
  step of the machine (`Computed::BitsOf`), not a step of comparison: as
  a step of comparison the class of a result `(r, same: Gives(...))`
  evaluated `sum_outcome` on calls of `bits_of` that never opened, and
  went down a closed number one at a time to the bound. `from_bits` is
  declared after `bits_of`, so it is found as the block states it read
  (`Run::literal_of_bits`), as `natural` is. The table of instances at a
  `Part` was already whole.
- **`Content` and `==` on addresses built.** A `T` where a `Content(T)` is
  expected is its `.Initialized`; a `match` or a block there is checked
  against the `Content` and its value meets it inside (the test of
  meetings found the first version inferring them).
- **Strings, to phase 24 (proposed).** A string literal needs a literal
  node of the terms for its bytes, which are a `Text` in an erased
  position, and it is used only through `Frozen(literal, bytes)`, which
  the search for tokens reads. Nothing before the search can use one.
- **Paths of an address built.** `p.dereference` reads, `mutable
  p.dereference = e;` writes, `p.dereference.pointer` is `p`; each leaves
  the access to the search (LUS9003 until phase 24). A declared value in
  the program that is no address is LUS2031; the oracle's poison value
  is held `ghost` for it.
- **`mutable v.f = e;` of a local with no address, to phase 23
  (proposed).** `memory.md` reads it with the cut of a record in a cell:
  a record is its fields, each path counted, a whole use the constructor
  of the fields as they are then. One model, built once there.
- **`Full` built** where the content is `.Initialized(v)` and `Filled(v)`
  computes to a value (a type with no array). Not yet: a fact `Solid(T)`
  or `Filled(v)` in scope answering for a type whose layout waits. The
  oracle's `Ghost` operator marked a binder already `ghost`; fixed.
- **A built.** `Kind::Checked` for a result `constant U`; the checker's
  memory keeps no store; a constant that allocates, writes, reads and
  frees computes, and an address that leaves is LUS2035. A bare former
  whose parameters all have defaults was no type (`Heap` in
  `-> constant Heap`); `some.rs` now applies it to its defaults. Not yet:
  LUS2034 for a call on a path the checker does not decide; `static`'s
  cell (phase 23, static memory).

## Closing

The closing run (`tunings=all pairs=all`): programs and oracle whole;
the meetings found a function the checker runs whose type was written
behind a name, fixed in 6c304c9. `luminus check --root std=library
library`: 113 errors, 55 s (142, 48 s before the phase). `floats.lus` has
none; the 20 of `memory.lus` are arrays (23), tokens (24) and `malloc`.
