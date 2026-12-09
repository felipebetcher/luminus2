# The facts of accesses and of proofs (B.15)

Part 2, the facts of proofs, is built: what it states, where, what it
does not state, and what it changed on the table. Part 1, the facts of
accesses (`noalias`, `readonly` and `dereferenceable` on a `Pointer`
binder), is designed and not built, and its rule has a hole that must be
mended before it is built (1, The hole). Part 3 is what the text says of
both. The facts written today are in `code_form.md`, section 3, The
facts.

## 1. The facts of accesses

### What LLVM says

Read in LangRef (`llvm/docs/LangRef.md` of the clone, December 2026):

- **`noalias`** on a parameter: the memory locations accessed through
  pointers *based on* the parameter are not also accessed, during the
  call, through pointers not based on it. The rule covers only locations
  that are modified during the call, by any means. It covers callees and
  other threads, unless their accesses happen before the entry or after
  the exit. Breaking it is undefined behaviour.
- **Based on**: a `getelementptr` and a `bitcast` are based on their
  operand. An `inttoptr` is based on "all pointer values that contribute
  (directly or indirectly) to the computation of the pointer's value". A
  pointer loaded from memory is based on what was stored, not on the
  parameter.
- **`ptrtoint`** captures both the address and the provenance.
  **`ptrtoaddr`** captures only the address. `memory.lus` lowers `address`
  as `ptrtoaddr`, `expose` as `ptrtoint` and `from_exposed` as
  `inttoptr`.
- **`readonly`**: the function does not write through this pointer.
  Writing through it is undefined behaviour.
- **`dereferenceable(n)`**: `n` bytes can be loaded at entry without a
  trap, and the pointer is not null. In the LangRef now it holds only at
  entry. rustc's codegen notes that before LLVM pull request 204795,
  `dereferenceable` implied `nofree`: the object stayed for the whole
  call (`rustc_codegen_llvm/src/abi.rs`, read). Apple clang 21 is older
  than that, so here it means the whole call.

Read in `llvm/lib/Analysis`:

- `isIdentifiedFunctionLocal` counts a `noalias` argument with an
  `alloca` and with a `noalias` call (`AliasAnalysis.cpp`).
- `isEscapeSource` counts an `inttoptr`, a load, a call's result and an
  `extractvalue` as escape sources (`AliasAnalysis.cpp`).
- `BasicAliasAnalysis.cpp`, `aliasCheck`: an escape source and an
  identified local object do not alias, where the object is not captured
  before the escape source.

So take a `noalias` parameter `p` whose address the call does not
`ptrtoint`. If the call remakes `p`'s address with `inttoptr` from a
number it got any other way (from memory, from the caller, from another
argument), LLVM answers that the two pointers do not alias. A write
through one and a read through the other can then be reordered. The same
holds for a pointer loaded from memory that equals `p`.

### What rustc does

Read in `rustc_ty_utils/src/abi.rs`, `arg_attrs_for_rust_scalar`, and
`rustc_middle/src/ty/layout.rs`, `pointee_info_at`:

- `noalias` goes on `&T` where `T` holds no `UnsafeCell` (frozen), on
  `&mut T` where `T: Unpin`, and on `Box<T>` behind an unstable flag. It
  never goes on a return value. The comment there gives the reason: on a
  return, the attribute has surprising semantics.
- `readonly` goes on a frozen `&T`.
- The pointee's size, which becomes `dereferenceable`, is zero for a
  non-frozen `&T` and a non-`Unpin` `&mut T`: there a spurious read could
  break an aliasing reference.
- `nofree` goes on a frozen `&T` and an `Unpin` `&mut T`, never on a
  `Box`, which may be freed during the call.

rustc reads all of this off the type. A pointer remade from a number
that reaches the memory of a live `&mut` is undefined behaviour in Rust's
rules: "the aliasing rules still apply: pointers and references that have
been invalidated due to aliasing accesses cannot be used anymore, even if
they have been exposed" (`with_exposed_provenance_mut`,
`library/core/src/ptr/mod.rs`, read in `rustc-extracts`). So Rust settles
`noalias` beside exposed provenance by making the program wrong.

Luminus cannot do that. A program the checker accepts has no undefined
behaviour. So the backend may write `noalias` only where the rules
proved that no access breaks it.

### What the rules know

- An access needs a token: `Access(at, content, part)` for a read and a
  write (`memory.md`, `Access`). Any part reads. Part 1 writes, moves out
  and ends a cell (`memory.md`, Parts).
- An atomic cell is written under its own tokens (`Cell`, `Seen`,
  `Turn` of `atomic.lus`), never under an `Access`.
- `from_exposed` takes a part of the access at `at` and gives `back`,
  with `Equal(back, at)` (`memory.md`, The number of an address). A
  pointer is an allocation and an offset (`memory.md`, Addresses), so
  `Equal` means the same allocation.
- Two pointers with `Equal` are interchangeable to the rules. To LLVM,
  only one of them may be based on `p`.

So holding a token is the "who may touch the cells" half of `noalias`.
The "through which pointer" half, *based on*, is not in the text: a
program may reach `p`'s cells through any pointer the rules equate with
`p`.

### The rule

Take a `Pointer` binder `p` of a copy that runs. Take an access at `p`
that the copy holds from its entry to every exit: a binder, or a field of
one, whose type is `Access(at = p, ...)`, given back at `p` in the
result. The *flow* of that access is the access and every token made from
it during the call: its parts, its views, its fields, its bytes and its
casts. That includes what callees do with what they are given. The flow
is found by following the one use of each linear value, which the use
count records (`luminus_rules_use_count`, `log::Given`). A token has one
use, so following one is a chain, not a search.

- **`dereferenceable(size(T))`** where `size(T) > 0`. The token says the
  cell exists at entry. Given back at every exit, the cell was not freed
  during the call: a free takes part 1 and gives nothing back, and a new
  allocation is not `p`'s allocation. That is the whole-call meaning of
  LLVM 21.
- **`readonly`** where no write in the flow is at `p`'s cells. This
  covers every row that writes: a store, a `copy_bytes` into the cells,
  a `freeze_bytes` and a move out.
- **`noalias`** where one of these holds:
  1. no write is in the flow, and the part held is not 1 on any path.
     No one writes the cells during the call: part 1 is not held
     anywhere, and atomics use other tokens. LLVM's rule covers only
     modified locations, so it is empty here.
  2. every access in the flow is at a *step* of `p`: `p` itself, a
     field, an index or a slice, a view, a `retype`, or a cast. Each
     step lowers to a `getelementptr` or to no instruction, so each is
     based on `p`. A call that hands a part of the flow to a callee also
     hands it a step of `p`, at a binder of the callee that itself
     passes 2.

  An access in the flow at any other pointer drops the mark. That
  covers `back` of a `from_exposed`, a pointer a read gave, a call's
  result, and another binder cast to `p`'s allocation. This is the
  answer for `from_exposed`: it is not refused, and the binder whose
  cells it reaches is simply not `noalias`.
- Across a cycle of calls, the marks are the greatest fixed point. Start
  with every binder marked, check each body under the marks of its
  callees, and drop what fails until nothing changes. That is sound for
  a property of every access: each access is in some finite call below
  the entry, and every pointer on the chain down to it is a step of the
  one above.
- Never on a result. rustc's reason holds here too.

The rules decide it, since tokens are erased before the backend. The walk
of copies writes the mark on the binder, beside its layout, as
`binder: (layout, Access { dereferenceable, readonly, no_alias })`.
The backend writes the attributes through `Facts::text`, which
`--no-attributes` turns off. A binder that fails gets no mark, and the
program means the same.

Cost: one walk of each token's chain in each copy, O(the uses of the
tokens), and O(the copies) rounds of the fixed point at worst, each over
the calls that hand a token. Where nothing reads a mark, it costs a few
bits on a binder and a few attributes in the text.

### The hole, to mend before it is built

The rule above follows the flow of the one access held at `p` from its
entry. That is not enough, for two reasons.

- **A token joined into the flow brings its own past.** Take
  `a: Access(p, part = 1/2)` and `c: Access(q, part = 1/2)`, with `q` a
  cell of `p`'s array. The body reads through `q`, joins `c` with `a`'s
  piece, then writes through a step of `p`. The flow of `a` reaches a
  token whose earlier accesses were at `q`, a pointer not based on `p`,
  and the rule never looked at them.
- **A step of `p` can reach cells no access at `p` covers.** A `retype`
  or a cast to a larger type, or an offset, is based on `p` and reaches
  cells whose token another binder gave.

So the mended rule is stated over two sets: every access the call makes
through a step of `p`, callees included; and, for each, the whole
component of tokens it uses: everything joined into it, everything made
from it, back to each beginning. Each beginning must be a binder of the
copy, and each end the result, or the mark drops. A callee's result, a
thread's join and a token given away each drop it, and so does a token
handed to a declared C function, which the rules cannot follow. The
cost of that last one on the table is to be measured when it is built.

What must be argued, against LangRef's sentence on `noalias`: every
location reached through a pointer based on `p` and written during the
call is reached only through pointers based on `p`. For each case that
must get no mark (a join with another binder's token, a step that
reaches past the access, a callee's result, a thread's join, a token
given away, a C call), a program and a test that reads the mark of the
copies (`dump copies`). The text needs nothing for it (3).

**`separate_storage`** (an assume bundle: no pointer based on one may
alias one based on the other) needs two *allocations* apart. The rules
know that only of locals, statics and read-only data (`memory.md`,
Addresses). They prove *cells* apart, which two cells of one allocation
also are. So it is not written.

## 2. What a proof in scope tells LLVM: built

### The rule

`compilation.md`, Values: a proof in scope at a point holds there
whenever that point runs, of the values it names that run, and the
compilation may assume it there; not off its path, not of a value that
does not run, and not of a symbol's parameters. The walk of copies
states it as a statement of the copies, `Node::Assume { fact, values }`
(`luminus_copies`), which runs nothing, at the point the proof comes
into scope; the backend lowers it to a comparison and `llvm.assume`.

### What the rules write (`luminus_rules`, `copies/facts.rs`)

A proposition is read by the one reader of the arithmetic (`relation`,
`read_fact`), as Decided arithmetic reads a hypothesis. A fact is kept
where each number it names is a value that runs: `natural(x)` of a
binder in a slot of the code in work, or of a field in the program of
one (`operand`, a path of fields; `natural_read` in
`luminus_rules_conversion`, `equation.rs`). The shapes, `luminus_copies::Fact`:

| The proposition, read | Fact | LLVM |
|---|---|---|
| `a·x + b >= 0`, `a > 0` | `AtLeast(m)` | `icmp ule m, x` |
| `a·x + b >= 0`, `a < 0` | `AtMost(m)` | `icmp ule x, m` |
| `a·x + b != 0` | `Not(m)` | `icmp ne x, m` |
| `x - y >= 0`, one width | `NoMoreThan` of `y, x` | `icmp ule y, x` |
| `x - y - 1 >= 0`, one width | `Below` of `y, x` | `icmp ult y, x` |
| `x - y != 0`, or `Not(x == y)` of a fixed type | `Differ` | `icmp ne x, y` |
| `x == power_of_two(_)`, read by the role as the call stands | `PowerOfTwo` | `ctpop(x) == 1` |

A number past the width of its value is no fact: one that always holds
says nothing, and one that never holds stands on a path that does not
run. A strict fact is of the rationals, and is not read.

Where:

- the entry of a copy: each binder not in the program, of its type;
- the entry of a function written in a body, a join point's among them:
  likewise, where its binders are variables of the type it stands at;
- a binding in a sequence not in the program, at its point;
- a value in a slot opened, of each field not in the program, where the
  opened value is a binder: `buckets`' `(size, some = some) = width`
  states that `width.0` is a power of two, at least 1 and at most 2,048;
- a label, of each parameter not in the program, after the label.

Not stated:

- at the entry of a symbol: every root is declared and every symbol
  known before any copy is walked (`build.rs`);
- of a slot of another code: a function written in a body that is code
  of its own (lifted, not a join point's) reads its own slots alone
  (`Writing::reads`);
- of a value that is no proof (`is_proposition`);
- at an open of a value computed, as a call's result: its fields are no
  binder a fact names, and reading their types made the arithmetic
  compute the call (`examples/lanes.lus`, the open of `splat` at known
  arguments, passed the budget of steps).

### What the backend writes (`luminus_backend`, `lower/facts.rs`)

The comparison and `Operation::Assume`, which the emitter writes as
`call void @llvm.assume(i1 ...)` and `--no-attributes` turns off. An
assumption that names a parameter of a loop or of a label, or a field of
one, is not written: LLVM reads that use of a value the loop carries as
a use outside a reduction, and refuses to vectorize the loop ("value
that could not be identified as reduction is used outside the loop").
Written, the invariant of `scan`'s count (`found <= i`) took it from
2,213,914,626 instructions to 6,316,976,810, and `sieve`'s from
1,941,460,424 to 3,458,545,546.

### Measured

Each row of `bench/table.md`, instructions retired, with every fact,
with every fact but the assumptions, and with none (`--no-attributes`):

| Program | Every fact | No assumption | No fact | C |
|---|---:|---:|---:|---:|
| `found` | 399,029,760 | 399,017,741 | 398,931,176 | 409,082,024 |
| `address` | 100,943,849 | 101,140,490 | 100,959,825 | 100,703,367 |
| `relaxed` | 51,320,331 | 51,137,639 | 51,161,668 | 51,058,815 |
| `scan` | 2,214,183,039 | 2,213,914,626 | 2,213,920,827 | 2,214,104,051 |
| `search` | 1,402,520,069 | 1,402,699,176 | 1,402,606,718 | 1,402,590,830 |
| `first` | 2,476,383,252 | 2,476,565,781 | 2,476,599,833 | 2,477,447,407 |
| `kinds` | 798,281,746 | 798,075,596 | 1,191,767,225 | 1,060,553,356 |
| `crc` | 1,277,961,984 | 1,277,556,385 | 1,277,548,911 | 1,277,720,856 |
| `sieve` | 1,940,986,400 | 1,941,627,894 | 1,941,336,198 | 1,943,401,270 |
| `sort` | 2,998,132,772 | 2,997,866,541 | 2,991,364,582 | 2,991,436,796 |
| `windows` | 462,640,861 | 462,572,597 | 593,653,935 | 593,611,875 |
| `buckets` | 1,061,875,186 | 1,191,928,148 | 1,192,684,352 | 1,061,697,301 |
| `trees` | 3,887,722,296 | 3,887,031,181 | 3,887,131,086 | 3,923,963,166 |
| `chain` | 5,135,082,060 | 5,135,406,368 | 5,134,832,552 | 5,119,849,280 |

The assumptions change `buckets` alone: the remainder by a width is a
mask, as C writes it. No row is worse with them past the noise of the
measure, about 0.05%.

### Designed, not built

- **Signed numbers.** `integer(x)` of a signed fixed integer reads its
  number as `natural` does; the facts take `natural` alone.
- **An alignment**, `Aligned(T, at)` of a pointer that runs, as the
  bundle `align`.
- **A range** as the bundle `range`, in place of two comparisons.
- **What a declared function gives**, assumed as its type says
  (`compilation.md`, Values): the facts of its result's fields at the
  call.
- **A value a sequence binds**, as `x = f(y)`: its value is a call, not
  a binder, so no fact names it. Naming it needs the slot of each value
  bound, kept by the walk beside its place.
- **The fields of a binder at entry**: they are stated where the binder
  is opened, not at the entry.

## 3. What the text says

- `noalias` needs no rule of the text: the rules' walk of copies decides
  it from the record of the count, once, in the rules (`code_form.md`
  says how the backend writes it).
- A proof in scope holds where its point runs, and the compilation may
  assume it there (`compilation.md`, Values).
- The shapes a target reads are the backend's table; `power_of_two` is
  read by its role (`library.md`, Roles).
- A reason for no fact, as `from_exposed` reaching a binder's cells, is
  the backend's, and needs no rule of the text.

## Sources

Read here:

- LangRef: `noalias`, `captures`, `nofree`, `dereferenceable`,
  `readonly`, `writable`, Pointer Aliasing Rules, Pointer Capture,
  `ptrtoint`, `ptrtoaddr`, `inttoptr`, `llvm.assume` and its operand
  bundles (`reference/repos/llvm-clang/llvm/docs/LangRef.md`).
- LLVM: `isIdentifiedFunctionLocal`, `isEscapeSource` and
  `isNoAliasCall` (`llvm/lib/Analysis/AliasAnalysis.cpp`), and the
  `aliasCheck` of identified objects and escape sources
  (`llvm/lib/Analysis/BasicAliasAnalysis.cpp`), from the clone widened
  to `llvm/lib/Analysis` for this round.
- rustc: `arg_attrs_for_rust_scalar` (`rustc_ty_utils/src/abi.rs`),
  `pointee_info_at` (`rustc_middle/src/ty/layout.rs`), and the
  `dereferenceable` and `nofree` note in `rustc_codegen_llvm/src/abi.rs`.
- Rust's Exposed Provenance and `with_exposed_provenance_mut`
  (`library/core/src/ptr/mod.rs`, fetched into `rustc-extracts`).
- This repository: `language/memory.md` (Addresses, `Access`, Parts, The
  number of an address), `language/compilation.md` (Layout, Values),
  `language/proofs.md` (Decided arithmetic), `library/atomic.lus`
  (`store`), `bench/buckets.lus`, and `code_form.md` and `design.md`.

Recalled, not read here: rustc turned `noalias` for `&mut` off and on
again over LLVM miscompilations (`design.md`, 4, from a search).
