# The facts of accesses and of proofs (B.15)

A design, nothing built. Part 1 is when the backend may write `noalias`,
`readonly` and `dereferenceable` on a `Pointer` binder. Part 2 is what a
proof in scope may tell LLVM, as one rule. Part 3 is what the text would
have to say, as questions for the owner. The facts written today are in
`code_form.md`, section 3, The facts.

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

**`separate_storage`** (an assume bundle: no pointer based on one may
alias one based on the other) needs two *allocations* apart. The rules
know that only of locals, statics and read-only data (`memory.md`,
Addresses). They prove *cells* apart, which two cells of one allocation
also are. So it is not written.

## 2. What a proof in scope may tell LLVM

### One rule

A proof is a value of a proposition. Where a proof is in scope, its
proposition holds of the values it names, on every path that reaches
that point. The rule: **at the point where a proof comes into scope, the
backend may state its proposition about the values that run, in a shape
the target reads.** Nothing about which proposition it is: `buckets`'
power of two, a bound `i < n`, an alignment and a range are each one
case.

Where a proof comes into scope:

- a binder of the copy: the entry block;
- a binder of a loop: the head of each turn, since every jump there
  gives one;
- a binding in a sequence, or a field of a pattern of an arm: that point
  in that block;
- a field of a value in scope whose declared type holds a proof about
  another field: wherever the value's leaves are in hand. A `Width` of
  `buckets` is `(size, k, power: size == power_of_two(k), ...)`, so
  `power` is a proof about `size` wherever a `Width` is held.

The shapes the target reads, each from what Decided arithmetic reads the
proposition to (`proofs.md`, Decided arithmetic):

| The proposition, read by the arithmetic | LLVM |
|---|---|
| a comparison of the number of one value that runs with a closed number | `llvm.assume(i1 true) ["range"(...)]`, or `icmp` and `llvm.assume` |
| a comparison of two values that run | `icmp`, `llvm.assume` |
| a value equals the role `power_of_two` of some term, ghost or not | `ctpop(x) == 1`, `llvm.assume` |
| `Aligned(T, at)` of a pointer that runs | `llvm.assume(i1 true) ["align"(ptr, n)]` |

The arithmetic already reads the facts of a field's niche this way
(`compilation.md`, Layout). This rule is the same reading at every proof,
not only at the facts of a type's fields.

### Which the copies keep, and where the rules write them

Today the copies keep no fact but the niche range of a layout's scalar.
The rule would add one node, `Fact { shape, values }`, that runs
nothing. The walk of copies writes it at the binding of a proof that
matches a shape, and its values are the slots of the values that run.
The backend writes one `llvm.assume` there. A proof that matches no
shape leaves nothing.

### What a fact costs where nothing reads it

- In the copies: one node and its operands for each proof that matches.
- In LLVM: the call is one instruction of no code. LangRef warns: "the
  optimizer might limit the transformations performed on values used by
  the `llvm.assume` intrinsic", and asks not to state "basic
  mathematical invariants that the optimizer can otherwise deduce or
  facts that are of little use to the optimizer".

So a fact is not written where something else already says it. That
means the niche of the value's own layout (`range` on a parameter and on
a load), the `nuw`/`nsw` of the row that made it, and a comparison the
same block's branch just tested. That last case is the common one: the
proof of `.Yes = k < count` comes from the `icmp` the switch reads, and
LLVM knows it on that edge already. A proof whose only source is a
comparison in the same function adds nothing, so only proofs that cross
a boundary are worth stating: a binder, a field of a value given, and a
loop's invariant.

### What is unsound to state

- **A fact of a ghost value.** It has no value at run time, and the
  stated fact names only values that run. A ghost term may stand only
  where the shape holds for every value of it. `size == power_of_two(k)`
  with `k` ghost states `ctpop(size) == 1`, true whatever `k` is. `i <
  length(items)` with `items` ghost states nothing.
- **A fact that holds on one path only.** It is stated at the point the
  proof comes into scope and never moved. A proof made in one arm is not
  in scope at the join, so it is not stated there. The backend must not
  hoist an assume above the branch that made its proof, and LLVM does
  not.
- **A fact of a value that the erasure changes.** `natural(x)` of a
  fixed integer is its number, and `integer(x)` its signed number. A
  fact read through any other view is stated only if the view is one the
  lowering writes as that number.
- **A fact of the content of a cell** (`cells` of an access) is of a
  ghost value. It reaches a loaded value only through `same:
  .Initialized(got) == content`, which is itself a proof in scope at the
  read, and so is a case of the rule.
- **A fact on a binder of a function value's entry.** Its C caller
  proves nothing. The entry gives no fact. The function it calls does,
  as any copy.

## 3. What the text would have to say

1. **Is a token's flow the rules' to read for the backend?** `noalias`
   needs to know through which pointer each access reaches the cells.
   The text knows only which token it uses, and equal pointers are
   interchangeable to the rules. For the backend, the text would say, in
   `compilation.md`, Values: "A `Pointer` binder whose access the call
   holds from entry to every exit, and under which every access during
   the call is at a step of the binder, is reached during the call only
   through it." Or the text leaves the decision to this backend, which
   reads the rules' record of where each token goes. Which does the
   owner want? Facts change no meaning, but a fact the rules state
   wrongly is a wrong program.
2. **Do facts of proofs hold at run time, as a rule?** The text would
   say: "A proof in scope at a point holds there whenever that point
   runs, of the values it names that run, and the compilation may assume
   it there." Today the text guarantees this only of a field's niche.
   Is that general statement what the owner wants, or does the text keep
   a list of shapes?
3. **May `compilation.md` name a role as a shape of fact?** The power of
   two is read by the role `power_of_two` (`library.md`, Roles), as
   `Pointer` and `Access` are named. The alternative is a fact the
   arithmetic reads, which a power of two is not today.
4. **Is `from_exposed` a reason for no fact, or a mark the text names?**
   The design above drops `noalias` from the binder whose cells
   `from_exposed` reaches, which is all that soundness asks. The text
   might instead say: "a cell whose address is made again from a number
   during a call is reached otherwise". Then the design's reason is a
   rule a reader can cite.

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
