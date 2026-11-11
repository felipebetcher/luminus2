# System library

The library is in `library/`, under the root `std`. The names the checker knows
([Literals](values.md#literals)) and the instructions of the backend's table
([Compilation](compilation.md)) are definitions of its files under the root
`std`. A file of a program with the same name, `app.memory`, is not the
library, and its `external`s are C symbols. `std.prelude` and
`std.fixed_integers` are in scope in every file. What each definition of the
library is and how a program uses it is in its file.

**The target.** A run checks and builds for one target, `arm64-apple` or
`x86_64-linux`, given by `--target` to `luminus check` and `luminus build`, and this
machine otherwise; `luminus run` builds for this machine. The compiler writes the
module `std.target` for it, and a `target.lus` under `std` is not read:

```lus
public Target = free type { public Arm64Apple, public X86_64Linux };

public target: Target = .Arm64Apple;   // or .X86_64Linux
```

What differs between targets is a `match` on `target`, of which only the branch
of the target is code ([Compilation](compilation.md)). A type that differs is a
function of a `Target`, and a body that builds a value of it matches on
`target` with that function at `target` as the expected type, so each branch is
checked at the type of its own machine ([`match`](syntax.md#match)).

**Files.** The language rests on these files:

| File | Section |
|---|---|
| `prelude.lus` | [Rules](theory.md#rules), [Cells and paths](memory.md), [Equal types](proofs.md#equal-types), [The search for tokens](tokens.md#the-search-for-tokens), [Traits and instances](tokens.md#traits-and-instances) |
| `fixed_integers.lus`, `floats.lus`, `rounding.lus` | [Literals](values.md#literals) |
| `simd.lus`, `memory.lus`, `bytes.lus` | [Cells and paths](memory.md), [`Valid`](proofs.md#valid), [The search for tokens](tokens.md#the-search-for-tokens), [The stack](#the-stack) |
| `effects.lus`, `device.lus` | [`main`](#main), [The trace](#the-trace) |
| `threads.lus` | [Compilation](compilation.md) |
| `orders.lus`, `decidable_orders.lus`, `stream.lus` | [Traits and instances](tokens.md#traits-and-instances) |
| `invariant.lus`, `trade.lus` | [Invariants](concurrency.md#invariants), [The kept part](concurrency.md#the-kept-part) |
| `logical.lus`, `prophecy.lus` | [`Splits`](proofs.md#splits), [`Objective`](proofs.md#objective) |
| `atomic.lus` | [Atomics](concurrency.md#atomics) |
| `classical.lus`, which no other file of the library imports | [The classical module](proofs.md#the-classical-module) |

The other files of the library are programs over these.

## `main`

`main` is that of the root module, the file named on the command line
([Compilation](compilation.md)). It has one of three types (LUS6005):

```
main = function (effects: Effects(.Nil)) -> (effects: Effects(_)) { ... };
main = function (effects: Effects(.Nil)) -> Exited { ... };
main = function (effects: Effects(.Nil)) -> Result((effects: Effects(_)), Exited) { ... };
```

A root module built with no `main` is LUS6005 too, at the start of the file.
A call of `main`, a `self` inside it, and its name as a value in code that
runs are LUS2041: a second run would get a second `Mask` of the first thread
and a second access to each cell of static memory.

Beside its `Effects`, the checker puts four kinds of token in scope in `main`
from its first statement, with no name:

- the access to each cell of static memory
  ([Definitions](syntax.md#definitions)), whole, with the content the cell
  starts with: `memory.static(T = u64, value = 0)` gives `Access(counter, 0)`;
- the whole `Device` of each declared value of type `Pointer(T)`, made with the
  constructor of `device.lus`. No `Access` is at a declared value;
- `Mask(invariant.first, .Top)` ([Invariants](concurrency.md#invariants));
- the `Blocking` of the first thread.

At its `}` these may be left: any token at an address inside a cell of static
memory, the `Device`s, the `Mask` at `.Top` and the `Blocking`. A cell of
static memory holds there `.Uninitialized` or a content of class `free`
(LUS4006); a content not known to be `.Uninitialized` counts as full. Any other
token left there is LUS4001.

## The trace

The index of an `Effects` of `effects.lus` is its trace. A function with
effects takes `done: List(Event) = _, effects: Effects(done) = _` and gives
`effects: Effects(append(_, done)) = _`. The `_` is a field of the result with
no name ([Application](syntax.md#application)), what the body did, which the
checker finds at each exit; a caller learns only that its trace came back with
something in front. A function whose caller needs its events writes them, `->
(effects: Effects(.Prepend(.Put("b"), .Prepend(.Put("a"), done))))`, and
conversion checks them.

Where a result, an invariant of a loop or an exit of a loop asks
`Effects(append(did, done))` with `did` not written, and the `Effects` in scope
is `Effects(held)`, `did` is what `held` has
in front of `done`: each `.Prepend` is taken off in turn; an `append` whose
front is stuck, what a callee did, is one layer; a `match` stuck on its
scrutinee is a `match` in `did`; and on a path that gives an `Exited`, `did` is
the `match` with no branch on the `Exited` ([`match`](syntax.md#match)). The
checker proves `Equal(held, append(did, done))` with the lemmas
`append_with_empty_left_is_itself`, `prepend_same`, `append_prepend_front`,
`equal_tails_give_equal_appends`, `append_is_associative`, `symmetry` and
`transitivity` of the prelude, and casts the `Effects` along it
([Equal types](proofs.md#equal-types)). It never reduces `append` over a trace
the program holds (rule 6 of [Rules](theory.md#rules)). Nothing is inferred
across functions.

**In a loop.** A body that does an effect changes its `Effects`, the one token
a loop does not carry by opening the parts that differ
([`loop`](values.md#loop)). Where the invariants do not state it, the checker
does: `Effects(append(did, entry))`, with
`entry` the trace at the entry and `did` an erased invariant with no name,
found at every call as above ([`loop`](values.md#loop)). At the entry `did` is
`.Nil`. After the loop the trace is `append(did, entry)`, with `did` what the
turns did up to the exit taken, an erased value with no name, as after a
`match`. A function whose result asks `Effects(append(_, done))` finds `did` in
front of `done` across the loop as across any statement.

Where a statement ends, each index of a token it made that is built over the
index before, `.Prepend(e, done)` of a trace or `with_last(items, item)` of
an `ArrayList`, is bound to an erased local with no name, which every later
term writes in its place. Every reader reads the local as the index it
stands for.

## The stack

A call of `alloca` of `memory.lus` in code that runs is the cell of a local
with an address ([Cells and paths](memory.md)) of type
`Array(T, natural(count))`, bound in front of its statement
([Blocks](syntax.md#blocks)), whose scope is the rest of the block. It has no
`Allocation`, and ends at the `}` of the block, or at the end of each turn in a
loop body, as the cell of a local does (LUS4019, LUS4006). The block restores
the stack pointer at its `}`, so the frame does not grow from turn to turn
([Compilation](compilation.md)).
