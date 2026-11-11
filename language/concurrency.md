# Concurrency

The tokens of invariants, ghost state and atomics are declared in
`invariant.lus`, `logical.lus`, `prophecy.lus`, `trade.lus` and `atomic.lus`.
This file states what the checker and the backend do with them.

## Invariants

The content `P` of `Invariant(name, P, kind, level)` is at the lowest level of
[Universes](theory.md#universes): a content that holds a type, at any depth,
is LUS2006. What `create` owes of the level, `NaturalLess(depth(P(name)),
level)`, is decided by [Depth](proofs.md#depth).

**An atomic invariant.** While the `Opened` of an `.Atomic` or a `.Sequential`
invariant, or of a kind not known, is held, nothing runs but one atomic
instruction ([Atomics](#atomics)), `prophecy.resolve`, what is no instruction,
and steps that touch no memory and no token. What is no instruction is calls
of tracked and erased functions, constructors, statements on erased or tracked
values, a binding with a pattern that one constructor fits, a list literal, and
the address of a local or of a field. A step that touches no memory and no
token is a machine operation on values, `old + 1`, and a `match` on a value in
the program: it commutes with the open and the close, which emit no code, so
the machine code is that of the step written outside. Any other call that
runs, a loop, a read or a write of a cell, and the frame of a local cell are
LUS4024, which names the statement and where the `Opened` held there was
given. The rule holds from the call that gives the `Opened` to the call that
takes it, at each statement.

One count of atomic instructions covers every such `Opened` held, nested ones
included. Only tracked functions pass one on: a call that runs and takes or
gives one, and the declaration of such a function, are LUS4024.

**A sequential invariant.** While the `Opened` of a `.Sequential(cells)`
invariant is held, its one instruction is `sequential_load`,
`sequential_store`, `sequential_compare_exchange` or
`sequential_read_modify_write` at an `at` that is one of `cells` by reduction,
and of each such `Opened` held. Any other instruction on memory there is
LUS4029. A kind
that is not written `.Sequential(cells)` follows the rule of `.Atomic`. The
`Opened` of a `.Local` invariant asks nothing of what runs.

**Masks.** `Mask`, `Opened` and `Blocking` are of the thread that holds them,
and are never stored: no field of a `type`, state given to `spawn`, content of
an invariant or kept part of a `Trade` has a type that mentions one (LUS4025).
A type mentions one where the walk of [Depth](proofs.md#depth) meets one,
except inside a function type, the `Give` and `Get` of a `Trade`, and a type of
class `ghost`; a `match` that does not reduce is read branch by branch.
`NoMask(S)` of the prelude is that judgment as a goal form, decided by looking,
as `Splits` and `Objective` are ([`Splits`](proofs.md#splits) and
[`Objective`](proofs.md#objective)); on a type variable, a fact `NoMask(X)` in
scope answers it.

## The kept part

`make` of `trade.lus` and `create` of `invariant.lus` take a lambda, `step` and
`fill`, for a tracked function type, and a kept part `kept: Kept` that the
lambda is handed. The kept part is found, and built field by field where `Kept`
is a tuple type ([The search for tokens](tokens.md#the-search-for-tokens)). A
call may leave `Kept` out: it is then the tuple of the tokens of the scope
around the call that the body of the lambda uses, in the order the body first
uses them. The lambda captures no token.

## Atomics

**Facts of a thread.** A view is a set of writes. What a thread has seen is a
view that only grows, and a token that is not objective
([`Objective`](proofs.md#objective)) is true of what its thread has seen. `In`,
`Acquires` and `Releases` of `atomic.lus` are facts of a thread. Each fact of a
thread is monotone in its views, and a fact of a thread that an `external` adds
must be too; none is a proposition (rule 4 of [Rules](theory.md#rules)).

**Orders.** An instruction of `atomic.lus` takes its memory order as a key
([Constants and keys](values.md#constants-and-keys)). It admits these:

| Instruction | Its orders |
|---|---|
| `load`, `rise_load` | `.Relaxed`, `.Acquire`, `.Sequential` |
| `store` | `.Relaxed`, `.Release`, `.Sequential` |
| `rise_store` | `.Release`, `.Sequential` |
| `compare_exchange` | `success`: any order; `failure`: `.Relaxed`, `.Acquire`, `.Sequential` |
| `read_modify_write` | any order |
| `fence` | `.Acquire`, `.Release`, `.Sequential` |

Another order is LUS4026.

## References

- Jung et al., *Iris from the Ground Up: A Modular Foundation for Higher-Order
  Concurrent Separation Logic*, JFP 2018. [Invariants](#invariants).
- PulseCore and VerusBelt. [Invariants](#invariants).
- Dang, Jourdan, Kaiser and Dreyer, *RustBelt Meets Relaxed Memory*, POPL
  2020; gpfsl; Compass. [Atomics](#atomics).
