# Concurrency

The tokens of invariants, ghost state, waits and atomics are declared in
`invariant.lus`, `logical.lus`, `prophecy.lus`, `trade.lus`, `threads.lus` and
`atomic.lus`. This file states what the checker and the backend do with them.

## Invariants

The content `P` of `Invariant(name, P, kind, level)` is of the sort
`lowest tracked Type` ([Universes](theory.md#universes)), so a content that
holds a type, at any depth, is refused as Universes says. What `create` owes of the level,
`depth(P(name)) < level`, is decided by [Depth](proofs.md#depth).

**An atomic invariant.** While the `Opened` of an `.Atomic` or a `.Sequential`
invariant, or of a kind not known, is held, the thread runs only one
atomic instruction ([Atomics](#atomics)), the resolution of a prophecy, what is no
instruction, and steps that touch no memory and no token. What is no
instruction is calls of tracked and erased functions, constructors,
statements on erased or tracked values, a binding with a pattern that one
constructor fits, a list literal, and the address of a local or of a field. A
step that touches no memory and no token is a machine operation on values, a
call of a declared function written `#[operation_on_values]`
([Attributes](syntax.md#definitions)) as `old + 1` is, and a `match` on a value
in the program: it commutes with the open and the close, which emit no code,
so the machine code is that of the step written outside. The resolution of a
prophecy, `resolve` of `prophecy.lus`, emits no code and is not counted: the
region holds any number of them, each made with its one instruction where it
has one, as a prophecy is resolved around an atomic step. Any other call that
runs, a loop, a read or a write of a cell, and the frame of a local cell are
LUS4024, which names the statement and where the `Opened` held there was
given. A call of a function of the program that runs is such a call whatever
its body does: what it computes on values is computed before the open or
after the close. The rule holds from the call that gives the `Opened` to the
call that takes it, at each statement.

One count of atomic instructions covers every such `Opened` held, nested ones
included. Only tracked functions pass one on: a call that runs and takes or
gives one, and the declaration of such a function, are LUS4024.

**A sequential invariant.** While the `Opened` of a `.Sequential(cells)`
invariant is held, its one instruction is a sequential load, store, compare
and exchange, or read, modify and write ([Atomics](#atomics)) at an `at` that
is one of `cells` by reduction, and of each such `Opened` held. Any other
instruction on memory there is LUS4029. The kind and the place are asked of
the one instruction the count admits: a second instruction, of any kind and
at any cell, is LUS4024 by the count. A kind that is not written
`.Sequential(cells)` follows the rule of `.Atomic`. The `Opened` of a `.Local`
invariant asks nothing of what runs.

**Masks.** The values of a declared former of class `tracked` are **of
their thread** unless it has an instance of `NoMask`, as `Mask`, `Opened`,
`Blocking`, `Effects`, `Frame` and `Obligations` have none
([What a type is made of](theory.md#what-a-type-is-made-of)). A type
**mentions** such a former where the walk of a type meets one, but not inside
a function type or an argument its former's polarity reads as one, an
argument the walk does not enter, a field held at `ghost`, or a type of class
`ghost`. A type variable mentions none: a `type` over one is read through at
its arguments where `NoMask` is asked of it, as Rust asks `Send` where a value
crosses and not where a type is declared. A type that mentions one is never:

- a field of a `type`;
- the state given to `spawn`;
- the content of an invariant;
- the kept part of a `Trade`.

Each is LUS4025. `NoMask(S)` of the prelude is that property as a goal,
decided by the walk; on a type variable, a fact `NoMask(X)` in scope answers
it.

The kept part of `make` of `trade.lus` and of `create` of `invariant.lus` is the
environment of the lambda each is given ([Functions](syntax.md#functions),
Lambdas):

```
deal = trade.make(Give = A, Get = B, step = function () { swap() });
```

Here the kept part is the tuple of the tokens of the scope that the body of
the lambda uses: the `K` that `swap` takes.

## Waits

A thread that waits on another agent waits on a **signal**, and the checker
proves that every wait outside `unbounded` code returns.

**Obligations.** Each thread holds one token `Obligations(thread, owed)`.
`owed` is the finite list of the signals the thread has to set. It is of its
thread ([Masks](#invariants)).

- `spawn` alone splits it. The child gets
  `Obligations(child, .Prepend(end, given))`, and gives back
  `Obligations(child, [end])`, with `end` the signal its end sets, of the
  level `spawn` is given, which the child is told.
- `make_signal(level)` adds a signal to `owed`, in front. `set_signal`
  removes one, wherever it stands: the call says what stands in front of
  it, as no function finds a signal in a list by comparing, and the rest of
  `owed` keeps its order. So a thread sets the signals it owes in any order.

**Levels.** A signal has a level. A level is a pair of naturals, in
lexicographic order: well founded, and with no largest.

**A wait.** A thread waits on another agent only on a signal whose level is
below every level it owes: `Below(level, owed)`, a hole of
[Decided arithmetic](proofs.md#decided-arithmetic). A lock, a `join` and a
loop that spins are waits, and so is any form a program builds to wait for
another agent, as a bell one thread rings and another waits for: the
library has no bell.

**A turn that waits.** A call of a loop's name from the loop's own body
either makes the loop's measure go down ([How it ends](values.md#loop)), or
it **waits**: it spends an observation that a signal is unset
([An observation](#waits), below), where

- the observation was made since the loop's entry. One the loop was given
  at its entry counts for no turn;
- that signal is one of a finite set the loop names at its entry.

An observation is a read that found the signal unset when it was. The read
that decides to turn again may be another one, in another atomic step. Once
a signal is set no read observes it unset, so the waits on it stop.

A turn that waits may give the next turn any measure below the measure of
the call that entered the loop, compared in the one order of the cycle that
holds both ([How it ends](values.md#loop), 2). So every turn, the one after a
wait included, stays below the bound the entry itself had to meet. A loop
whose body calls no member of the cycle of the definition around it is alone
in its cycle, and a turn that waits may give it any measure. A call of an
outer loop's name from an inner loop is a call of the cycle, and goes down.

**An observation.** That a signal is not set is a token, its `Unset` of
`threads.lus`: `make_signal` gives it and `set_signal` takes it. Where a
thread waits on a signal another thread owes, the content of an invariant
holds it while a cell says the signal is not set. `observe` reads it and
gives an `Observed(signal)`, a token for one wait. An observation stands in
an atomic step, after the step's one instruction, once for it
([An atomic invariant](#invariants)): the read and what the content says of
the signal are then one step. Anywhere else, in a tracked function too,
which runs no instruction, it is LUS4031. A turn that waits spends one, and
is a wait ([A wait](#waits)).

**The library's lock.** `lock` of `mutex.lus` is a ticket lock (Mellor-Crummey
and Scott): a thread takes the next ticket and waits until the ticket served
is its own, and `unlock` serves the next. The thread that takes ticket `t`
makes a signal of the level `.(level, t)`, `level` that of the mutex, and owes
it until it unlocks, which sets it where it stands in what the thread owes
([Obligations](#waits)): a thread that holds two mutexes unlocks them in any
order. Its loop names the signal of ticket `t - 1`, below its own, and each
turn that does not take the mutex observes that signal unset and waits. So
`lock` asks that every level the thread owes is above `level` in its first,
`Clear`, a hole of
[Decided arithmetic](proofs.md#decided-arithmetic): a thread that owes one at
`level` or below does not lock. A thread that holds the mutex owes the signal
of its ticket, so its second `lock` of the same mutex, which would wait on
its own ticket, is refused so too. A thread that ends holding the mutex owes
more than its end, which is all it may owe where it ends
([Obligations](#waits)). The word of the
mutex is a sequential cell ([Atomics](#atomics)): a load of it reads its last
write, so a turn that does not take the mutex reads a ticket served before
its own, and the step observes the signal of the ticket before its own while
it is unset. `try_lock` does not wait.

A loop whose every turn does one or the other ends under a fair scheduler
([What is guaranteed](README.md#what-is-guaranteed)). Without the bound on the
turn after a wait it need not: a definition that waits, raises its loop's
measure above the call that entered it, and calls itself again runs forever
in a fair run. What `unbounded` code asks of what a thread owes is
[Termination](syntax.md#termination).

## Atomics

**Facts of a thread.** A view is a set of writes. What a thread has seen is a
view that only grows, and a token that is not objective
([`Objective`](proofs.md#objective)) is true of what its thread has seen. `In`,
`Acquires` and `Releases` of `atomic.lus` are facts of a thread. Each fact of a
thread is monotone in its views, and none is a proposition (rule 4 of
[Rules](theory.md#rules)). That a fact of a thread an `external` adds is
monotone is an assumption of the library, proved in `model/` beside that
`external`.

**Orders.** An instruction of `atomic.lus` takes its memory order as a key
([Constants and keys](values.md#constants-and-keys)), and a proposition of
`atomic.lus` that the key admits that order, which computes on the key. A call
at an order its instruction does not admit fails that hole: the proposition
computes to `Empty` at that key, a goal of
[Decided arithmetic](proofs.md#decided-arithmetic), whose counterexample is the
error, and which says the call and its order asked it. Which orders each
instruction admits is in `atomic.lus`.

## References

- Jung et al., *Iris from the Ground Up: A Modular Foundation for Higher-Order
  Concurrent Separation Logic*, JFP 2018. [Invariants](#invariants).
- Jung et al., *The Future is Ours: Prophecy Variables in Separation Logic*,
  POPL 2020. [Invariants](#invariants).
- PulseCore and VerusBelt. [Invariants](#invariants).
- Reinhard and Jacobs, *Ghost Signals: Verifying Termination of Busy
  Waiting*, CAV 2021. [Waits](#waits).
- Mellor-Crummey and Scott, *Algorithms for Scalable Synchronization on
  Shared-Memory Multiprocessors*, TOCS 1991, the ticket lock. The library's
  lock.
- D'Osualdo, Sutherland, Farzan and Gardner, *TaDA Live: Compositional
  Reasoning for Termination of Fine-grained Concurrent Programs*, TOPLAS
  2021: a lock that queues ends under a fair scheduler and holders that
  unlock, and a spin lock only under a bound on how often others take it.
  The library's lock.
- Fasse and Jacobs, `examples/busywaiting/clhlock/clhlock_as_ticketlock.c`
  of VeriFast, 2023: each waiter waits on the one before it. The library's
  lock.
- Dang, Jourdan, Kaiser and Dreyer, *RustBelt Meets Relaxed Memory*, POPL
  2020; gpfsl; Compass. [Atomics](#atomics).
