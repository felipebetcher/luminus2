# System library

The library is in `library/`, under the root `std`. The names the checker knows
([Literals](values.md#literals)) and the instructions of the backend's table
([Compilation](compilation.md)) are definitions of its files under the root
`std`. A file of a program with the same name, `app.memory`, is not the
library, and its `external`s are C symbols. `std.prelude` and
`std.fixed_integers` are in scope in every file.

**The target.** A run checks and builds for one target, `arm64-apple` or
`x86_64-linux`, given by `--target` to `lus check` and `lus build`, and this
machine otherwise; `lus run` builds for this machine. The compiler writes the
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

**Files.** Each file states its definitions. The language rests on these:

| File | Section |
|---|---|
| `prelude.lus` | [Rules](theory.md#rules), [Cells and paths](memory.md), [Equal types](proofs.md#equal-types), [The search for tokens](tokens.md#the-search-for-tokens), [Traits and instances](tokens.md#traits-and-instances) |
| `fixed_integers.lus`, `floats.lus`, `rounding.lus` | [Literals](values.md#literals) |
| `simd.lus`, `memory.lus`, `bytes.lus` | [Cells and paths](memory.md), [`Valid`](proofs.md#valid), [The search for tokens](tokens.md#the-search-for-tokens) |
| `effects.lus`, `system.lus`, `threads.lus`, `device.lus` | [The tokens of the library](#the-tokens-of-the-library) |
| `orders.lus`, `decidable_orders.lus`, `stream.lus` | [Traits and instances](tokens.md#traits-and-instances) |
| `invariant.lus` | [Invariants](concurrency.md#invariants) |
| `logical.lus`, `prophecy.lus`, `trade.lus` | [Ghost state](concurrency.md#ghost-state) |
| `atomic.lus` | [Atomics](concurrency.md#atomics) |
| `classical.lus`, which no other file of the library imports | [The classical module](proofs.md#the-classical-module) |

The other files of the library are programs over these.

## The tokens of the library

A token is a value of class `tracked` ([Classes](theory.md#classes)). A call
does not write it: the checker finds it
([The search for tokens](tokens.md#the-search-for-tokens)). `Access` is in
[Cells and paths](memory.md), and the tokens of invariants, ghost state and
atomics are in [Invariants](concurrency.md#invariants) to
[Atomics](concurrency.md#atomics).

**`Host`.** `Host` of `effects.lus` is the right to do anything observable.
Its index is the **trace**: the events done so far, newest first. An
**effect** is a function that takes the `Host` at a trace and gives it back
with what it did in front, so the order of two effects is in their types.

```
public Event = ghost type {
    public Read(descriptor: i32, bytes: List(u8)),
    public Wrote(descriptor: i32, bytes: List(u8)),
    public Put(text: Text),
    public Spawned,
    public Joined(did: List(Self)),
};

public external Host: function (done: List(Event)) -> tracked Type;

public external puts: function (
    done: List(Event) = _,
    host: Host(done) = _,
    text: Pointer(Text),
    bytes: ghost Text = _,
    part: Part = _,
    read: Access(text, bytes, part = part) = _,
) -> (host: Host(.Prepend(.Put(bytes), done)), read);

public external fork_host: tracked function (done: List(Event) = _, host: Host(done) = _)
    -> (host: Host(.Prepend(.Spawned, done)), child: Host(.Nil));
public external join_host: tracked function (done: List(Event) = _, did: List(Event) = _, host: Host(done) = _, child: Host(did))
    -> (host: Host(.Prepend(.Joined(did), done)));

public Exited = tracked type { };
public external exit: function (done: List(Event) = _, host: Host(done) = _, status: u64) -> Exited;

public open_heap = tracked function (done: List(Event) = _, host: Host(done) = _) -> (host = _, heap: Heap) {
    (heap = .Heap)
};
public close_heap = tracked function (done: List(Event) = _, host: Host(done) = _, heap: Heap = _) -> (host = _) {
    .Heap = heap;
};
```

`Put` is a line that `puts` wrote, `Read` and `Wrote` the bytes a call moved
through a descriptor, `Spawned` the start of a thread and `Joined` its end,
with what it did. `puts(text = "hello");` finds the `Host`, and `done` from it;
the access to a string literal is its `Frozen`
([The search for tokens](tokens.md#the-search-for-tokens)).

`fork_host` gives a thread that starts a `Host` at `.Nil`, and `join_host`
takes it back at what the thread did. Every event of `did` happened between
the `.Spawned` and the `.Joined(did)` around it, and two `Host`s between
those points are not ordered. A child `Host` is a token, so the trace of a
child is never lost. `threads.spawn` and `threads.join` write the same two
events (below).

A body that holds two `Host`s sets one aside: `set_aside(host)` gives an
`Aside(done)`, `take_back` gives the `Host` back with what was done on it in
front, and `put_back` sets it aside again. `Aside`'s constructor is private
to `effects.lus`, so the search for a `Host` does not see the one inside
(LUS4020). The three are tracked functions.

**`main`.** `main` is that of the root module, the file named on the command
line ([Compilation](compilation.md)). It has one of three types (LUS6005):

```
main = function (host: Host(.Nil)) -> (host: Host(_)) { ... };
main = function (host: Host(.Nil)) -> Exited { ... };
main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) { ... };
```

A root module built with no `main` is LUS6005 too, at the start of the file.
A call of `main`, a `self` inside it, and its name as a value in code that
runs are LUS2041: a second run would get a second `Mask` of the first thread
and a second access to each cell of static memory.

Beside its `Host`, four kinds of token are in scope in `main` from its first
statement, with no name: the access to each cell of static memory, the `Device`
of each declared value, `Mask(invariant.first, .Top)`
([Invariants](concurrency.md#invariants)), and the `Blocking` of the first
thread. At its `}` these may be left: any token at an address inside a cell of
static memory, the `Device`s, the `Mask` at `.Top` and the `Blocking`. A cell
of static memory holds there `.Uninitialized` or a content of class `free`
(LUS4006); a content not known to be `.Uninitialized` counts as full. Any other
token left there is LUS4001.

**The trace of a function.** A function with effects takes
`done: List(Event) = _, host: Host(done) = _` and gives
`host: Host(append(_, done)) = _`. The `_` is a field of the result with no
name ([Application](syntax.md#application)), what the body did, which the
checker finds at each exit; a caller learns only that its trace came back with
something in front. A function whose caller needs its events writes them, `->
(host: Host(.Prepend(.Put("b"), .Prepend(.Put("a"), done))))`, and conversion
checks them.

Where a result or a state of a loop asks `Host(append(did, done))` with `did`
not written, and the `Host` in scope is `Host(held)`, `did` is what `held` has
in front of `done`: each `.Prepend` is taken off in turn; an `append` whose
front is stuck, what a callee did, is one layer; a `match` stuck on its
scrutinee is a `match` in `did`; and on a path that gives an `Exited`, `did` is
the `match` with no branch on the `Exited` ([`match`](syntax.md#match)). The
checker proves `Equal(held, append(did, done))` with the lemmas
`append_with_empty_left_is_itself`, `prepend_same`, `append_prepend_front`,
`equal_tails_give_equal_appends`, `append_is_associative`, `symmetry` and
`transitivity` of the prelude, and casts the `Host` along it
([Equal types](proofs.md#equal-types)). It never reduces `append` over a trace
the program holds (rule 6 of [Rules](theory.md#rules)). Nothing is inferred
across functions.

Where a statement ends, each index of a token it made that is built over the
index before, `.Prepend(e, done)` of a trace or `with_last(items, item)` of
an `ArrayList`, is bound to an erased local with no name, which every later
term writes in its place. Every reader reads the local as the index it
stands for.

**`Exited`.** `exit` ends the process and never returns. It takes the `Host` at
any trace and gives an `Exited`, which nothing else gives. A `match` on an
`Exited` is LUS2042. A function that may stop the program says so in its
result, `Result(T, Exited)`, or `Exited` when it never comes back, and its
caller passes the `.Error` up with a binding with exits
([Blocks](syntax.md#blocks)). A path that gives an `Exited` owes nothing more
([`match`](syntax.md#match)): a thread's `run` gives back neither its `Host`,
its `Mask` nor its `Blocking` there. `Result(T, Exited)` has the layout of `T`
([Compilation](compilation.md)).

**`Heap`.** `Heap` of `memory.lus` is the state of `malloc`
([Traits and instances](tokens.md#traits-and-instances)):

```
public external heap_instance: Name;
public Heap = tracked type (instance: Name = heap_instance) { public Heap };
```

`malloc` has one instance, `heap_instance`, the default of the index, so a
program writes no name. A `Heap` says nothing of memory, so its constructor
is exported. `open_heap` gives one for the `Host`, and `close_heap` takes it
back.

The `Heap` of the checker's memory
([Constants and keys](values.md#constants-and-keys)) comes from two functions
that the checker runs, and never reaches code that runs:

```
public checker_heap = function () -> constant Heap { .Heap };
public close_checker_heap = function (heap: Heap = _) -> constant Unit {
    .Heap = heap;
    .Unit
};
```

**`Allocation`.** The right to free is a token apart from the access:

```
public Region = ghost type { Malloc, Libc };
public heap: Region = .Malloc;
public libc: Region = .Libc;
public external Allocation: function (T: Type = _, at: Pointer(T), by: Region = heap, part: Part = 1) -> tracked Type;
```

`Allocation(at, by = by, part = part)` is the right to free the allocation
at `at`. `heap` is memory that `malloc` gave, which a `Heap` counts; `libc`
is memory that another function of C gave, which C's `free` takes back. An
`Allocation` has a part, as an access has, and only the whole one frees.

The five operations of `malloc`, the fields of `Allocator`
([Traits and instances](tokens.md#traits-and-instances)), are externals of
`memory.lus` over the `Heap`, with `move_array`:

```
public external allocate: function (T: linear Type, instance: Name = _, state: Heap(instance = instance) = _, fits: Unit = _)
    -> (state, made: Option((at: Pointer(T), access: Access(at, .Uninitialized), allocation: Allocation(at))));

public external allocate_array: function (T: linear Type, instance: Name = _, state: Heap(instance = instance) = _, count: u64, fits: Unit = _)
    -> (
        state,
        made: Option((
            at: Pointer(Array(T, count)),
            access: Access(at, [.Uninitialized; count]),
            allocation: Allocation(at),
        )),
    );

public external resize_array: function (
    T: linear Type = _,
    n: Natural = _,
    instance: Name = _,
    state: Heap(instance = instance) = _,
    at: Pointer(Array(T, n)),
    cells: ghost Array(T, n),
    count: u64,
    spare: drop(count, cells) == [.Uninitialized; truncated_difference(n, count)],
    access: Access(at, cells) = _,
    allocation: Allocation(at) = _,
    fits: Unit = _,
) -> (
    state,
    made: Result(
        (
            to: Pointer(Array(T, count)),
            access: Access(
                to,
                append(take(count, cells), [.Uninitialized; truncated_difference(count, n)]),
            ),
            allocation: Allocation(to),
        ),
        (access: Access(at, cells), allocation: Allocation(at)),
    ),
);

public external deallocate: function (
    T: linear Type = _,
    instance: Name = _,
    state: Heap(instance = instance) = _,
    at: Pointer(T),
    access: Access(at, .Uninitialized) = _,
    allocation: Allocation(at) = _,
) -> (state);

public external deallocate_array: function (
    T: linear Type = _,
    n: Natural = _,
    instance: Name = _,
    state: Heap(instance = instance) = _,
    at: Pointer(Array(T, n)),
    access: Access(at, [.Uninitialized; n]) = _,
    allocation: Allocation(at) = _,
) -> (state);

public external move_array: function (
    T: linear Type = _,
    n: Natural = _,
    count: u64,
    same: count == n = _,
    cells: ghost Array(T, n) = _,
    source: Pointer(Array(T, n)),
    target: Pointer(Array(T, n)),
    from: Access(source, cells) = _,
    to: Access(target, [.Uninitialized; n]) = _,
) -> (from: Access(source, [.Uninitialized; n]), to: Access(target, cells));
```

`allocate` is `malloc(size(T))` and `allocate_array` `malloc` of `count` times
`size(T)`, the product checked; `made` is `.None` for a null and for a size
that does not fit. `resize_array` is `realloc`, and gives the access and the
`Allocation` back as they were where it cannot. `move_array` is `memmove`.
`deallocate` asks the content `.Uninitialized`, and a content of class `free`
is forgotten where that is asked ([Cells and paths](memory.md)), so a cell that
holds a value used once is not freed (LUS4006). After it, a read through the
address and a second `deallocate` are LUS4018.

```
public external size_word: function (T: Type) -> (n: u64, same: n == size(T));
public external align_word: function (T: Type) -> (n: u64, same: n == align(T));
public external leak: tracked function (T: Type = _, at: Pointer(T), by: Region = _, part: Part = _, allocation: Allocation(at, by = by, part = part) = _);
public external deallocate_libc: function (
    T: linear Type = _,
    at: Pointer(T),
    access: Access(at, .Uninitialized) = _,
    allocation: Allocation(at, by = libc) = _,
);
```

`size_word` and `align_word` give `size(T)` and `align(T)` as words, a constant
of each instance ([Compilation](compilation.md)); for
`Array(T, natural(count))` the size is the count times `size_word(T)`, checked.
`memory.leak` gives up an `Allocation` of any region and part, so the
allocation is never freed: an `Allocation` is otherwise dropped only by an
error (LUS4001). Memory of `libc` is freed by `deallocate_libc`; its
`Allocation(at, by = libc)` does not answer a request for `Allocation(at)`. An
`external` that may give a null address declares `Option(Pointer(T))`
([Compilation](compilation.md)).

**The stack.** `alloca` is C99's variable-length array:

```
public external alloca: function (T: linear Type, count: u64)
    -> (at: Pointer(Array(T, count)), access: Access(at, .Uninitialized));
```

A call of it in code that runs is the cell of a local with an address
([Cells and paths](memory.md)) of type `Array(T, natural(count))`, bound in
front of its statement ([Blocks](syntax.md#blocks)), whose scope is the rest of
the block. It has no `Allocation`, and ends at the `}` of the block, or at the
end of each turn in a loop body, as the cell of a local does (LUS4019,
LUS4006). The block restores the stack pointer at its `}`, so the frame does
not grow from turn to turn ([Compilation](compilation.md)).

**Static memory.** The access to a cell of static memory
([Definitions](syntax.md#definitions)) starts in `main`, whole, with the
content the cell starts with: `memory.static(T = u64, value = 0)` gives
`Access(counter, 0)`. A function that uses the cell takes the access as any
other. A read or a write with no access to the cell in scope is LUS4018; two
cells of static memory are apart, and apart from the cell of a local
([Decided equality](proofs.md#decided-equality)). A constant has no access but
its `Frozen` ([Constants and keys](values.md#constants-and-keys)).

**Devices.** The right to use a register of the hardware is a `Device` of
`device.lus`, whose constructor is not exported:

```
public Device = tracked type (T: Type = _, at: Pointer(T), part: Part = 1) { Device };

public external read: function (T: free Type = _, at: Pointer(T), part: Part = _, device: Device(at, part = part) = _,
                           plain: Plain(T) = _)
    -> (got: T, device);

public external write: function (T: free Type = _, at: Pointer(T), part: Part = _, device: Device(at, part = part) = _, value: T)
    -> (device);
```

A `Device` has a part and no content: it says nothing of what the register
holds. It is objective ([`Objective`](proofs.md#objective)) and splits
([`Splits`](proofs.md#splits)). The checker moves it by six definitions of
`device.lus`, `split_device`, `join_device`, `cut_device`, `mend_device`,
`as_cell_device` and `as_array_device`, which are the moves of an access with
no content ([The search for tokens](tokens.md#the-search-for-tokens)).

A declared value of type `Pointer(T)`, `external UART0: Pointer(u64);`, is a
symbol ([Definitions](syntax.md#definitions)), and its whole `Device` is in
scope in `main`. No `Access` is at a declared value: `UART0.dereference` is
LUS4018. `read` and `write` are volatile ([Compilation](compilation.md)), and a
value read has no fact. `read` asks `Plain(T)` ([`Valid`](proofs.md#valid)),
since the hardware gives any bits: at another type it is LUS3005.

**`Blocking`.** `Blocking` of `effects.lus` is the right to wait on another
agent that may never act. A wait that the clock or the hardware ends does
not ask it.

```
public external Blocking: tracked Type;
```

There is one for each thread, and a function that takes none waits on
nobody. `join` and `finish` of `threads.lus`, `lock` of `mutex.lus`, and
each call of `system.lus` that may wait on a peer ask it and give it back.

**Threads.** `threads.lus` makes a thread with `spawn` and ends it with
`join`:

```
public external Thread: function (R: Type) -> linear Type;

public external spawn: function (
    S: Type = _,
    R: function (state: S) -> Type = _,
    state: S,
    plain: NoMask(S) = _,
    done: List(Event) = _,
    host: Host(done) = _,
    run: function (state: S, thread: ThreadId, done: List(Event), host: Host(done), root: Mask(thread, .Top), may: Blocking)
        -> (host: Host(append(_, done)), root, may, result: R(state)),
) -> (host: Host(.Prepend(.Spawned, done)), made: Result(Thread(R(state)), (back: S, same: back == state)));

public external join: function (R: Type = _, thread: Thread(R), done: List(Event) = _, host: Host(done) = _, may: Blocking = _)
    -> (may, did: List(Event), host: Host(.Prepend(.Joined(did), done)), result: R);
```

- `spawn` takes the state by move, tokens included: what a thread owns is in
  its state, and a token that is not objective
  ([`Objective`](proofs.md#objective)) goes to another thread only this way.
  `plain` says that the state mentions no `Mask`, `Opened` or `Blocking`
  ([Invariants](concurrency.md#invariants)).
- `run` gets a `Host` at a trace it does not know, a `Mask` at `.Top` and a
  `Blocking` of its own, and gives them back. The result is `R(state)`, so a
  token in it speaks of the addresses that went in.
- Where no thread could be made, `made` gives the state back with
  `Equal(back, state)`. `start` of `threads.lus` then runs `run` on the
  calling thread, and `finish` joins or gives the result.
- `join` gives the result to the joining thread, which then holds its
  tokens. A `Thread(R)` is of class `linear`: it is joined once, and there is
  no detached thread.
- A thread opens its own `Heap` from its `Host`; one `malloc` is behind every
  `Heap`.
- Two `Host`s are not ordered until a `join` or an atomic cell
  ([Atomics](concurrency.md#atomics)) orders them.

`spawn` and `join` are instructions over `pthread_create` and
`pthread_join`; the block of the state and the result is allocated by
`spawn` and freed by `join` ([Compilation](compilation.md)).
