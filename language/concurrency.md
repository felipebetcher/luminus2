# Concurrency

## Invariants

An invariant is a content that several holders share, each of whom opens it
for a moment. `invariant.lus` declares its types:

```
public external ThreadId: ghost Type;
public external first: ThreadId;

public Kind = ghost type {
    public Atomic,
    public Local(thread: ThreadId),
    public Sequential(cells: List(Pointer(u64))),
};

public external Invariant: function (name: Name, P: tracked Type, kind: Kind, level: Natural) -> ghost Type;
public external Stake:     function (name: Name, part: Part) -> tracked Type;
public external Permanent: function (name: Name) -> ghost Type;

public Bound = ghost type {
    public Top,
    public At(level: Natural),
};

public Below = function (level: Natural, bound: Bound) -> proposition Type {
    match bound {
        .Top { Unit }
        .At(b) { level < b }
    }
};

public external Mask:      function (thread: ThreadId, bound: Bound) -> tracked Type;
public external Opened:    function (name: Name, kind: Kind, thread: ThreadId, bound: Bound) -> tracked Type;
```

- `Invariant(name, P, kind, level)` is a fact: the invariant `name` holds a
  content of type `P`, tokens and facts with no bytes, at the lowest level of
  [Universes](theory.md#universes): a content that holds a type, at any depth,
  is LUS2006.
- `Kind` says who opens it: `.Atomic`, any thread, around one atomic
  instruction; `.Local(thread)`, that thread only, across any number of
  instructions; `.Sequential(cells)`, any thread, around one instruction over a
  sequential cell at one of `cells`. The content of an `.Atomic` or
  `.Sequential` invariant is objective ([`Objective`](proofs.md#objective));
  what is not goes in under a stamp, `At(Q, v)` ([Atomics](#atomics)).
- `Stake(name, part)` is the right to cancel the invariant: any part opens
  it, and the whole one cancels it.
- `Permanent(name)` is a fact: the invariant lasts for ever.
- `Mask(thread, bound)` is the right of a thread to open the invariants whose
  level is below `bound`. `.Top` is above every level. A `ThreadId` is
  erased and nobody builds one; `first` runs `main`.
- `Opened(name, kind, thread, bound)` is the token of an open invariant. It
  records the `Mask` that its `open` took.

**The five moves.** Five tracked functions make, open, close and end an
invariant:

```
public Owed = function (kind: Kind, Q: ghost Type) -> ghost Type {
    match kind {
        .Atomic { Q }
        .Local(_) { Unit }
        .Sequential(_) { Q }
    }
};

public Runs = function (kind: Kind, thread: ThreadId) -> proposition Type {
    match kind {
        .Atomic { Unit }
        .Local(owner) { owner == thread }
        .Sequential(_) { Unit }
    }
};

public external create: tracked function (
    P: function (name: Name) -> tracked Type, Left: function (name: Name) -> tracked Type,
    Kept: tracked Type = _,
    kind: Kind, level: Natural = _, thread: ThreadId = _, bound: Bound = _,
    deep: function (name: Name) -> depth(P(name)) < level = _,
    plain: function (name: Name) -> NoMask(P(name)) = _, above: Below(level, bound) = _,
    runs: Runs(kind, thread) = _,
    objective: Owed(kind, function (name: Name) -> Objective(P(name))) = _,
    kept: Kept = _,
    fill: tracked function (name: Name = _, stake: Stake(name, 1) = _, kept: Kept = _)
        -> (inside: P(name) = _, left: Left(name) = _),
    mask: Mask(thread, bound) = _,
) -> (name: Name, handle: Invariant(name, P(name), kind, level), left: Left(name), mask);

public external open: tracked function (name: Name = _, P: tracked Type = _, kind: Kind = _, level: Natural = _,
                                   thread: ThreadId = _, bound: Bound = _,
                                   handle: Invariant(name, P, kind, level), above: Below(level, bound) = _,
                                   runs: Runs(kind, thread) = _,
                                   stake: Stake(name, _) = _, mask: Mask(thread, bound) = _)
    -> (inside: P, opened: Opened(name, kind, thread, bound), stake, mask: Mask(thread, .At(level)));

public external close: tracked function (name: Name = _, P: tracked Type = _, kind: Kind = _, level: Natural = _,
                                    thread: ThreadId = _, bound: Bound = _,
                                    handle: Invariant(name, P, kind, level),
                                    objective: Owed(kind, Objective(P)) = _,
                                    opened: Opened(name, kind, thread, bound) = _,
                                    inside: P = _, mask: Mask(thread, .At(level)) = _)
    -> (mask: Mask(thread, bound));

public external cancel: tracked function (name: Name = _, P: tracked Type = _, kind: Kind = _, level: Natural = _,
                                     thread: ThreadId = _, bound: Bound = _,
                                     handle: Invariant(name, P, kind, level), above: Below(level, bound) = _,
                                     runs: Runs(kind, thread) = _,
                                     stake: Stake(name, 1) = _, mask: Mask(thread, bound) = _)
    -> (inside: P, mask);

public external make_permanent: tracked function (name: Name = _, stake: Stake(name, 1) = _) -> Permanent(name);
```

- `create` takes the content as a family over the new name. `fill`, a lambda
  for a tracked function type, makes it from the kept part, found as that of a
  `Trade` is ([Ghost state](#ghost-state)), with the whole `Stake` in hand, and
  gives what it does not put in as `left`. A call writes `P`, `Left`, `kind`,
  `level` and `fill`.
- `objective` is owed of the content of an `.Atomic` or `.Sequential`
  invariant and is `Unit` for `.Local`; `runs` is `Unit` except for
  `.Local(owner)`, where it is `Equal(owner, thread)`, so a local invariant
  is used only with the `Mask` of its thread. Both are decided by the
  checker, and a `Unit` is left out.
- `open` takes any part of the `Stake`, which it gives back, and a `Mask` whose
  bound is above the level; it gives the content, an `Opened` and the `Mask` at
  `.At(level)`. Where no `Stake` answers, a `Permanent` of the name does, by
  `open_permanent`, a move of the checker
  ([The search for tokens](tokens.md#the-search-for-tokens)). `close` takes the
  content back, of the type `P` of the fact, and gives the `Mask` that the
  `Opened` records.
- `cancel` takes the whole `Stake` and gives the content for good.
  `make_permanent` takes the whole `Stake` and gives `Permanent(name)`.

```
public external open_permanent: tracked function (name: Name = _, P: tracked Type = _, kind: Kind = _, level: Natural = _,
                                             thread: ThreadId = _, bound: Bound = _,
                                             handle: Invariant(name, P, kind, level), above: Below(level, bound) = _,
                                             runs: Runs(kind, thread) = _,
                                             permanent: Permanent(name), mask: Mask(thread, bound) = _)
    -> (inside: P, opened: Opened(name, kind, thread, bound), mask: Mask(thread, .At(level)));

public external split_stake: tracked function (
    name: Name = _,
    p: Part,
    q: Part,
    stake: Stake(name, p + q),
) -> (left: Stake(name, p), right: Stake(name, q));
public external join_stake: tracked function (
    name: Name = _,
    p: Part = _,
    q: Part = _,
    left: Stake(name, p),
    right: Stake(name, q),
) -> (stake: Stake(name, p + q));
```

**Levels.** `create` owes `NaturalLess(depth(P(name)), level)` at every name,
decided by looking at `P` ([Depth](proofs.md#depth), LUS3006), so a content
reaches only masks below its level, and there is no later modality. `open`
gives the `Mask` at the level, so two invariants of one level are never open
together, an open invariant is not opened or cancelled again, and invariants
open from the higher level to the lower. An `Invariant` is a fact and reaches
no `Mask`, so a content may hold the fact of any invariant, its own included.

**An atomic invariant.** While the `Opened` of an `.Atomic` or a `.Sequential`
invariant, or of a kind not known, is held, nothing runs but one atomic
instruction ([Atomics](#atomics)), `prophecy.resolve`
([Ghost state](#ghost-state)), and these, which are no instruction: calls of
tracked and erased functions, constructors, statements on erased or tracked
values, a binding with a pattern that one constructor fits, a list literal, and
the address of a local or of a field. Any other call that runs, a `match` on a
value in the program, a loop, a read or a write of a cell, the frame of a local
cell, and a machine operation, `old + 1`, are LUS4024, which names the
statement and where the `Opened` held there was given. The rule holds from the
call that gives the `Opened` to the call that takes it, at each statement.

One count of instructions covers every such `Opened` held, nested ones
included. Only tracked functions pass one on: a call that runs and takes or
gives one, and the declaration of such a function, are LUS4024.

**A sequential invariant.** While the `Opened` of a `.Sequential(cells)`
invariant is held, its one instruction is `sequential_load`,
`sequential_store`, `sequential_compare_exchange` or
`sequential_read_modify_write` ([Atomics](#atomics)) at an `at` that is one of
`cells` by reduction, and of each such `Opened` held. Any other instruction
there is LUS4029. A kind that is not written `.Sequential(cells)` follows the
rule of `.Atomic`.

**A local invariant.** The `Opened` of a `.Local` invariant is held across
any number of instructions, and its content is any content. An `.Atomic`
invariant of a lower level may be opened inside it.

**Masks.** `Mask`, `Opened` and `Blocking`
([The tokens of the library](library.md#the-tokens-of-the-library)) are of the
thread that holds them, and are never stored: no field of a `type`, state given
to `spawn`, content of an invariant or kept part of a `Trade` has a type that
mentions one (LUS4025). A type mentions one where the walk of
[Depth](proofs.md#depth) meets one, except inside a function type, the `Give`
and `Get` of a `Trade`, and a type of class `ghost`; a `match` that does not
reduce is read branch by branch. `NoMask(S)` of the prelude is that judgment as
a goal form, decided by looking, as `Splits` and `Objective` are
([`Splits`](proofs.md#splits) and [`Objective`](proofs.md#objective)); on a
type variable, a fact `NoMask(X)` in scope answers it.

```
public external NoMask: function (S: Type) -> ghost Type;
```

A thread has one `Mask`, at `.Top` while every invariant of it is closed.
`main` holds that of the first thread, and `run` of `spawn` that of its
thread. No function makes or ends one.

## Ghost state

Ghost state is a token that stands for no memory: a count of handles, the
state of a protocol, a promise. `logical.lus` builds every kind of it from
one former over an algebra:

```
public Algebra = ghost type (M: ghost Type) {
    public Algebra(
        join: function (a: M, b: M) -> M,
        Valid: function (a: M) -> ghost Type,
        core: function (a: M) -> M,
        core_more: function (a: M, b: M) -> M,
        associative: function (a: M, b: M, c: M) -> join(join(a, b), c) == join(a, join(b, c)),
        commutative: function (a: M, b: M) -> join(a, b) == join(b, a),
        valid_part: function (a: M, b: M, valid: Valid(join(a, b))) -> Valid(a),
        core_left: function (a: M) -> join(core(a), a) == a,
        core_twice: function (a: M) -> core(core(a)) == core(a),
        core_grows: function (a: M, b: M) -> core(join(a, b)) == join(core(a), core_more(a, b)),
    ),
};

public external Name: ghost Type;
public external Own: function (M: ghost Type = _, algebra: Algebra(M), name: Name, value: M) -> tracked Type;
```

`join` is what two holders hold between them, `Valid` which values may be held,
and `core` the part of a value that is copied. `Own(algebra, name, value)` is a
token: its holder holds `value` of the ghost state `name`. It is objective
([`Objective`](proofs.md#objective)). A `Name` is erased, and nobody builds
one. These six tracked functions are all that is assumed of ghost state:

```
public external make: tracked function (M: ghost Type = _, algebra: Algebra(M), value: M = _,
                                   valid: algebra.Valid(value) = _)
    -> (name: Name, own: Own(algebra, name, value));

public external cut: tracked function (M: ghost Type = _, algebra: Algebra(M) = _, name: Name = _, a: M = _, b: M = _,
                                  own: Own(algebra, name, algebra.join(a, b)) = _)
    -> (left: Own(algebra, name, a), right: Own(algebra, name, b));

public external join: tracked function (M: ghost Type = _, algebra: Algebra(M) = _, name: Name = _, a: M = _, b: M = _,
                                   left: Own(algebra, name, a), right: Own(algebra, name, b))
    -> (own: Own(algebra, name, algebra.join(a, b)));

public external valid: tracked function (M: ghost Type = _, algebra: Algebra(M) = _, name: Name = _, value: M = _,
                                    objective: Objective(algebra.Valid(value)) = _,
                                    own: Own(algebra, name, value))
    -> (own, fact: algebra.Valid(value));

public external update: tracked function (
    M: ghost Type = _, algebra: Algebra(M) = _, name: Name = _, a: M = _, b: M = _,
    framed: function (frame: M, valid: algebra.Valid(algebra.join(a, frame)))
        -> algebra.Valid(algebra.join(b, frame)),
    own: Own(algebra, name, a) = _,
) -> (own: Own(algebra, name, b));

public external forget: tracked function (M: ghost Type = _, algebra: Algebra(M) = _, name: Name = _, value: M = _,
                                     own: Own(algebra, name, value));
```

- `make` makes a new name with the `Own` of a valid value.
- `cut` and `join` go between an `Own` of a join and the `Own` of each side.
  A call of `cut` writes `a` and `b`: nothing is found under a field applied
  ([Application](syntax.md#application)).
- `valid` gives the fact that the value held is valid, and owes that the
  fact is objective, since an `Own` goes to any thread.
- `update` changes `a` into `b` where whatever is valid with `a` is valid
  with `b`, so what the other holders have stays valid.
- `forget` ends an `Own`; nothing else does.

The rest of `logical.lus` is defined on these and assumes nothing: `copy`,
which cuts the core from a value; `Law(S)`, a state machine whose pieces
join, with its invariant and its steps, and its `Token`, `start`, `step` and
`duplicate`; the kinds of a field, `Variable`, counters, `Agreed`,
`AtLeast`; and `Map(K, F)`, a canonical binary trie keyed through `Key(K)`,
with its joins and lemmas.

**Prophecies.** `prophecy.lus` declares a token for the values that the
program has not read yet, in order:

```
public external Prophecy: function (V: Type = _, name: Name, values: List(V)) -> tracked Type;

public external new: tracked function (V: Type)
    -> (name: Name, values: List(V), prophecy: Prophecy(name, values));

public external resolve: function (
    V: free Type = _,
    name: Name = _,
    values: List(V) = _,
    value: V,
    filled: Filled(value) = _,
    valid: Valid(V, to_bytes(value)) = _,
    prophecy: Prophecy(name, values) = _,
) -> (rest: List(V), same: values == .Prepend(value, rest), prophecy: Prophecy(name, rest));

public external end: tracked function (V: Type = _, name: Name = _, values: List(V) = _,
                                  prophecy: Prophecy(name, values) = _);
```

- `new` makes a new name and a list of which nothing is known.
- `resolve` takes a `value` in the program and gives that the list is `value`
  and then `rest`. It runs and is no instruction
  ([Compilation](compilation.md)), so it stands beside the one instruction of
  an open atomic invariant ([Invariants](#invariants)). It asks `filled` and
  `valid`, since the run sees the bytes of `value` and nothing else
  ([Decided arithmetic](proofs.md#decided-arithmetic) and
  [`Valid`](proofs.md#valid)).
- A prophecy is resolved with a value that runs, or with an erased value
  that reads no prophecy. The library resolves only with values that run,
  by `resolve` or by an atomic external whose signature does what `resolve`
  does.
- A `Prophecy` has no part: an access whose content holds one is not split
  ([`Splits`](proofs.md#splits)). It is objective.

**`Trade`.** A `Trade(Give, Get, bound)` of `trade.lus` is a token: whoever
gives a `Give` gets a `Get`, once.

```
public external Trade: function (Give: tracked Type, Get: tracked Type, bound: Natural = 0) -> tracked Type;

public external make: tracked function (Give: tracked Type, Get: tracked Type, bound: Natural = 0,
                                   Kept: tracked Type = _, shallow: depth(Kept) < .Successor(bound) = _,
                                   plain: NoMask(Kept) = _, kept: Kept = _,
                                   step: tracked function (kept: Kept = _, give: Give = _) -> (get: Get = _))
    -> (trade: Trade(Give, Get, bound = bound));

public external use: tracked function (Give: tracked Type = _, Get: tracked Type = _, bound: Natural = _,
                                  trade: Trade(Give, Get, bound = bound) = _, give: Give = _)
    -> (get: Get);
```

- `make` takes a kept part of depth at most `bound`, `shallow`
  ([Depth](proofs.md#depth)), that mentions no `Mask`
  ([Invariants](#invariants)), and a lambda `step` from the kept part and a
  `Give` to a `Get`. The kept part is found, and built field by field where
  `Kept` is a tuple type
  ([The search for tokens](tokens.md#the-search-for-tokens)).
- A call may leave `Kept` out: it is then the tuple of the tokens of the
  scope around the call that the body of `step` uses, in the order the body
  first uses them. The lambda captures no token: it is handed them.
- `use` takes the `Trade` and a `Give` and gives the `Get`.
- A `Trade` has no constructor and no part, and its type does not name `Kept`,
  so it stays at the level of its `Give`, `Get` and `bound`
  ([Universes](theory.md#universes)) and can be held by an invariant.

`lend` of `array_list.lus`, which gives the access to one element with the
`Trade` that gives the access to the vector back for it, is the model of its
use. `AtomicUpdate` of `trade.lus` is a definition over a `Trade`.

## Atomics

An atomic cell is a cell of a `u64` that several threads read and write at
once, each with one instruction. `atomic.lus` declares the instructions, each
an instruction of the backend's table ([Compilation](compilation.md)), and the
tokens that say what a thread may do with such a cell and what it knows of it.

**Orders.** An instruction takes a memory order, a key
([Constants and keys](values.md#constants-and-keys)) closed at every call,
which chooses the instruction:

```
public MemoryOrder = ghost type { public Relaxed, public Acquire, public Release, public AcquireRelease, public Sequential };
```

| Instruction | What runs | Its orders |
|---|---|---|
| `atomic.load(at, order)` | a load, which gives the value of some write | `.Relaxed`, `.Acquire`, `.Sequential` |
| `atomic.store(at, value, order)` | a store | `.Relaxed`, `.Release`, `.Sequential` |
| `atomic.compare_exchange(at, expected, desired, success, failure)` | a compare and exchange, with an order for each outcome; it gives the value that was there, and whether it is the one expected | `success`: any order; `failure`: `.Relaxed`, `.Acquire`, `.Sequential` |
| `atomic.read_modify_write(at, by, operation, order)` | an update in place by `operation`; it gives the value that was there | any order |
| `atomic.fence(order)` | a fence | `.Acquire`, `.Release`, `.Sequential` |

Another order is LUS4026. `.Sequential` gives what `.Acquire` gives of a
read and what `.Release` gives of a write.

```
public Reads = function (order: MemoryOrder) -> Bool {
    match order { .Relaxed { .No } .Release { .No } .Acquire { .Yes } .AcquireRelease { .Yes } .Sequential { .Yes } }
};
public Writes = function (order: MemoryOrder) -> Bool {
    match order { .Relaxed { .No } .Acquire { .No } .Release { .Yes } .AcquireRelease { .Yes } .Sequential { .Yes } }
};
```

**Views.** A **view** is a set of writes: the map from a location to the time
of the last write seen there. What a thread **has seen** is a view that only
grows, and a token that is not objective ([`Objective`](proofs.md#objective))
is true of what its thread has seen.

```
public Stamp = ghost type { Stamp(at: Natural, time: Natural) };
public View = ghost type { View(stamps: List(Stamp)) };
public time_at = function (v: View, at: Natural) -> Natural { .. };
public none: View = .View(.Nil);
public join = function (a: View, b: View) -> View { .View(append(a.stamps, b.stamps)) };
public ViewLessOrEqual = proposition type (a: View, b: View) {
    public ViewLessOrEqual(at_each: function (at: Natural) -> time_at(a, at) <= time_at(b, at)),
};

public external In: function (v: View) -> ghost Type;
public external Acquires: function (v: View, thread: ThreadId) -> ghost Type;
public external Releases: function (v: View, thread: ThreadId) -> ghost Type;
public external At: function (P: tracked Type, v: View) -> tracked Type;
public Pending = function (P: tracked Type, thread: ThreadId) -> tracked Type {
    (v: View, will: Acquires(v, thread), kept: At(P, v))
};
public Released = function (P: tracked Type, thread: ThreadId) -> tracked Type {
    (v: View, did: Releases(v, thread), kept: At(P, v))
};
```

| | |
|---|---|
| `In(v)` | a fact of the thread that holds it: it has seen `v` |
| `ViewLessOrEqual(a, b)` | a fact: every write of `a` is in `b` |
| `At(P, v)` | a token: `P` as a thread that has seen `v` holds it. It is objective, whatever `P` is |
| `Acquires(v, thread)` | a fact: the thread will have seen `v` once it acquires |
| `Releases(v, thread)` | a fact: the thread has released `v` |
| `Pending(P, thread)` | `P` under a view the thread will have seen once it acquires |
| `Released(P, thread)` | `P` under a view the thread has released |

The constructors of `Stamp` and `View` are not exported. `In`,
`ViewLessOrEqual`, `Acquires` and `Releases` are propositions of a call,
answered by a hypothesis in scope ([Application](syntax.md#application)). Each
fact of a thread is monotone in its views, and a fact of a thread that the
library adds must be too; none is a proposition (rule 4 of
[Rules](theory.md#rules)). What is assumed of views is these tracked functions:

```
public external in_none: tracked function () -> (saw: In(none));
public external in_mono: tracked function (a: View = _, b: View = _, less_or_equal: ViewLessOrEqual(a, b) = _, saw: In(b) = _) -> (saw: In(a));
public external in_join: tracked function (a: View = _, b: View = _, left: In(a) = _, right: In(b) = _) -> (saw: In(join(a, b)));

public external at_introduction: tracked function (P: tracked Type, held: P = _) -> (v: View, saw: In(v), kept: At(P, v));
public external at_elimination: tracked function (P: tracked Type = _, v: View = _, saw: In(v) = _, kept: At(P, v) = _) -> (held: P);
public external at_mono: tracked function (P: tracked Type = _, a: View = _, b: View = _, less_or_equal: ViewLessOrEqual(a, b) = _, kept: At(P, a) = _)
    -> (kept: At(P, b));
public external at_pair: tracked function (P: tracked Type = _, Q: tracked Type = _, v: View = _, left: At(P, v), right: At(Q, v))
    -> (kept: At((left: P, right: Q), v));
public external at_unpair: tracked function (P: tracked Type = _, Q: tracked Type = _, v: View = _, kept: At((left: P, right: Q), v) = _)
    -> (left: At(P, v), right: At(Q, v));
public external at_plain: tracked function (P: tracked Type, v: View = _, objective: Objective(P) = _, held: P = _)
    -> (kept: At(P, v));
public external at_objective: tracked function (P: tracked Type = _, v: View = _, objective: Objective(P) = _, kept: At(P, v))
    -> (held: P);
public external at_step: tracked function (P: tracked Type = _, Q: tracked Type = _, v: View = _, kept: At(P, v) = _,
                                      step: tracked function (held: P = _) -> (got: Q))
    -> (kept: At(Q, v));

public external acquires_join: tracked function (a: View, b: View, thread: ThreadId,
                                            left: Acquires(a, thread) = _, right: Acquires(b, thread) = _)
    -> (will: Acquires(join(a, b), thread));
public external releases_join: tracked function (a: View, b: View, thread: ThreadId,
                                            left: Releases(a, thread) = _, right: Releases(b, thread) = _)
    -> (did: Releases(join(a, b), thread));
public external acquires_none: tracked function (thread: ThreadId) -> (will: Acquires(none, thread));
public external released_none: tracked function (thread: ThreadId) -> (did: Releases(none, thread));
public external releases_in: tracked function (v: View, thread: ThreadId, bound: Bound,
                                          did: Releases(v, thread) = _, mask: Mask(thread, bound) = _)
    -> (saw: In(v), mask);
```

The laws of `ViewLessOrEqual` and the moves of `Pending` and `Released`,
`pending_at`, `pending_objective`, `pending_pair`, `pending_unpair`,
`released_at`, `released_view`, `released_objective`, `released_pair` and
`released_unpair`, are proved from these. A `Pending` or a `Released` is a
tuple, found whole or built from its fields
([The search for tokens](tokens.md#the-search-for-tokens)).

**The thread that runs.** Every instruction, and `releases_in`, takes the
`Mask` of its thread at any bound and gives it back. A thread holds one `Mask`
([Invariants](#invariants)), so the `thread` in the types of a call is the
thread that runs it.

**The fences.**

```
public external fence: function (
    order: constant MemoryOrder,
    P: tracked Type = Unit, Q: tracked Type = Unit, thread: ThreadId = _, bound: Bound = _,
    pending: tracked match Reads(order) { .Yes { Pending(P, thread) } .No { Unit } },
    held: tracked match Writes(order) { .Yes { Q } .No { Unit } } = _,
    mask: Mask(thread, bound) = _,
) -> (got: tracked match Reads(order) { .Yes { P } .No { Unit } },
      released: tracked match Writes(order) { .Yes { Released(Q, thread) } .No { Unit } },
      mask);
```

`fence(.Acquire)` makes one `Pending` the thread's, `fence(.Release)` releases
what the thread holds, and `fence(.Sequential)` does both. At a call each
`match` is one branch, and a branch that is `Unit` is left out and not given
([Where marks are written](theory.md#where-marks-are-written) and
[Application](syntax.md#application)).

**An atomic cell.** An atomic cell is made from the whole access to a cell
of a `u64`, and gives it back:

```
public Phase = ghost type { public Open, public Held, public Final };

public Write = ghost type { Write(stamp: Stamp, seen: View) };
public view = function (w: Write) -> View { w.seen };

public external Cell: function (at: Pointer(u64), id: Name, rule: function (value: u64) -> Phase,
                           value: u64, w: Write) -> tracked Type;
public external Seen: function (at: Pointer(u64), id: Name, part: Part) -> tracked Type;
public external Turn: function (at: Pointer(u64), id: Name, w: Write) -> tracked Type;
public external Wrote: function (id: Name, w: Write, value: u64) -> ghost Type;

public TurnOf = function (at: Pointer(u64), id: Name, rule: function (value: u64) -> Phase,
                       value: u64, w: Write) -> tracked Type {
    match rule(value) { .Held { Turn(at, id, w) } .Open { Unit } .Final { Unit } }
};

public external share: tracked function (
    at: Pointer(u64), value: ghost u64 = _, rule: function (value: u64) -> Phase, P: tracked Type,
    access: Access(at, value) = _, publish: P = _,
) -> (id: Name, w: Write, cell: Cell(at, id, rule, value, w), seen: Seen(at, id, 1),
      saw: In(view(w)), publishing_appends_message_to_chain: At(P, view(w)), wrote: Wrote(id, w, value),
      turn: TurnOf(at, id, rule, value, w));

public external unshare: tracked function (
    at: Pointer(u64), id: Name = _, rule: function (value: u64) -> Phase = _, value: ghost u64 = _, w: Write = _,
    cell: Cell(at, id, rule, value, w) = _, seen: Seen(at, id, 1) = _,
) -> (access: Access(at, value));

public external split_seen: tracked function (
    at: Pointer(u64),
    id: Name = _,
    p: Part,
    q: Part,
    seen: Seen(at, id, p + q),
) -> (left: Seen(at, id, p), right: Seen(at, id, q));
public external join_seen: tracked function (
    at: Pointer(u64),
    id: Name = _,
    p: Part = _,
    q: Part = _,
    left: Seen(at, id, p),
    right: Seen(at, id, q),
) -> (seen: Seen(at, id, p + q));

public external whole_seen: tracked function (
    at: Pointer(u64), id: Name = _, rule: function (value: u64) -> Phase = _, value: ghost u64 = _, w: Write = _,
    cell: Cell(at, id, rule, value, w) = _, seen: Seen(at, id, 1) = _,
) -> (cell, seen, saw: In(view(w)));

public external wrote_last: tracked function (
    at: Pointer(u64),
    id: Name = _,
    rule: function (value: u64) -> Phase = _,
    value: ghost u64 = _,
    w: Write = _,
    r: Write = _,
    got: ghost u64 = _,
    cell: Cell(at, id, rule, value, w) = _,
    wrote: Wrote(id, r, got) = _,
) -> (
    cell,
    fact: function (final: rule(got) == .Final) -> (same: r == w, value: got == value),
);

public external turn_last: tracked function (
    at: Pointer(u64),
    id: Name = _,
    rule: function (value: u64) -> Phase = _,
    value: ghost u64 = _,
    w: Write = _,
    r: Write = _,
    cell: Cell(at, id, rule, value, w) = _,
    turn: Turn(at, id, r) = _,
) -> (cell, turn, same: r == w, held: rule(value) == .Held);
```

- `Cell(at, id, rule, value, w)`: the cell is atomic, and its last write `w`
  wrote `value`, its **state**. It is objective, and is what an invariant
  holds of a shared cell. `view(w)` is what the writer had seen, as far as
  its order says.
- `Seen(at, id, part)`, with a part: the thread has seen the cell and every
  access made through this part. Every instruction takes a part of it. It is
  not objective.
- `Turn(at, id, w)`: `w` is the last write, its thread has seen it, and
  nobody else writes next. It is not objective.
- `Wrote(id, w, value)`, an objective fact: the write `w` wrote `value`.
- After `share` no access to the cell is left, so only the instructions
  below touch it. `unshare` gives the access back with the state; the whole
  `Seen` has seen the last write (`whole_seen`).

**The rule of a cell.** `rule` gives each value a **phase**, which says who
writes next:

| Phase | Who writes next |
|---|---|
| `.Open` | any thread, by a compare and exchange that expects this value, or by a read-modify-write where no value of the rule is `.Held` |
| `.Held` | the holder of the `Turn`, by a store. A write that leaves a `.Held` value gives the `Turn` to its thread: `TurnOf` |
| `.Final` | nobody |

So a cell has one state, the value of its last write. A store without the
`Turn` is LUS4018. A load reads some write its thread has not seen past,
and gives `Wrote(id, r, got)`, not the state; where `got` is `.Final`, `r` is
the last write (`wrote_last`).

**The instructions.** Each takes the `Cell`, a part of the `Seen`, `saw:
In(before)` and the `Mask`, and gives `now`, above `before`, with `In(now)`
and the part of the `Seen` under `now`. Three formers say what it gives by
its order:

```
public Did = function (order: MemoryOrder, released: View, thread: ThreadId) -> ghost Type {
    match Writes(order) { .No { Releases(released, thread) } .Yes { Unit } }
};

public Carries = function (order: MemoryOrder, released: View, now: View, wrote: View) -> ghost Type {
    match Writes(order) { .No { ViewLessOrEqual(released, wrote) } .Yes { ViewLessOrEqual(now, wrote) } }
};

public Acquired = function (order: MemoryOrder, seen: View, now: View, thread: ThreadId) -> ghost Type {
    match Reads(order) { .No { Acquires(seen, thread) } .Yes { ViewLessOrEqual(seen, now) } }
};
```

A write with no `.Release` owes `Did`, what its thread released; its view
`Carries` what its thread had seen with `.Release`, and what it released
without. A read leaves its thread `Acquired`: having seen the view of the
write it read with `.Acquire`, and going to see it once it acquires
without.

```
public external load: function (
    at: Pointer(u64), order: constant MemoryOrder,
    id: Name = _, rule: function (value: u64) -> Phase = _, value: ghost u64 = _, w: Write = _,
    part: Part = _, thread: ThreadId = _, bound: Bound = _, before: View = _,
    cell: Cell(at, id, rule, value, w) = _, seen: Seen(at, id, part) = _, saw: In(before) = _,
    mask: Mask(thread, bound) = _,
) -> (got: u64, r: Write, now: View,
      cell, seen: At(Seen(at, id, part), now), saw: In(now), after: ViewLessOrEqual(before, now),
      wrote: Wrote(id, r, got),
      read: Acquired(order, view(r), now, thread),
      mask);

public external store: function (
    at: Pointer(u64), value: u64, order: constant MemoryOrder,
    id: Name = _, rule: function (value: u64) -> Phase = _, old: ghost u64 = _, w: Write = _,
    part: Part = _, thread: ThreadId = _, bound: Bound = _, before: View = _, released: View,
    cell: Cell(at, id, rule, old, w) = _, seen: Seen(at, id, part) = _, turn: Turn(at, id, w) = _, saw: In(before) = _,
    did: Did(order, released, thread) = _,
    mask: Mask(thread, bound) = _,
) -> (next: Write, now: View,
      cell: Cell(at, id, rule, value, next), seen: At(Seen(at, id, part), now), saw: In(now),
      turn: At(TurnOf(at, id, rule, value, next), now),
      wrote: Wrote(id, next, value), after: ViewLessOrEqual(before, now), behind: ViewLessOrEqual(view(next), now),
      carries: Carries(order, released, now, view(next)),
      mask);

public Exchanged = function (
    at: Pointer(u64),
    id: Name,
    rule: function (value: u64) -> Phase,
    value: u64,
    w: Write,
    expected: u64 = _,
    desired: u64,
    success: MemoryOrder,
    failure: MemoryOrder,
    thread: ThreadId,
    released: View,
    now: View,
    found: u64 = _,
    ok: Decision(found == expected),
) -> Type {
    match ok {
        .Yes {
            (
                same: value == expected,
                next: Write,
                cell: Cell(at, id, rule, desired, next),
                above: ViewLessOrEqual(view(w), view(next)),
                wrote: Wrote(id, next, desired),
                turn: At(TurnOf(at, id, rule, desired, next), now),
                carries: Carries(success, released, now, view(next)),
                read: Acquired(success, view(next), now, thread),
            )
        }
        .No {
            (
                r: Write,
                cell: Cell(at, id, rule, value, w),
                wrote: Wrote(id, r, found),
                read: Acquired(failure, view(r), now, thread),
            )
        }
    }
};

public external compare_exchange: function (
    at: Pointer(u64),
    expected: u64,
    desired: u64,
    success: constant MemoryOrder,
    failure: constant MemoryOrder,
    id: Name = _,
    rule: function (value: u64) -> Phase = _,
    value: ghost u64 = _,
    w: Write = _,
    part: Part = _,
    thread: ThreadId = _,
    bound: Bound = _,
    before: View = _,
    released: View = _,
    open: rule(expected) == .Open = _,
    cell: Cell(at, id, rule, value, w) = _,
    seen: Seen(at, id, part) = _,
    saw: In(before) = _,
    did: Did(success, released, thread) = _,
    mask: Mask(thread, bound) = _,
) -> (
    found: u64,
    ok: Decision(found == expected),
    now: View,
    seen: At(Seen(at, id, part), now),
    saw: In(now),
    after: ViewLessOrEqual(before, now),
    outcome: tracked Exchanged(
        at,
        id,
        rule,
        value,
        w,
        desired,
        success,
        failure,
        thread,
        released,
        now,
        ok,
    ),
    mask,
);

public ReadModifyWrite = ghost type { public Sum, public Difference, public Or, public And };
public read_modify_write_value = function (operation: ReadModifyWrite, value: Natural, by: Natural) -> Natural {
    match operation {
        .Sum { value + by }
        .Difference { truncated_difference(value, by) }
        .Or { bitwise(.Or, 64, value, by) }
        .And { bitwise(.And, 64, value, by) }
    }
};
public ReadModifyWriteFits = function (operation: ReadModifyWrite, value: Natural, by: Natural) -> ghost Type {
    match operation { .Sum { value + by < power_of_two(64) } .Difference { by <= value } .Or { Unit } .And { Unit } }
};
public external read_modify_write: function (
    at: Pointer(u64),
    by: u64,
    operation: constant ReadModifyWrite,
    order: constant MemoryOrder,
    id: Name = _,
    rule: function (value: u64) -> Phase = _,
    value: ghost u64 = _,
    w: Write = _,
    part: Part = _,
    thread: ThreadId = _,
    bound: Bound = _,
    before: View = _,
    released: View,
    open: rule(value) == .Open,
    count_rule_is_never_held: function (any: u64) -> rule(any) != .Held = _,
    fits: ReadModifyWriteFits(operation, value, by) = _,
    cell: Cell(at, id, rule, value, w) = _,
    seen: Seen(at, id, part) = _,
    saw: In(before) = _,
    did: Did(order, released, thread),
    mask: Mask(thread, bound) = _,
) -> (
    old: u64,
    same: old == value,
    new: ghost u64,
    updated: new == read_modify_write_value(operation, value, by),
    next: Write,
    now: View,
    cell: Cell(at, id, rule, new, next),
    seen: At(Seen(at, id, part), now),
    saw: In(now),
    after: ViewLessOrEqual(before, now),
    above: ViewLessOrEqual(view(w), view(next)),
    wrote: Wrote(id, next, new),
    turn: At(TurnOf(at, id, rule, new, next), now),
    carries: Carries(order, released, now, view(next)),
    read: Acquired(order, view(next), now, thread),
    mask,
);
```

- `compare_exchange` expects an `.Open` value. `outcome` is a `match` on
  `ok`, so it is `tracked`; a `match` on `ok` that runs stands after the
  invariant is closed ([Invariants](#invariants)).
- `read_modify_write` reads the state, since its rule has no `.Held` value,
  `count_rule_is_never_held`, which the checker decides by a split on the rule
  ([Decided equality](proofs.md#decided-equality)); under a rule with a `.Held`
  value the call is LUS3002. It owes `fits`, as `+` and `-` do
  ([Operators](values.md#operators)).
- The write of a compare and exchange or a read-modify-write is above the
  write it read, `above`, at every order; a store reads nothing.

**What an order moves.** A write publishes what stands under its view: `At(P,
view(next))` is `P` for a thread that has seen it. With `.Release` a thread
publishes what it holds, by `at_introduction` and `at_mono`; without, only
what a `fence(.Release)` released. A read with `.Acquire` takes it out by
`in_mono` and `at_elimination`; without, it becomes a `Pending` that
`fence(.Acquire)` takes. What is objective needs no order (`at_plain`,
`at_objective`). A compare and exchange or a read-modify-write moves what
the old state guarded to the new write by `at_mono`; a store leaves it under
its old stamp, for the holder of the `Turn`. So a token that is not
objective goes to another thread only through `spawn` and `join`, or by a
write with `.Release` and a read with `.Acquire`.

A shared cell is in the content of an `.Atomic` invariant, with what its
state guards under the view of its write:

```
(value: ghost u64, w: Write, cell: Cell(at, id, rule, value, w), held: At(R(value), view(w)))
```

A write goes from `R(old)` to `R(new)` by `at_step`, under the view of the
new write.

**A sequential cell.** A sequential cell is an atomic cell whose every access
is at `.Sequential`, so each access reads its last write and writes after
it: it has one state and no rule.

```
public external SequentialCell: function (at: Pointer(u64), id: Name, value: u64) -> tracked Type;

public external sequential_share: tracked function (at: Pointer(u64), value: ghost u64 = _, access: Access(at, value) = _)
    -> (id: Name, cell: SequentialCell(at, id, value), seen: Seen(at, id, 1));

public external sequential_unshare: tracked function (at: Pointer(u64), id: Name = _, value: ghost u64 = _,
                                          cell: SequentialCell(at, id, value) = _, seen: Seen(at, id, 1) = _)
    -> (access: Access(at, value));

public external sequential_load: function (
    at: Pointer(u64),
    id: Name = _,
    value: ghost u64 = _,
    part: Part = _,
    thread: ThreadId = _,
    bound: Bound = _,
    before: View = _,
    cell: SequentialCell(at, id, value) = _,
    seen: Seen(at, id, part) = _,
    saw: In(before) = _,
    mask: Mask(thread, bound) = _,
) -> (
    got: u64,
    same: got == value,
    now: View,
    cell,
    seen: At(Seen(at, id, part), now),
    saw: In(now),
    after: ViewLessOrEqual(before, now),
    mask,
);

public external sequential_store: function (
    at: Pointer(u64), value: u64,
    id: Name = _, old: ghost u64 = _, part: Part = _, thread: ThreadId = _, bound: Bound = _, before: View = _,
    cell: SequentialCell(at, id, old) = _, seen: Seen(at, id, part) = _, saw: In(before) = _,
    mask: Mask(thread, bound) = _,
) -> (now: View,
      cell: SequentialCell(at, id, value), seen: At(Seen(at, id, part), now), saw: In(now),
      after: ViewLessOrEqual(before, now),
      mask);

public swapped = function (
    value: u64,
    expected: ghost u64 = _,
    desired: u64,
    found: ghost u64 = _,
    ok: Decision(found == expected),
) -> u64 {
    match ok {
        .Yes { desired }
        .No { value }
    }
};

public external sequential_compare_exchange: function (
    at: Pointer(u64),
    expected: u64,
    desired: u64,
    id: Name = _,
    value: ghost u64 = _,
    part: Part = _,
    thread: ThreadId = _,
    bound: Bound = _,
    before: View = _,
    cell: SequentialCell(at, id, value) = _,
    seen: Seen(at, id, part) = _,
    saw: In(before) = _,
    mask: Mask(thread, bound) = _,
) -> (
    found: u64,
    ok: Decision(found == expected),
    same: found == value,
    now: View,
    cell: SequentialCell(at, id, swapped(value, desired, ok)),
    seen: At(Seen(at, id, part), now),
    saw: In(now),
    after: ViewLessOrEqual(before, now),
    mask,
);

public external sequential_read_modify_write: function (
    at: Pointer(u64),
    by: u64,
    operation: constant ReadModifyWrite,
    id: Name = _,
    value: ghost u64 = _,
    part: Part = _,
    thread: ThreadId = _,
    bound: Bound = _,
    before: View = _,
    fits: ReadModifyWriteFits(operation, value, by) = _,
    cell: SequentialCell(at, id, value) = _,
    seen: Seen(at, id, part) = _,
    saw: In(before) = _,
    mask: Mask(thread, bound) = _,
) -> (
    old: u64,
    same: old == value,
    new: ghost u64,
    updated: new == read_modify_write_value(operation, value, by),
    now: View,
    cell: SequentialCell(at, id, new),
    seen: At(Seen(at, id, part), now),
    saw: In(now),
    after: ViewLessOrEqual(before, now),
    mask,
);
```

- A `SequentialCell` is objective, has no part, and reaches no `Mask`. Its
  `Seen` is that of an atomic cell. No instruction that takes an order takes
  one, and no `Cell` is made from one or into one.
- Each instruction is the one of the target at `seq_cst`
  ([Compilation](compilation.md)), and gives the state. A store needs no
  `Turn`.
- They publish nothing: no view of a write, no `Acquires`, no `Releases`.
  What a sequential cell guards is objective or under a stamp the thread
  takes out with an `In` it got elsewhere.

**A rising cell.** A rising cell is an atomic cell with one writer, whose
every write is a store that releases a value above the last. Its writes are
in the order of their values and of their views, so a reader that read
`got` has seen the view of every write of a value up to `got`.

```
public external RiseCell: function (at: Pointer(u64), id: Name, value: u64, w: Write) -> tracked Type;

public external rise_share: tracked function (
    at: Pointer(u64), value: ghost u64 = _, P: tracked Type, access: Access(at, value) = _, publish: P = _,
) -> (id: Name, w: Write, cell: RiseCell(at, id, value, w), seen: Seen(at, id, 1),
      saw: In(view(w)), publishing_appends_message_to_chain: At(P, view(w)), wrote: Wrote(id, w, value), turn: Turn(at, id, w));

public external rise_unshare: tracked function (
    at: Pointer(u64),
    id: Name = _,
    value: ghost u64 = _,
    w: Write = _,
    cell: RiseCell(at, id, value, w) = _,
    seen: Seen(at, id, 1) = _,
    turn: Turn(at, id, w),
) -> (access: Access(at, value));

public external rise_whole_seen: tracked function (at: Pointer(u64), id: Name = _, value: ghost u64 = _, w: Write = _,
                                              cell: RiseCell(at, id, value, w), seen: Seen(at, id, 1))
    -> (cell, seen, saw: In(view(w)));

public external rise_turn_last: tracked function (
    at: Pointer(u64),
    id: Name = _,
    value: ghost u64 = _,
    w: Write = _,
    r: Write = _,
    mine: ghost u64 = _,
    cell: RiseCell(at, id, value, w) = _,
    turn: Turn(at, id, r),
    wrote: Wrote(id, r, mine),
) -> (cell, turn, same: r == w, value: mine == value);

public external rise_below: tracked function (
    at: Pointer(u64),
    id: Name = _,
    value: ghost u64 = _,
    w: Write = _,
    r: Write = _,
    got: ghost u64 = _,
    cell: RiseCell(at, id, value, w) = _,
    wrote: Wrote(id, r, got),
) -> (cell, below: natural(got) <= natural(value));

public external risen: tracked function (
    at: Pointer(u64),
    id: Name = _,
    value: ghost u64 = _,
    w: Write = _,
    r1: Write = _,
    v1: ghost u64 = _,
    r2: Write = _,
    v2: ghost u64 = _,
    cell: RiseCell(at, id, value, w) = _,
    first: Wrote(id, r1, v1),
    second: Wrote(id, r2, v2),
    less_or_equal: natural(v1) <= natural(v2) = _,
) -> (cell, less_or_equal: ViewLessOrEqual(view(r1), view(r2)));

public external rise_load: function (
    at: Pointer(u64),
    order: constant MemoryOrder,
    id: Name = _,
    value: ghost u64 = _,
    w: Write = _,
    part: Part = _,
    thread: ThreadId = _,
    bound: Bound = _,
    before: View = _,
    cell: RiseCell(at, id, value, w) = _,
    seen: Seen(at, id, part) = _,
    saw: In(before) = _,
    mask: Mask(thread, bound) = _,
) -> (
    got: u64,
    r: Write,
    now: View,
    cell,
    seen: At(Seen(at, id, part), now),
    saw: In(now),
    after: ViewLessOrEqual(before, now),
    wrote: Wrote(id, r, got),
    below: natural(got) <= natural(value),
    read: Acquired(order, view(r), now, thread),
    mask,
);

public external rise_store: function (
    at: Pointer(u64),
    value: u64,
    order: constant MemoryOrder,
    id: Name = _,
    old: ghost u64 = _,
    w: Write = _,
    part: Part = _,
    thread: ThreadId = _,
    bound: Bound = _,
    before: View = _,
    cell: RiseCell(at, id, old, w) = _,
    seen: Seen(at, id, part) = _,
    turn: Turn(at, id, w) = _,
    saw: In(before) = _,
    grows: natural(old) < natural(value) = _,
    knows: ViewLessOrEqual(view(w), before) = _,
    mask: Mask(thread, bound) = _,
) -> (
    next: Write,
    now: View,
    cell: RiseCell(at, id, value, next),
    seen: At(Seen(at, id, part), now),
    saw: In(now),
    turn: At(Turn(at, id, next), now),
    wrote: Wrote(id, next, value),
    after: ViewLessOrEqual(before, now),
    carries: ViewLessOrEqual(now, view(next)),
    behind: ViewLessOrEqual(view(next), now),
    mask,
);
```

- A `RiseCell` is objective; its `Seen`, `Turn` and `Wrote` are those of an
  atomic cell. `rise_share` gives the `Turn` to the one writer.
- `rise_store` takes `.Release` or `.Sequential` (LUS4026 otherwise), and
  asks the `Turn`, a value above the state, and that the writer has seen the
  last write.
- `risen` is the law: of two writes, the one of the lower or equal value has
  the lower or equal view. `rise_below` says that every write wrote at most
  the state.
- No other instruction takes a `RiseCell`, and no `Cell` is made from one or
  into one, so the law holds of every write.

What a rising cell publishes is held under the stamp of the write that
published it, with its `Wrote`, and `risen` brings the `In` of the write a
reader read to it. A read whose order does not acquire never passes a later
store ([Compilation](compilation.md)).

## References

- Jung et al., *Iris from the Ground Up: A Modular Foundation for Higher-Order
  Concurrent Separation Logic*, JFP 2018. [Invariants](#invariants) and
  [Ghost state](#ghost-state).
- PulseCore and VerusBelt. [Invariants](#invariants).
- Müller, Schwerhoff and Summers, *Viper: A Verification Infrastructure for
  Permission-Based Reasoning*, VMCAI 2016. [Ghost state](#ghost-state).
- Dang, Jourdan, Kaiser and Dreyer, *RustBelt Meets Relaxed Memory*, POPL
  2020; gpfsl; Compass. [Atomics](#atomics).
