# Tokens

## Private constructors

A resource (`ArrayList`, `Stack`, `Thread(R)`) or a token (`Effects`, `Access`,
`Allocation`) is a type that is used once, of class `linear` or `tracked`
([Classes](theory.md#classes)), by declaration or by a field, and whose
constructor is not reachable: it is `external`, or its constructor is not
exported. So every value of it comes out of a function of its module, and lands
in a binder that the function's type controls. A module declares such a type
`linear type` or `tracked type` with a private constructor
([Inductive types](syntax.md#inductive-types)), and writes the constructor
where it makes a value; the search never builds one
([The search for tokens](#the-search-for-tokens)).

## Copyable data

Every type of class `free` is copied: an integer type, a function type that
runs, a `Pointer(T)`, and a `type` whose fields in the program are all
`free` and that holds no token. Specification data, `Natural` and `List`,
is of class `ghost`. A generic body copies a `T` only at `T: free Type`, and
the class of an applied type is computed after substitution (rule 2 of
[Rules](theory.md#rules)).

## Returning a token with a result

A function that gives back more than one thing returns a tuple
([Tuple types](syntax.md#tuple-types)), and a token it gives back is a field of
it: a bare parameter name gives it back as it was taken, and a field with a
type gives it changed. Nothing else gives a token back: one that a function
takes and does not name in its result does not come back, as `deallocate` keeps
the access and the `Allocation`.

## Lambdas

A lambda that runs captures erased variables only, and no lambda captures a
fact that is not objective ([Functions](syntax.md#functions)). So a function
value is a code address and holds nothing. What it needs goes in as an argument
that it takes and gives back, and a token it needs is a binder of its type, as
`run` of `spawn` takes its `Effects`.

A function whose type has a binder or a result of a type known to be used once
is an action, and a call through a function value of such a type is no term. A
call through any other function value that is not known is no term either,
unless the value is held at `ghost` (rule 6 of [Rules](theory.md#rules)). Such
a call is bound in front of its statement ([Blocks](syntax.md#blocks)). A
function that makes one still reduces in a type when it is given a known
function that is no action.

## The search for tokens

This section says how the checker finds a token and what it does to the
tokens in scope to answer. What an `Access` is, and what a read and a write
ask of it, is [Cells and paths](memory.md).

**A request.** A binder declared `tracked` that a call, a constructor, a tuple
value or a call of a loop leaves out is found
([Application](syntax.md#application)). Its type, with the arguments the call
fixes and the others unknown, is a **request**. The result of a function, an
invariant of a loop, a token a loop takes at each call and exit, and the end of
a branch ask the same way ([Functions](syntax.md#functions),
[`loop`](values.md#loop) and [`match`](syntax.md#match)). A found binder
written by name, `access = mine`, is answered by that token alone; one written
as a constructor, `nodes = .Prepend`, by the value it builds, whose `tracked`
fields are requests.

**Candidates.** The candidates of a request are the `tracked` values in scope,
named or not, and the `tracked` fields that opening lets out (below): those of
a local that holds a record, at any depth, where the constructor of the record
is visible ([Modules and visibility](syntax.md#modules-and-visibility)) or it
is a tuple; those of a `tracked` value whose type leaves one constructor; and
those of the contents of the accesses in scope. A token in the value of a loop,
`done = loop name { ... };`, is a field of `done`.

**Facts that the search reads.** An implicit binder whose type is a `Frozen`,
an `Invariant`, a `Permanent` or an `Exposed` is found among the erased
variables and fields of that type in scope and the facts a statement left with
no name: a `Frozen` and an `Exposed` by their address, an `Invariant` and a
`Permanent` by their name. Finding a fact uses nothing, and where several
answer the search takes the first. A proposition of a call is answered by a
hypothesis in scope ([Application](syntax.md#application)): with the tokens of
its call where its type holds no unknown, and otherwise where its statement
ends, after every token.

**The search.** A candidate **answers** a request when it has its type former
and each argument the request fixes is proved the same as its own: by
conversion, and for an address, a `Natural`, an `Integer` or a `Part` by
[Decided equality](proofs.md#decided-equality) and
[Decided arithmetic](proofs.md#decided-arithmetic). The arguments the request
leaves **open**, a binder the same call leaves out or a `_` of the signature,
are then found by unification. Then:

- exactly one candidate answers, or pieces that together cover what is
  asked, which the checker mends (below);
- none answers: the request is built where its type allows (below), and is
  otherwise LUS4018, which says where the token went: "there is no access to
  `b` here: `read_b` went to `spawn` at line 12";
- several answer: LUS4020, which lists them, and the call names the one it
  means.

The search never guesses and never goes back, and the order of the tokens in
scope does not matter. A token found is used, counted once
([Classes](theory.md#classes)), and what the callee gives back comes into scope
with no name ([Blocks](syntax.md#blocks)).

For an `Access`, an `Allocation`, a `Frozen`, a `Device`, and the `Cell`,
`Seen` and `Turn` of an atomic cell ([Atomics](concurrency.md#atomics)), the
address chooses the candidate, and the rest is found from it. For each
candidate the checker asks whether its address is the same as the one asked or
apart from it ([Decided equality](proofs.md#decided-equality)):

- a candidate that a budget of
  [Decided arithmetic](proofs.md#decided-arithmetic) or
  [Decided equality](proofs.md#decided-equality) keeps from being decided
  keeps the request from being answered (LUS9002), whatever is known of the
  others, so a larger budget never changes the answer;
- otherwise one proved the same answers, whatever is known of the others;
- one proved apart does not;
- where none is proved the same, one neither proved the same nor apart is
  LUS4008, with the counterexample of
  [Decided arithmetic](proofs.md#decided-arithmetic);
- where all are proved apart, there is no access (LUS4018).

A request that fixes the content, as `deallocate` asks `.Uninitialized`,
compares it with the content of that candidate by conversion, then by
[Decided equality](proofs.md#decided-equality); where `.Uninitialized` is
asked, forgetting comes first ([Cells and paths](memory.md)). A failure is
LUS3002. Any other token is found by the arguments its request fixes: a `Stake`
by its name, a `Heap` by its type. Two tokens whose types are definitions over
one former, as `Count` and `Handle` of `arc.lus` over `Own`, are told apart by
the arguments that differ; a request that leaves those open is answered by both
(LUS4020).

**Where the search runs.** A request is answered where its statement stands,
with the hypotheses in scope there, so its goals of
[Decided arithmetic](proofs.md#decided-arithmetic) and
[Decided equality](proofs.md#decided-equality) are decided there. A request
that mentions an unknown that is no open argument of its call waits for the end
of its statement; one that still does there is LUS2002. A call bound in front
of its statement is a statement of its own ([Blocks](syntax.md#blocks)). In one
call the requests that exactly one candidate answers are taken first; among
them, a request of a fixed part takes its part before a request of the call at
a field or a cell of the same token cuts it.

**What a request takes.** A token whose type has a part is taken by part; one
with no part is taken whole.

- A request whose part is fixed, by a literal or by a binder the call writes
  or another argument fixes, takes that part and leaves the rest: the
  difference of two literals, the other part where what is held is a
  `part_sum` with the part asked, and `part_half(p)` where `part_half(p)` is
  asked of `p`. A write asks 1.
- A request whose part is open, `part = _` or a binder only the token fixes,
  takes all that is held. Several open requests that one access answers in
  one call take a half of what is left each, in order, and the last takes
  the rest.
- One access answers requests at its address and at steps below it. An open
  request at a field and one at the whole record take a half each: the
  record takes one half whole, and the field is cut from the other. A request
  at a step below waits for the one above it, and a piece in scope at or
  below its address answers it first.
- Parts of one address are joined when more is asked than one has; pieces
  cut from a part are mended into it first.
- An access splits by part only under `Splits(T)`
  ([`Splits`](proofs.md#splits)): every token its content holds, at any depth,
  has a part. Otherwise a split is LUS4019.

```
count_zero = function (n: Natural = _, values: Pointer(Array(u64, n)), cells: ghost Array(u64, n) = _,
                       read: Access(values, cells, part = _) = _)
    -> (count: u64, at_most: count <= n, read) { ... };

same_cells = function (n: Natural = _, a: Pointer(Array(u64, n)), b: Pointer(Array(u64, n)),
                       x: ghost Array(u64, n) = _, y: ghost Array(u64, n) = _,
                       left: Access(a, x, part = _) = _, right: Access(b, y, part = _) = _)
    -> (equal: Decision(Equal(x, y)), left, right) { ... };

keep_half = function (n: Natural = _, values: Pointer(Array(u64, n)), cells: ghost Array(u64, n) = _,
                      half: Access(values, cells, part = 1/2) = _) { ... };

// data: a local array, with its whole access in scope
count_zero(values = data.pointer);             // takes all that is held, and gives it back
same_cells(a = data.pointer, b = data.pointer);    // one access answers twice: a half each, and both come back
keep_half(values = data.pointer);              // takes a half and keeps it
x = data[0];                               // the half that is left reads
mutable data[0] = 1;                           // error: `data` needs part 1 (LUS4019)
```

A request for part 1 that finds less is LUS4019, with where each part went:
"`data` needs part 1: 1/2 is here, 1/2 went to `keep_half` at line 8".

**Cutting and mending.** Where a request needs it, the checker cuts a token
that covers what is asked, and mends pieces that together cover it, with
nothing written, where [Decided arithmetic](proofs.md#decided-arithmetic)
proves the cover. A request for cells that nothing held covers is LUS4018.

- **By field.** An access to a record or a variant whose constructor is visible
  is one access for each field in the program, at the same part, and the shell
  ([Cells and paths](memory.md)). A request at a field cuts it, and a request
  at the record mends it. Asked `.Uninitialized`, it is cut, its fields of
  class `free` forgotten, and mended to `.Uninitialized`.
- **By range and by cell.** An access to an array is cut at an index into two
  ranges, `at_offset(at, from, count = k)`, and one cell is `at_cell(at, i)`
  ([Cells and paths](memory.md));
  [Decided arithmetic](proofs.md#decided-arithmetic) decides which piece a
  request falls in. Where it cuts, the checker states the laws of addresses and
  spells the content of each piece as [Cells and paths](memory.md) says.
- **By part.** An access of part `p` is **split** into two at the same
  address and content whose parts sum to `p`, and two parts are **joined**.
  An `Allocation`, a `Stake`, a `Device` and a `Seen` split and join the
  same way.

An address is a root and its steps: a field, a cell, a range, the bytes of a
cell. A request is answered by the token at a step above, cut down one step
at a time, or by the tokens at the steps below, mended one step at a time.

A step inside a cell asks its content as `.Initialized` of a value. Where it is
not, as `content_at(cells, i)` after a cut, the checker **opens** it: it
decides `Full` of it ([Decided arithmetic](proofs.md#decided-arithmetic)), from
a fact in scope, from `Filled` of the value the steps reach, or as a cell of an
array in hand, and takes the proof apart with this lemma of the prelude,
binding its three results in front of the statement and casting the access
along `same`:

```
public full_content_is_initialized_filled_value = function (T: Type = _, content: Content(T) = _, full: Full(content))
    -> (value: ghost T = _, filled: Filled(value), same: content == .Initialized(value)) { .. };
```

A content that is not known to be full is LUS4005.

A `Device` is cut by field into the `Device`s of the fields in the program,
with no shell, and mended from all of them at one part. A record with no
field in the program is not cut, since its mend would make a `Device` from
nothing. It is cut by range and by cell as an access is.

The pieces of a cut stay in scope with no name, and are mended where the whole
is asked. Mending a record gives back the content of its shell where each field
holds what that content has; otherwise it asks part 1
([Cells and paths](memory.md)).

**Opening.** A content, or a `tracked` value whose type leaves one constructor
by its indices (rule 5 of [Rules](theory.md#rules)), is opened for a request
where its constructor is visible and a field of it has the type former asked. A
token in a content is reached by cutting the access by field: every `tracked`
field comes out, scaled by the part of the access
([Cells and paths](memory.md)), and goes back where the whole is asked. A
`tracked` value is taken apart, as by a pattern ([`match`](syntax.md#match)),
and its other fields come into scope. Where the constructor is not visible the
request is LUS4022: "the access to the buffer is inside an `ArrayList`, which
only `array_list.lus` opens".

**Building.** A request that no candidate answers is built where its type is a
tuple type or leaves one constructor and that constructor is visible: each
`tracked` field is a request, and each erased field is found as an implicit
binder ([Application](syntax.md#application)). This is how the result of a
function and the kept part of a `Trade` are found. A value of class `linear` or
`tracked` whose constructor is not exported is never built, in any file
([Private constructors](#private-constructors)): such a request is LUS4018. A
type whose indices leave several constructors is neither opened nor built: the
program writes the `match` or the constructor.

**An address that is a `match`.** A request whose address is stuck on the
scrutinee of a `match`, directly, through an equation in scope, or through a
token in scope at such an address, is answered under each constructor of the
scrutinee, as in a branch ([`match`](syntax.md#match)). A scrutinee that is no
local with no definition is first bound with no name. A token whose type names
the scrutinee is cast along the hypothesis of the case. What the cases find is
taken apart in front of the statement by a `match` the checker writes; each
token comes into scope with the type every case gives it, and where the cases
differ, with the `match` of the scrutinee at each argument that differs, which
[Decided arithmetic](proofs.md#decided-arithmetic) reads as an atom.

```
pick = function (first: Pointer(u64), second: Pointer(u64), x: ghost u64 = _, y: ghost u64 = _,
                 left: Access(first, x, part = _) = _, right: Access(second, y, part = _) = _)
    -> (is_second: Decision(natural(x) < natural(y)),
        larger: Pointer(u64),
        same: Equal(larger, match is_second { .Yes { second } .No { first } }),
        left, right) { ... };

(larger) = pick(first = a.pointer, second = b.pointer);
value = larger.dereference;              // the access is found under each case: that of `b`, or that of `a`
```

**Where paths meet.** A token that the branches of a `match` must leave the
same ([`match`](syntax.md#match)) is asked at the end of each branch, and one
that differs is LUS4023. A token a loop carries is asked at each call and exit
at its carried type, with the parts the loop opened left open; where none
answers, the loop opens what differs ([`loop`](values.md#loop)).

**What the checker knows of the tokens it holds.** Five facts hold of the
tokens in scope. The checker states each by a call of the `tracked function`
of `memory.lus` that assumes it, which takes the tokens and gives them back
with the fact, right after the binding that brings the token into scope. A
fact is stated once for what it speaks of, in the scope its token comes into,
and not of a token reached only through a path, an access that `thaw` gave,
or a binder held at `ghost`.

| Declared | Of | The fact |
|---|---|---|
| `bounded` | an access | 1. Its part is at most 1: `PartLessOrEqual(part, 1)`. |
| `apart`, `held_ranges_do_not_overlap` | two accesses whose parts sum above 1, on ranges that are not empty | 2. Their ranges are apart: two whole accesses to two cells are at two addresses. |
| `agree` | two accesses at one address | 3. They hold the same content. |
| `below_frozen` | an access and the `Frozen` of its cell | 4. The part is below 1, and the access holds what the `Frozen` says. |
| `placed` | an access | 5. Its address is aligned for its type, is not null, and the cell ends below `2^64` ([Cells and paths](memory.md)). |

The first four hold of a cell of nonzero size: each declaration takes
`sized: NaturalLess(0, size(T))`.

```
public external bounded: tracked function (T: Type, at: Pointer(T), content: Content(T), part: Part,
                                      sized: 0 < size(T), access: Access(at, content, part = part))
    -> (access, fact: part <= 1);

public external apart: tracked function (
    T: Type = _,
    a: Pointer(T),
    b: Pointer(T),
    x: Content(T) = _,
    y: Content(T) = _,
    p: Part = _,
    q: Part = _,
    above: 1 < p + q = _,
    sized: 0 < size(T) = _,
    left: Access(a, x, part = p),
    right: Access(b, y, part = q),
) -> (left, right, fact: Not(Equal(a, b)));
```

`held_ranges_do_not_overlap` is the fact of two ranges of one array, proved
from `apart`: from `NaturalLess(j, natural_sum(i, m))` follows
`NaturalLessOrEqual(natural_sum(j, k), i)`.

A fact is a hypothesis of a hole only where the hole speaks of what it speaks
of: `placed` where the goal or a hypothesis not stated of a token mentions
`address`, `size`, `align` or `Aligned`; `bounded` and the part of
`below_frozen` where it mentions a `Part` or its operations; the others
everywhere. A goal that holds an unknown speaks of everything. A fact of two
tokens is stated only where a problem of
[Decided arithmetic](proofs.md#decided-arithmetic) or
[Decided equality](proofs.md#decided-equality) names what it speaks of in each
token: the addresses for `apart`, the starts and counts for
`held_ranges_do_not_overlap`, the contents for `agree`. It is not read of two
accesses inside two fields of one record, which are apart by their paths
([Decided equality](proofs.md#decided-equality)). A request at an address that
nothing ties to a second token reads no pair.

**`Frozen`.** `Frozen(at, content)` is a fact of class `ghost`: the cell at
`at` holds `content`, and a part of its access is gone for good.

```
public external Frozen: function (T: Type = _, at: Pointer(T), content: Content(T)) -> ghost Type;

public external freeze: tracked function (T: Type = _, at: Pointer(T), content: Content(T) = _, part: Part = _,
                                     access: Access(at, content, part = part) = _)
    -> Frozen(at, content);
```

`memory.freeze` takes any part of an access and gives the `Frozen`. That part
never comes back, so nobody writes, moves out of or ends the cell, and the
fact is copied to any number of readers and threads.

A request for an access that the call gives back as it took it is answered,
where no access answers, by a `Frozen` at that address: `thaw` of `memory.lus`
gives an access of a part below 1, cut as any access, and what comes back is
frozen again. `thaw` asks `Splits(T)` ([`Splits`](proofs.md#splits)). A request
that changes what it takes is not answered by a `Frozen` (LUS4018). A string
literal has its `Frozen` ([Literals](values.md#literals)), and so has
`.pointer` of a constant wherever the address is made
([Constants and keys](values.md#constants-and-keys)).

**Bytes.** An access to a cell is an access to its bytes
([Cells and paths](memory.md)). The checker goes between them by four moves of
`bytes.lus`:

- `as_bytes` gives, for the whole access at `at`, the access at
  `bytes_of(at)`, holding `content_bytes` of the content. Below part 1 the
  move is `as_full_bytes`, which asks `.Initialized(value)` and
  `Filled(value)`; otherwise it is LUS4019.
- `as_value` gives, for the access at `raw`, the access at `value_at(raw)`. It
  owes `Valid(T, bytes)`, `Kept(T, bytes, part)` ([`Valid`](proofs.md#valid))
  and `Aligned(T, raw)`, and the content is `from_bytes(valid)`, which is
  `value` where the bytes are `to_bytes(value)`. A failed `Kept` is LUS3005.
  `raw` may be a range of an array of bytes, cut first.
- `as_uninitialized` gives an empty cell for bytes all `.Uninitialized`, at
  part 1, owing `whole(layout(T))` and `Aligned(T, raw)`. A request that
  asks a cell `.Uninitialized`, a write among them, forgets its bytes first
  and takes this move.
- The way back takes a cell as its bytes by `as_bytes` and
  `bytes_of_value_at_is_itself`, so two cells of two types over the same
  bytes are a union ([Cells and paths](memory.md)). The checker states
  `bytes_keep_alignment` where it goes to the bytes.

A request at a narrower cell, `retype(U, at)`, is the same move at the first
`size(U)` bytes, by `prefix_is_retype` and `bytes_of_retype_is_prefix`; a
program that does it brings `std.bytes` into scope (LUS4018 otherwise).

**The moves of the checker.** Each thing the checker does to a token is a call
it writes of a `tracked function`, so it is counted as any call, and what the
library assumes of memory is in the types of those declarations
([Principle](README.md#principle)). The cell of a local, the address of a
field, the cut and mend of a record by field with its `Shell`, and an empty
cell of a some-type at its full type ([Cells and paths](memory.md)) are built
in.

| Declared | What the checker does with it |
|---|---|
| `forget`, `forget_at` | forgets a content of class `free`, in a cell and at an index of an array ([Cells and paths](memory.md)) |
| `spread`, `gather` | goes between `.Uninitialized` of an array and `[.Uninitialized; n]`, whole access only |
| `split_part`, `join_part` | splits an access by part under `Splits(T)`, and joins two parts |
| `split_allocation`, `join_allocation` | the same for an `Allocation` |
| `split_stake`, `join_stake`, `open_permanent` | the same for a `Stake`, and opens with a `Permanent`; of `invariant.lus` ([Invariants](concurrency.md#invariants)) |
| `split_device`, `join_device`, `cut_device`, `mend_device`, `as_cell_device`, `as_array_device` | the moves of a `Device`; definitions of `device.lus` |
| `split_seen`, `join_seen` | the same for a `Seen`; of `atomic.lus` ([Atomics](concurrency.md#atomics)) |
| `cut`, `mend` | cuts an access to an array by range, and mends it |
| `as_cell`, `as_array` | goes between an array of one cell and that cell |
| `as_bytes`, `as_full_bytes`, `as_value`, `as_uninitialized` | goes between a cell and its bytes; of `bytes.lus` |
| `freeze`, `thaw` | makes a `Frozen`, and reads through one |
| `bounded`, `apart`, `held_ranges_do_not_overlap`, `agree`, `below_frozen`, `placed` | states the five facts |
| `offset_of_offset`, `cell_of_offset_range_is_shifted_cell` | states two laws of addresses where it cuts ([Cells and paths](memory.md)); a program calls the third, `offset_whole` |

A move is written in front of the statement whose request asks it, after
the calls bound in front of the statement that gave the tokens it moves. A
statement moves a token of an array once at one place: two requests of one
statement that would need it moved twice ask cells in common, and the second
has the error it has with no move, with a note that says so.

## Traits and instances

A trait is a `type` with one constructor, over the type it constrains, which
the library leaves with no name ([Inductive types](syntax.md#inductive-types)).
Its relations and laws are fields of class `ghost`, left out and found; its
operations are fields of function type; a type it fixes is a field whose
type is a sort. An **instance** is a value of the trait, `.(...)` where the
trait is expected and `Order(u64).(...)` where nothing gives it. Two instances
at one type are two values, and the call says which one runs: there is no
coherence rule and no instance search.

**The traits of operations.** The prelude declares one trait for each
operation:

```
public Order = ghost type (T: Type) {
    public (
        Less: function (a: T, b: T) -> proposition Type,
        LessOrEqual: function (a: T, b: T) -> proposition Type = function (a, b) { Not(Less(b, a)) },
        irreflexive: function (a: T, less: Less(a, a)) -> Empty,
        transitive: function (a: T, b: T, c: T, ab: Less(a, b), bc: Less(b, c)) -> Less(a, c),
        trichotomy: ghost function (a: T, b: T) -> Comparison(Less(a, b), a == b, Less(b, a)),
        to_less_or_equal: function (a: T, b: T, no_less: Not(Less(b, a))) -> LessOrEqual(a, b),
        from_less_or_equal: function (a: T, b: T, at_most: LessOrEqual(a, b)) -> Not(Less(b, a)),
    ),
};

public DecidableOrder = free type (T: free Type) {
    public (
        order: Order(T),
        decide: function (a: T, b: T) -> Comparison(order.Less(a, b), a == b, order.Less(b, a)),
    ),
};

public DecidableEquality = free type (T: free Type) {
    public (decide: function (a: T, b: T) -> Decision(a == b)),
};

public Addition = type (T: Type) {
    public (
        Owes: function (a: T, b: T) -> ghost Type = function (a, b) { Unit },
        sum: function (a: T, b: T, owes: Owes(a, b) = _) -> T,
    ),
};
```

- A relation field writes `-> proposition Type`
  ([Conversion and equality](theory.md#conversion-and-equality)). A trait with
  an operation that runs is `free type`: in the program it is its code
  addresses.
- `trichotomy` says which of the three holds, with its proof, and computes,
  so a proof splits on two values with no classical module. `Comparison` of
  the prelude is its answer, a `free type` whose tag runs.
- `decide` of `DecidableOrder` takes no token, so it is a term: it runs
  under `constant`, stands in a type, and a proof may call it.
- `Subtraction`, `Multiplication`, `Division` and `Remainder` have the shape of
  `Addition`, with `difference`, `product`, `quotient` and `remainder`. The
  class of a field is computed at the instance (rule 2 of
  [Rules](theory.md#rules)): the `sum` of `Addition(Natural)` is erased and
  that of `Addition(u64)` runs.
- `PartialOrder` of the prelude is an order that is not total, with
  `LessOrEqual` defaulting to `Or(Less(a, b), a == b)`.

A law that an instance writes `_` is a hole, decided by
[Decided arithmetic](proofs.md#decided-arithmetic) under its parameters.

**The table.** For a number of the language the checker has a fixed table of
instances, as it has a table of operators ([Operators](values.md#operators)):

| Number | Traits the table gives | Instances |
|---|---|---|
| `Natural`, `Integer` | `Order`, and the five traits of arithmetic | `order_of_natural`, `addition_of_natural`, …, `remainder_of_integer` of the prelude |
| `Part` | `Order`, `Addition`, `Multiplication` | `order_of_part`, `addition_of_part`, `multiplication_of_part` of `memory.lus` |
| the eight integer types | `DecidableOrder` and the `Order` inside it, `DecidableEquality`, and the five traits of arithmetic | `order_of_fixed_integer`, `decidable_order_of_fixed_integer`, `decidable_equality_of_fixed_integer`, `addition_of_fixed_integer`, `subtraction_of_fixed_integer`, `multiplication_of_fixed_integer`, `division_of_fixed_integer`, `remainder_of_fixed_integer` of `fixed_integers.lus` |
| `f32`, `f64` | `Addition`, `Subtraction`, `Multiplication`, `Division` | `addition_of_float`, `subtraction_of_float`, `multiplication_of_float`, `division_of_float` of `floats.lus` |
| `Pointer(T)` | none: its `==` decides the equality of two numbers | |

- At `Natural`, `Integer` and `Part` an instance is a constant. At the
  integer types it is a function of the keys `sign` and `width`, and at the
  floats of `precision`; the table applies it to the keys of the type,
  closed or open.
- Each instance owes what its operator owes ([Operators](values.md#operators)).
  At an integer type `Less` and `LessOrEqual` are those of the numbers, and
  `decide` is at most two comparisons.
- The table fills a binder whose type is one of these traits at a number of
  the table, a key or an erased binder, after unification and before a
  default; where the number is still open, at the end of the definition.
  Elsewhere the binder is given or takes its default. A trait a program
  declares is never filled by the table.

**A function of a trait** takes the instance as a key,
`decidable_order: constant DecidableOrder(T)`
([Constants and keys](values.md#constants-and-keys)). It is compiled once per
instance, and every call through a field of it is direct. The prelude has one
for each operation, `Less`, `LessOrEqual`, `sum`, `difference`, `product`,
`quotient`, `remainder`, and `minimum` and `maximum` over a `DecidableOrder`:

```
public Less = function (T: Type = _, order: constant Order(T) = _, a: T, b: T) -> proposition Type { order.Less(a, b) };

public minimum = function (T: free Type = _, decidable_order: constant DecidableOrder(T) = _, a: T, b: T) -> T {
    match decidable_order.decide(a, b) {
        .Less { a }
        .Equal { a }
        .Greater { b }
    }
};
```

Where the table fills the instance, each is the operation of the number:
`Less(i, count)` is `i < count`, and `minimum` at an integer type is one
`min` instruction, whose equation a tuple pattern names, `(minimum = m, same
= e) = minimum(a = x, b = y);`. An instance the program passes is read by its
field, `order.Less(a, b)`. The binder names of a field's type are what a call
through it writes.

`orders` and `decidable_orders` of `std` build instances from instances
(`list`, `pair`, `by_key`, `reversed`, `from`, `equality`, `partial`), each
proving its laws from those of its parts; what they give at a key is a value
form, usable as an instance
([Constants and keys](values.md#constants-and-keys)). A comparison that reads
through addresses takes tokens, so it is an action ([Lambdas](#lambdas)) and
runs in code only; the prelude names its type `InPlaceDecider(T, order)`.

**A trait with a type in it.** `Allocator` chooses the type of its instances,
`Instance`, and three formers over one: `State(instance)`, what a program holds
to reach it, `Owned(instance, at, part)`, the right to free a cell it gave, and
`Fits(T)`, what it asks of the type of a cell. Its operations have the types of
the externals of
`memory.lus` with these in the place of `Heap`, `Allocation` and `Unit`:

```
public Allocator = free type {
    public (
        Instance: ghost Type,
        State: function (instance: Instance) -> linear Type,
        Owned: function (instance: Instance, T: Type = _, at: Pointer(T), part: Part) -> tracked Type,
        Fits: function (T: Type) -> ghost Type,
        allocate: function (T: linear Type, instance: Instance, state: State(instance), fits: Fits(T))
            -> (
                state,
                made: Option((at: Pointer(T), access: Access(at, .Uninitialized), allocation: Owned(instance, at, 1))),
            ),
        allocate_array: ...,
        resize: ...,
        deallocate: function (
            T: linear Type = _,
            instance: Instance,
            state: State(instance),
            at: Pointer(T),
            access: Access(at, .Uninitialized) = _,
            allocation: Owned(instance, at, 1) = _,
        ) -> (state),
        deallocate_array: ...,
        split: tracked function (
            instance: Instance,
            T: Type,
            at: Pointer(T),
            p: Part,
            q: Part,
            allocation: Owned(instance, at, p + q),
        ) -> (left: Owned(instance, at, p), right: Owned(instance, at, q)),
        join: ...,
        leak: tracked function (instance: Instance, T: Type, at: Pointer(T), part: Part, allocation: Owned(instance, at, part)),
        plain: function (instance: Instance, T: Type = _, at: Pointer(T), part: Part, plain: NoMask(T))
            -> NoMask(Owned(instance, at, part)) = _,
        objective: function (instance: Instance, T: Type = _, at: Pointer(T), part: Part) -> Objective(Owned(instance, at, part)) = _,
        splits: function (instance: Instance, T: Type = _, at: Pointer(T), part: Part) -> Splits(Owned(instance, at, part)) = _,
        shallow: function (instance: Instance, T: Type = _, at: Pointer(T), part: Part)
            -> depth(Owned(instance, at, part)) < .Successor(depth(T)) = _,
        objective_instance: Objective(Instance) = _,
        home: function (here: Unit) -> Instance,
    ),
};

public malloc: Allocator = .(
    Instance = Name,
    State = HeapState,
    Owned = HeapAllocation,
    Fits = HeapFits,
    allocate,
    allocate_array,
    resize = resize_array,
    deallocate,
    deallocate_array,
    split = heap_split,
    join = heap_join,
    leak = heap_leak,
    home = function (here) { heap_instance },
);
```

- `malloc` is a value form, a constructor applied to names, so it is no
  action: `memory.malloc.Owned` reduces in a type, and a type that takes an
  instance stands in a type (rule 6 of [Rules](theory.md#rules)).
- A state is of class `linear`; `malloc`'s is a `Heap`, a token, which stands
  where `linear Type` is asked (rule 2 of [Rules](theory.md#rules)). A binder
  `state: A.State(instance)` with `A: constant Allocator` is a token or a value
  by the key a call fixes: a token is found where the call ends
  ([Application](syntax.md#application)), and a value is written.
- `home` gives the instance where a type names none. `plain`, `objective`,
  `splits`, `shallow` and `objective_instance` are laws, which an instance
  leaves out and a hole decides.
- `Owned` has a part, and `split` and `join` are its moves, so `Splits` holds
  of it, by the law `splits` ([`Splits`](proofs.md#splits)): `A.Owned` is a
  field of a variable, which only a fact in scope answers for. The `Owned` of two allocators are two
  formers, and a token over another keeps its constructor private
  ([Private constructors](#private-constructors)).

A type may take an instance as a parameter with a default, and the instance
is then in its type at no cost: `ArrayList(T, items, A: Allocator =
memory.malloc, instance: A.Instance = A.home(.()))`. A function that
mentions `A` only in types takes it erased, `A: ghost Allocator`; one that
calls through it takes it as a key, `A: constant Allocator`, so the calls
are direct. `A.State(instance)` does not determine `A`, which takes its
default or is given by name.

**A trait with a token for each value.** Where each value of the type has a
right of its own, as each open file of `Stream(Descriptor)` of
`stream.lus`, a field of the trait gives the type of that right,
`Open: function (stream: T, waits: Waits) -> tracked Type`, found from the
type of the operations, and each operation takes the right of its value and
gives it back. A call through a field of the key stands in a type (rule 6 of
[Rules](theory.md#rules)).

## References

- Pulte et al., *CN: Verifying Systems C Code with Separation-Logic
  Refinement Types*, POPL 2023; Fromherz et al., *Steel: Proof-Oriented
  Programming in a Dependently Typed Concurrent Separation Logic*, ICFP 2021;
  Jacobs et al., *VeriFast: A Powerful, Sound, Predictable, Fast Verifier for
  C and Java*, NFM 2011. [The search for tokens](#the-search-for-tokens).
- Jung et al., *Iris from the Ground Up: A Modular Foundation for Higher-Order
  Concurrent Separation Logic*, JFP 2018.
  [The search for tokens](#the-search-for-tokens).
- Austral and Clean. Tokens with no garbage collector.
