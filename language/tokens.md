# Tokens

## Private constructors

A resource (`ArrayList`, `Stack`, `Thread(R)`) or a token (`Effects`, `Access`,
`Allocation`) is a type that is used once, of class `linear` or `tracked`
([Classes](theory.md#classes)), by declaration or by a field, and whose
constructor is not reachable: it is `external`, or its constructor is not
exported. So every value of it outside its module comes out of a function of
its module, and lands in a binder that the function's type controls. A module
declares such a type `linear type` or `tracked type` with a private constructor
([Inductive types](syntax.md#inductive-types)). Inside its module the
constructor is written, or built by the search
([Building](#the-search-for-tokens)), as any other. Outside its module it is
never written and never built: written there, it is a constructor that is
not exported ([Modules and visibility](syntax.md#modules-and-visibility)).

What is copied, what is used once and what is erased is the class of a type
([Classes](theory.md#classes)). What a function gives back is its result
([Functions](syntax.md#functions), The result). What a lambda may capture is
[Functions](syntax.md#functions), Lambdas, and a call that is no term is rule 6
of [Rules](theory.md#rules).

## The search for tokens

This section says how the checker finds a token and what it does to the
tokens in scope to answer. What an `Access` is, and what a read and a write
ask of it, is [`Access`](memory.md#access).

**A request.** A binder declared `tracked` that a call, a constructor, a tuple
value or a call of a loop leaves out is found
([Application](syntax.md#application)). Its type, with the arguments the call
fixes and the others unknown, is a **request**. The result of a function, an
invariant of a loop, a token a loop takes at each call and exit, and the end of
a branch ask the same way ([Functions](syntax.md#functions),
[`loop`](values.md#loop) and [Where paths meet](syntax.md#where-paths-meet)). A
found binder written by name, `access = mine`, is answered by that token alone;
one written as a constructor, `nodes = .Prepend`, by the value it builds, whose
`tracked` fields are requests.

**Candidates.** The candidates of a request are the `tracked` values in scope,
named or not, and the `tracked` fields that opening lets out (below): those of
a local that holds a record, at any depth, where the constructor of the record
is visible ([Modules and visibility](syntax.md#modules-and-visibility)) or it
is a tuple; those of a `tracked` value whose type leaves one constructor; and
those of the contents of the accesses in scope, at any depth. A token in the
value of a loop, `done = loop name { ... };`, is a field of `done`. A binder
held at `ghost` is no candidate: it has no token to give.

**Facts.** A **fact** is a value of a declared former of sort `ghost Type`: an
`external` with no constructor to build it, as `Frozen`, `Invariant`,
`Permanent`, `Exposed`, `In`, `Acquires` and `Releases` of the library.

- A binder left out whose type is a fact is answered by a fact of that type in
  scope: an erased variable, a field of one, or a fact a statement left with
  no name. The search compares the arguments the request fixes, as below, and
  unifies those it leaves open.
- Finding a fact uses nothing: a fact is copied.
- A fact a statement leaves with no name stays in scope.
- Two facts that answer and do not convert are LUS4020.

A proposition of a call is answered by a hypothesis in scope
([Application](syntax.md#application)).

**The search.** The **head** of a request is what its type reduces to at its
head: a declared former, the former of a `type`, a type variable such as
`inner: P`, a projection that does not reduce, such as `A.Owned` of an
allocator `A` that is a key, or a `match` or a statement that waits on a
variable; two heads are one where they convert. A request is a type, and one
that computes to no former is answered as any other. A type that opens to
such a `match` through a call of a definition, as `May(waits, thread)` whose
body is a `match` on `waits`, is read at the last such call, whose arguments
are the request's; a `match` written in the type itself is compared whole,
and waits where its scrutinee is open. A type that waits on an unknown
waits for it (Where the search runs). A candidate **answers** a request when
it has the request's head and each argument the request fixes is proved the same as
its own: by conversion, then by [Decided equality](proofs.md#decided-equality),
whatever the type of the argument. The arguments the request leaves **open**,
a binder the same call leaves out or a `_` of the signature, wholly or in
part, as `.Prepend(item, _)` or a tuple type `(left: P, right: Q)` that names
such binders, are then found by unifying the request with the candidate
argument by argument, in order, so an argument whose type names an earlier one
is unified after it. An argument that names such a binder anywhere in it is
open, never compared: what is bound after the statement begins has no proof
in front of it. A candidate whose argument has another former, or is no tuple
type where one is asked, does not answer, and neither does one whose argument
is a `match` that waits, every branch of which has another former: it has
another at every value of what it waits on, read as rule 5 of
[Rules](theory.md#rules) reads such a `match`. One that unification cannot
tell yet, as a call that waits on no such `match`, or a `match` one branch of
which may be what is asked, answers as well, so the call names the token it
means. Then:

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

**The address.** Where the former of a request has a binder of type
`Pointer(_)`, the first such argument is its **address**, and the address
chooses the candidate. The rest is found from it. The type of a binder is
read at the request's arguments before it, as are the binders of the part and
the content: with `F(T: Type, x: T)`, `F(Pointer(u64), p)` has its address at
`p`, as `G(p)` of `G(x: Pointer(u64))` has, and a binder whose type waits on
an unknown waits for it where its argument is fixed. An address the request
leaves open chooses nothing: it is found as any argument left open, from
the candidates whose other arguments answer, which must stand at one
address, or it is LUS4020. A candidate at an address of another allocation
than the one asked is apart from it, whatever its type
([Addresses](memory.md#addresses)). For each other candidate the
checker asks whether its address is the same as the one asked or apart from it
([Decided equality](proofs.md#decided-equality)):

- where a budget keeps one candidate from being decided, the request is not
  answered, whatever is known of the others
  ([Limits](errors.md#limits)), so a larger budget never changes the answer;
- otherwise one proved the same answers, whatever is known of the others;
- one proved apart does not;
- where none is proved the same, one above what is asked is cut down to it,
  and those below it, or holding some of its cells, are mended into it
  (Cutting and mending, below), whatever is known of the others where those
  so placed cover what is asked: a token holds its cells at its part whoever
  else holds some, so the others give nothing and take nothing. Where they do
  not cover it, one neither proved the same, apart, nor in one of those
  places is LUS4008, with the counterexample of
  [Decided arithmetic](proofs.md#decided-arithmetic);
- where all are proved apart, there is no access (LUS4018).

A request that fixes the content compares it with the content of that
candidate as it compares any argument; a failure is LUS3002. Where a
request asks a cell empty, the search forgets its content first, as
[Forgetting](memory.md#forgetting) says. A token with no address is found by the
arguments its request fixes: a `Stake` by its name, a `Heap` by its type. Two
tokens whose types are definitions over one former, as `Count` and `Handle` of
`arc.lus` over `Own`, are told apart by the arguments that differ; a request
that leaves those open is answered by both (LUS4020).

**Where the search runs.** A request is answered where its statement stands,
with the hypotheses in scope there, so its goals of
[Decided arithmetic](proofs.md#decided-arithmetic) and
[Decided equality](proofs.md#decided-equality) are decided there. A request
that mentions an unknown that is no open argument of its call waits for the end
of its statement. There it is answered where exactly one token, as it stands,
answers it, and that answer fixes the unknown. Where none or several do and the
unknown is a binder left out whose default is not given yet, nothing in the
statement fixed it, so the default is given
([Application](syntax.md#application), Defaults), and the request is answered
once it is fixed, as where it stands, its moves in front of its statement;
several that answer it then are LUS4020. Where none or several do and nothing
fixes the unknown, it is LUS2002. A binder left out whose type is not known where the search runs,
as `state: A.State(instance)` while the default of `A` has not come in, is a
request only once its type is a token's: it is answered then, where it stood,
as above, and where its type holds no token it is a binder left out as any
other, which its default fills. A call bound in front of its statement is a statement of its own
([Blocks](syntax.md#blocks)), and so is the scrutinee of a `match`
([`match`](syntax.md#match), The scrutinee). In one call a request that exactly one candidate
answers is taken first, and this repeats until no request is left that one
candidate answers; the rest are then answered as above. A request taken after
another of its call is answered after the moves of that one, which stand in
front of the statement: it finds the tokens as those moves left them, and what
they stated is in scope for its goals. Among the requests
taken, a request of a fixed part takes its part before a request of the call
at a field or a cell of the same token cuts it.

**Where the hypotheses contradict.** Where the hypotheses in scope contradict
([Decided holes](proofs.md#decided-holes), Contradiction), no value reaches
the statement, and the search does nothing there: decided equality would prove
any two addresses one. A request there is answered by the contradiction, a
value of every type, and so is each argument it leaves open that the token
would have fixed; it takes no token. The end of a path whose hypotheses
contradict, by its branch's own or by the scope's around it, is reached by no
value: it leaves no token and is asked none, as one of a constructor that does
not fit ([A branch that contradicts](syntax.md#match)), and the path ends there
with what it holds. A meeting no path of which a value reaches is reached by
no value itself: nothing leaves it and nothing is asked at it, and beside its
value it gives a value of `Empty`, which each path gives by its own
contradiction, so what follows it in its block stands where the hypotheses
contradict. This is asked only where it would change what is done: where no
token answers, where one is in doubt, where an address is proved the same by
no more than decided equality, at an end of a meeting where a token is in
scope, and at the end of a body where a token would be left. Nothing is said
of it, as nothing is said of a branch for a constructor that does not fit.

**A request that waits.** A request whose token is found, but whose part the
deciders cannot compare yet with the part asked, the same or less, because a
hypothesis they read holds an unknown not fixed yet, waits for that unknown,
and is answered once it is fixed, as where it stands: its moves stand in front
of its statement, whatever was written after it. A later request that the
token it waits for could answer, at an address not proved apart, reads what
it takes, so it presses it where it stands: the equations it waits on are
unified as a last step ([Unification](syntax.md#unification)) and the
defaults it waits on are given, and only where that fixes nothing does the
later request wait for it. A request that waits for the end of its
statement on a default is pressed as that end answers it (Where the search
runs): a token as it stands that alone answers it fixes the binder first,
and the default is given only where none or several do. A request whose
type is not known yet holds so whatever its type may come to, and a call
whose callee's type is not known yet holds so whatever its requests may come
to: a later request presses it, and waits where the type is still not fixed.
So the requests at one token are answered in the order they are written. Where
paths meet, what each path leaves is read there, so a request on it that
waits is pressed the same way, and where the unknown is still not fixed
the error is LUS2002 for that unknown, where it was left out, as where the
definition ends ([Unification](syntax.md#unification)); where it is fixed
and the part asked is more than is held, LUS4019 at the request.

```
big = at_most(n = _, sized = sized, p = p);   // `half_of(?n) <= p`: `?n` is fixed where the definition ends
keep(at = at, p = 1/3);                       // needs `1/3 < p`, which `big` gives then: waits, and splits `h` then
(left = _, x = 0)                             // reads what `keep` takes: presses it, and takes the rest
```

**What a request takes.** A token whose type has a part is taken by part; one
with no part is taken whole.

- A request whose part is fixed, by a literal or by a binder the call writes
  or another argument fixes, takes `q` of a held `p` where
  [Decided arithmetic](proofs.md#decided-arithmetic) proves `q <= p`. Where
  they are equal it leaves nothing; otherwise it leaves the part `r` with
  `r + q == p`, the one part that sums so, which the split of the former's
  `Fractional` instance takes as `p` written `r + q`. That part is
  `part_rest(p, q, below)` of `memory.lus`, given the proof `below` of
  `q < p`, which conversion reads as `p` less `q`. A part has no `-`: there
  is no rest without that proof. A write asks 1.
- A request whose part is open, `part = _` or a binder only the token fixes,
  takes all that is held. Several open requests that one token answers in one
  call take, in the order of the callee's binders, each a half of what the
  ones before it left, and the last all that is left: two take 1/2 and 1/2
  of what is held, three 1/2, 1/4 and 1/4, and `k` take `1/2`, ..., `1/2^(k-1)`
  and `1/2^(k-1)`.
- One access answers requests at its address and at steps below it. An open
  request at a field and one at the whole record take a half each: the
  record takes one half whole, and the field is cut from the other. A request
  at a step below waits for the one above it, and a piece in scope at or
  below its address answers it first.
- Parts of one address are joined when more is asked than one has; pieces
  cut from a part are mended into it first.
- A token is split by part only where its content may be split
  ([`Splits`](proofs.md#splits)); otherwise a split is LUS4019.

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

**The moves.** Each thing the checker does to a token is a call it writes of a
`tracked function` of the library, so it is counted as any call, and what the
library assumes of memory is in the types of those declarations
([Principle](README.md#principle)). The checker finds the function through an
instance of a trait of `memory.lus` at the former of the token: from the table
of instances ([Traits and instances](#traits-and-instances)), or a fact in
scope. There is one trait for each kind of move:

- **`Fractional(Token)`**: `split` and `join`, over the token as a function
  of its part alone, `function (part) { Access(at, content, part = part) }`,
  as Iris's `Fractional` is of a predicate with its other arguments fixed.
  `split(p, q, whole)` gives the parts `p` and `q` of a token of part
  `p + q`, and `join` is the converse: the two ways of one law. An
  instance's binders are the former's but its part, then what it asks, as
  `splits: Splits(T)` of an access. A token is split and joined by part only
  where its former has an instance. So [`Splits`](proofs.md#splits) holds of
  a former exactly where it has one, and a cut below part 1 scales each
  `tracked` field whose former has one ([The cut](memory.md#the-cut)). A
  program's own token with a part, as a `Lease(at, part)` with an instance,
  splits as `Access` does. An instance is a definition where the former has
  its two moves: a record of two tracked lambdas over them, as
  `fractional_of_device` is. Its lambdas capture the instance's binders by
  the rules of [Functions](syntax.md#functions), so a binder of a type
  variable's values is captured only under `Capturable`. A field of a key record whose type is
  `Fractional` at a sibling field, as `fractional` of an `Allocator` at
  `A.Owned`, is the instance at that field.
- **`Forgettable(Token)`**: `forget`, over the token as a function of its
  cell's type, address and content: a content of class `free` becomes
  `.Uninitialized`.
- **`Freezable(Token, Fact)`**: `freeze` and `thaw` (below), over the token
  and its fact as functions of the cell's type, address and content, and
  the token's part. The fact a request that only reads is answered by is
  the one the instance at the former asked names.
- **`Divisible(Token)`**: the cut by field with no shell and its mend, over
  the token as a function of its cell's type, address and part. What a cut
  gives is the token at the address of each field in the program, a tuple
  the fields of the record decide, which no field of an instance can state
  for every record: so the trait has no field, the checker writes the cut and
  the mend as it does for an access, and an instance is the assumption that
  its former is so cut. Only `memory.lus` writes its constructor, so an
  instance elsewhere is an `external`.
- **`Shelled(Token)`**: the cut by field with a shell, and its mend, of a
  former other than `Access` whose token holds the content of its cell,
  over the token as a function of its cell's type, address, content and
  part. The token is cut as an access is, into the token of the family at
  each field in the program, the `tracked` fields of the content and a
  `Shell` that names the family: the shell keeps what no field gives, the
  erased fields of the content, so the mend gives the content back whole,
  as an access's does, and gives a token of the family the shell names.
  The trait has no field and an instance elsewhere is an `external`, as
  `Divisible`'s. A token with no content leaves nothing for a shell, and
  its cut is `Divisible`'s. The cut of an `Access` by field, and its mend
  with the shell, are built into the checker
  ([What is built in](memory.md#what-is-built-in)), with no instance: the
  family of a `Shell` is the access's where none is written.
- The cut of an array by range and by cell, and its mend.

A token holds no more than its type where its former is declared to have one
value ([What a type is made of](theory.md#what-a-type-is-made-of)); the mend
uses it. A move is written in front of the statement whose request asks it,
after the calls bound in front of the statement that gave the tokens it
moves. A statement cuts a token of an array once at one place. Where two
requests of one statement ask cells in common, each with an open part, the
token is split by part first and each half is cut once. Where one of them
needs the whole of a cell the other asks, the second has the error it has with
no move, with a note that says so.

**Cutting and mending.** Where a request needs it, the checker cuts a token
that covers what is asked, and mends pieces that together cover it, with
nothing written, where [Decided arithmetic](proofs.md#decided-arithmetic)
proves the cover. A request for cells that nothing held covers is LUS4018.

- **By field.** An access to a record or a variant whose constructor is visible
  is cut where a request asks a field, and mended where a request asks the
  record. What the cut gives and what the mend gives back is
  [A record in a cell](memory.md#a-record-in-a-cell). Where a request asks the record empty, the
  access is cut, each field is forgotten ([Forgetting](memory.md#forgetting)), and the pieces are mended to
  `.Uninitialized`.
- **By range and by cell.** An access to an array is cut at an index into two
  ranges, and into one cell ([At an index](memory.md#at-an-index));
  [Decided arithmetic](proofs.md#decided-arithmetic) decides which piece a
  request falls in. The address and the content of each piece are as
  [At an index](memory.md#at-an-index) says, and their laws are rules of
  computation of `memory.lus`
  ([Conversion and equality](theory.md#conversion-and-equality)). The
  pieces that together cover what is asked are mended in the order of
  their addresses. A range held that holds some of the cells asked and
  others is cut at the edges of what is asked, and its piece inside is
  mended with the others; where Decided arithmetic does not decide on
  which side of an edge it starts or ends, the request is LUS4008, with the
  counterexample.
- **By part.** A token of part `p` is **split** into two at the same address
  and content whose parts sum to `p`, and two parts are **joined**, through
  the instance of `Fractional` of its former.

An address is a root and its steps: a field, a cell, a range, the bytes of a
cell. A request is answered by the token at a step above, cut down one step
at a time, or by the tokens at the steps below, mended one step at a time.

A step inside a cell asks its content as `.Initialized` of a value. Where it is
not, as `content_at(cells, i)` after a cut, the checker **opens** it: it
decides `Full` of it ([Decided arithmetic](proofs.md#decided-arithmetic)), from
a fact in scope, from `Filled` of the value the steps reach, or as a cell of an
array in hand, and casts the access to `.Initialized` of a value with no name.
A content that is not known to be full is not opened: its goal `Full` fails
([Contents](proofs.md#contents)).

A former whose cut by field has no shell, as `Device`, is cut through its
instance of `Divisible` into the tokens of its fields in the program and
mended from all of them at one part. A
record with no field in the program is not cut by it, since its mend would
make a token from nothing.

The pieces of a cut stay in scope with no name, and are mended where the whole
is asked ([The mend](memory.md#the-mend)).

**Opening.** A content, or a `tracked` value whose type leaves one constructor
by its indices (rule 5 of [Rules](theory.md#rules)), is opened for a request
where its constructor is visible and a field of it, at any depth, has the type
former asked. A token in a content is reached by cutting the access by field:
every `tracked` field comes out, scaled by the part of the access
([The cut](memory.md#the-cut)), and goes back where the whole is asked. A
`tracked` value is taken apart, as by a pattern ([`match`](syntax.md#match)),
and its other fields come into scope. A value that holds tokens is opened only
where its constructor is visible: elsewhere the request is LUS4022, "the
access to the buffer is inside an `ArrayList`, which only `array_list.lus`
opens".

**Building.** A request that no candidate answers is built where its type is a
tuple type, or leaves one constructor by its indices and that constructor is
visible: each `tracked` field is a request, and each erased field is found as
an implicit binder ([Application](syntax.md#application)). This is how the
result of a function and the kept part of a `Trade` are found. A value of class
`linear` or `tracked` whose constructor is not exported is never built outside
its module ([Private constructors](#private-constructors)): such a request is
LUS4018 there. A type whose indices leave several constructors is neither
opened nor built: the program writes the `match` or the constructor.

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

Where paths meet, a token is asked at the end of each path as
[Where paths meet](syntax.md#where-paths-meet) says.

**What the checker knows of the tokens it holds.** Five facts hold of the
tokens in scope, and are hypotheses of every hole. The library states each as
a `tracked function` that assumes it, which takes the tokens and gives them
back with the fact, and declares it by its role ([Roles](library.md#roles)).
The checker calls it as a look ([A look](#a-look)) where a hole reads what the
fact speaks of: [Decided arithmetic](proofs.md#decided-arithmetic) states the
first and the fourth where it reads the part of an access, and the fifth where
it reads the number of its address; [Decided equality](proofs.md#decided-equality)
states the second of two accesses whose addresses it holds equal, and the third
where it reads the content of one of two accesses at one address, or where
their addresses are one. A fact of one token is stated of any token held in
the program, a fact of two of two tokens no statement before the hole's took,
and none of a binder held at `ghost`. A premise, `sized` or `above`, is one
the checker computes: where it does not compute to a type of one value, the
fact is not stated, and a program that holds it calls the function itself.

| Of | The fact |
|---|---|
| an access | 1. Its part is at most 1. |
| two accesses whose parts sum above 1, on ranges that are not empty | 2. Their ranges are apart: two whole accesses to two cells are at two addresses. |
| two accesses at one address | 3. They hold the same content. |
| an access and the `Frozen` of its cell | 4. The part is below 1, and the access holds what the `Frozen` says. |
| an access | 5. Its address is aligned for its type, is not null, and the cell ends below `2^64` ([Addresses](memory.md#addresses)). |

The first four hold of a cell of nonzero size: each asks
`sized: 0 < size(T)`. Two accesses inside two fields of one record
are apart by their paths ([Decided equality](proofs.md#decided-equality)).

**`Frozen`.** `Frozen(at, content)` of `memory.lus` is a fact
([Facts](#the-search-for-tokens)): the cell at `at` holds `content`, and a part
of its access is gone for good. Its former's instance of `Freezable` gives
`freeze` and `thaw`.

`freeze` takes any part of an access and gives the `Frozen`. That part never
comes back, so nobody writes, moves out of or ends the cell, and the fact is
copied to any number of readers and threads.

A request for an access that the call gives back as it took it is answered,
where no access answers, by a `Frozen` at that address: `thaw` gives an access
of a part below 1, cut as any access, and what comes back is frozen again
where the call's statement ends, a call bound in front of its statement being
a statement of its own ([Blocks](syntax.md#blocks)), and on each path that
leaves the statement before it ends
([Where paths meet](syntax.md#where-paths-meet), The end of a path).
`thaw` asks [`Splits`](proofs.md#splits) of the cell's type. A request that
changes what it takes is not answered by a `Frozen` (LUS4018). The `Frozen` of
a string literal and of `.pointer` of a constant is
[Literals](values.md#literals) and
[Constants and keys](values.md#constants-and-keys).

**Bytes.** An access to a cell is an access to its bytes
([Bytes](memory.md#bytes)). The checker goes between them by the moves of
`bytes.lus`, in front of the statement that asks:

- To the bytes, the whole access at `at` gives the access at the bytes of
  `at`, holding the bytes of the content. Below part 1 it asks that the
  content is `.Initialized(value)` with `Filled(value)`; otherwise it is
  LUS4019.
- From bytes to a value, the access at `raw` gives the access to a cell of
  `T` at `raw`. It owes `Valid(T, bytes)`, `Kept(T, bytes, part)`
  ([`Valid`](proofs.md#valid)) and that `raw` is aligned for `T`, and the
  content is the value the bytes hold. A failed `Kept` is LUS3005. `raw` may
  be a range of an array of bytes, cut first.
- From bytes all `.Uninitialized` to an empty cell, at part 1, it owes that
  the bytes are a whole layout of `T` and that `raw` is aligned for `T`. A
  request that asks a cell `.Uninitialized`, a write among them, forgets its
  bytes first and takes this move.
- Back from the bytes, a cell is taken as its bytes, so two cells of two
  types over the same bytes are a union ([Bytes](memory.md#bytes)).

What the checker knows of bytes is their content, and it says nothing more:
a byte of padding, of an empty cell or of a field no layout places is
`.Uninitialized`, so reading it, among the bytes of a cell, is reading an
empty cell ([`Access`](memory.md#access)); and bytes that are no value of `T`, padding read
where a field of `T` lies or the pieces of no one address among them, fail
`Valid` where the cell of `T` is asked, LUS3005, naming the byte no rule
reads ([`Valid`](proofs.md#valid)).

A request at a narrower cell, a cell of `U` at the address of a cell of `T`, is
the same move at the first `size(U)` bytes. A program needs no import for any
of these moves: the modules of the roles are in every run
([Roles](library.md#roles)).

## A look

A tracked function whose type gives back each token it takes, at the type it
took it, and gives nothing else that is counted, changes no token: a call of
it **looks** at its tokens. Outside an erased position it is a call as any
other, which takes its tokens and gives them back. In an erased position it
is a term, which takes none of them, under three conditions:

- each token it is given is a variable held in the program, at `tracked` or
  `linear`, or a field of one at any depth: not a binder held at `ghost`, and
  not a value made where the look stands, which is bound first by a statement
  of its own (LUS4021);
- each is another token: one token given at two binders is one token, not two
  (LUS4001);
- they were in hand together at some point of the path before the look: no
  use of one of them came before the last of them came into scope (LUS4001,
  which names that use).

What else a look gives is held `ghost` or `free`, a fact of values: an
address, a part, a content. It stays true once its tokens were held together,
whatever happens to them after, so a look stands after a statement that gave a
token away, and in the same statement as one that gives it away:

```
(Pointer, Access, Part, bounded, split_part) = std.memory;
halves = function (a: Pointer(u64), x: ghost u64, h: Access(a, x, part = 1/2 + 1/2))
    -> (left: Access(a, x, part = 1/2), right: Access(a, x, part = 1/2), fact: 1/2 + 1/2 <= 1) {
    (left = one, right = other) = split_part(at = a, p = 1/2, q = 1/2, access = h);
    // `h` was in hand: its part is at most 1.
    (left = one, right = other, fact = bounded(T = u64, at = a, content = _, part = 1/2 + 1/2, sized = _, access = h).fact)
};
```

A look at `h` and `one` there is refused: `h` was taken before `one` came in,
and a whole access and its half are never held together. The load of the tag
of a `match` on an address ([`match`](syntax.md#match)) is a look where
code runs: its token is in hand where the load runs.

## Traits and instances

A trait is a `type` with one constructor, over the type it constrains, which
the library leaves with no name ([Inductive types](syntax.md#inductive-types)).
Its relations and laws are fields of class `ghost`, left out and found; its
operations are fields of function type; a type it fixes is a field whose
type is a sort. A relation field writes `-> proposition Type`
([Conversion and equality](theory.md#conversion-and-equality)). A trait with an
operation that runs is a `free type`: in the program it is its code addresses.
An **instance** is a value of the trait, `.(...)` where the trait is expected
and `Order(u64).(...)` where nothing gives it. Two instances at one type are
two values, and a call that names one runs that one. What each trait of the
library is, is in its file ([System library](library.md#system-library)).

**The table of instances.** A definition whose value is an instance of a trait
at a former is declared `#[instance]`, and so is a definition or an `external`
whose type is a judgment at a former, `Objective(Stake(name, part))`: the
property of a declared former is that instance, proved or assumed
([What a type is made of](theory.md#what-a-type-is-made-of)). The type says
that a value is an instance; the attribute says that it is the one the table
gives, since `Order(u64)` from the least and from the greatest are two values a
program may write, and a call that names one runs that one. The declaration
stands in the module of the trait or in the module of the former. A binder
whose type is that trait at a type whose head is that former, left out, takes
that instance; a trait at a family of types, as `Fractional`, is at the former
that heads the family's body, read under its binders, and the walk of a type reads the instance of a judgment at the
former it meets. Finding it is
one lookup by the head of the type, with no search and no backtracking. The
lookup runs after unification and before a default; where the head is still
open, at the end of the definition. A binder given by the call takes what is
given. An instance that is a function, `function (T: Type, measured:
Measured(T)) -> Measured(Pair(T))`, is applied with each binder left out:
its result type fixes the binders it mentions, and each other is a premise
the table fills in turn. Each slot has one instance, so the premises are one
path: a premise whose goal is one before it on the path is LUS2001, and a
path that does not end stops at the budget of steps
([Limits](errors.md#limits)). An `#[instance]` whose type is no trait at a
type, or a family of types, whose head is a declared former, or that stands in another module than
the trait's and the former's, is LUS1015. The type of an `#[instance]` is
read where its definition ends: a head still open there cannot be
inferred, as any unknown left there ([Unification](syntax.md#unification)). An instance whose definition
failed keeps its slot at its declared type, assumed, so no other value takes
its place.

**From where an instance counts.** An instance is in the table from its
statement on, as a name is in scope from the statement after the one that
writes it: a block reads the instances of the blocks that stand before it,
and those its own statements declared before the one in work. Which instance
a binder or an operator takes depends on the type of its operands, which is
known only once the statement is elaborated; were the instances of a module
in the table for the whole module, that would be a mention the syntax does
not show, and the blocks of a file could not be found before their types. So
a use of the operation before its instance calls the operation by its name.

**A stretch.** A declaration ahead that the checker reads through a table
and not by a name, an instance, `#[instance] order_of_natural:
Order(Natural);`, or a role ([Roles](library.md#roles)), counts from its
declaration. The statements from it to its definition, the first that
defines its name, are its **stretch**, and are one
[block](theory.md#universes) with it: the syntax shows which of them read
the table no more than it shows which instance a use takes, so each is
taken to read it. A definition of the stretch that reads the declaration
before its body is written is a cycle written as any cycle of definitions
([Termination](syntax.md#termination)); one that does not owes nothing more.
Stretches that share a statement, one inside the other or overlapping, are
one. A declaration that no definition follows opens none. The statements of
a stretch share the levels of their block, so `Z = Type; W: Z = Z;`, which
passes as two blocks, is refused inside a stretch, where `W` reads `Z` at
the level of the block.

**Coherence.** Modules form no cycle
([Modules and visibility](syntax.md#modules-and-visibility)), and an `#[instance]` names
both its trait and its former. So at most one module may write it: the one of
the two that reaches the other. Two declarations of one trait at one former in
that module are LUS1007, as two definitions of one name in one file are: the
slot of the table is the one thing they both define.

**Operators.** `+`, `-`, `*`, `/` and `%` at a type are the operation of the
instance of `Addition`, `Subtraction`, `Multiplication`, `Division` and
`Remainder` at that type. `<` and `<=` are `Less` and `LessOrEqual` of its
`Order`. Each is written as the definition the instance's field holds: the
member its field calls, applied to the operands. Where no sort is expected, a
comparison is the instance's decision: `less`, `less_or_equal`, `decide`
and `differ` of the `DecidableOrder` and the `DecidableEquality` the table
gives the type, computed where the operation is erased; and where it gives
none, where the operation is erased
([Where an operator stands](values.md#operators)), `decide_less`,
`decide_less_or_equal` and `decide_equal` of its `Order`. A field written
`function` holds a function that runs at every instance
([Where marks are written](theory.md#where-marks-are-written), Three kinds of function), and a `Decision` is data,
so a decision of `DecidableOrder` runs: a number of the checker, which has no
value in the program, has none, and its decisions are the `ghost` fields of
its `Order`, a `ghost type`. So each type has one decision of each
comparison. An operator stands only where its operation is erased or is an
instruction of the backend's table: elsewhere it would be a hidden call, and
is refused as [Operators](values.md#operators) says, with a fix that writes
the call, `instance.sum(a = a, b = b)`.
Where an operator stands, and at which type, is
[Operators](values.md#operators). Each trait of arithmetic states what its
operation owes, `Owes`, and the equation its result gives, `Gives`, an erased
field. An operator gives `(r, same: Gives(a, b, r))`, which a tuple pattern
names.

**A function of a trait** takes the instance as a key,
`decidable_order: constant DecidableOrder(T)`
([Constants and keys](values.md#constants-and-keys)), so every call through a
field of it is direct ([Instances](compilation.md#instances)). Where the table
fills the instance, each is the operation of that type: `Less(i, count)` is
`i < count`, and `minimum` at an integer type is one `min` instruction, whose
equation a tuple pattern names, `(minimum = m, same = e) = minimum(a = x, b = y);`.
An instance the program passes is read by its field, `order.Less(a, b)`. The
binder names of a field's type are what a call through it writes.

```
public minimum = function (T: free Type = _, decidable_order: constant DecidableOrder(T) = _, a: T, b: T) -> T {
    match decidable_order.decide(a, b) {
        .Less { a }
        .Equal { a }
        .Greater { b }
    }
};
```

**A trait with a type in it.** A binder `state: A.State(instance)` with
`A: constant Allocator` is a token or a value by the key a call fixes: a token
is found where the call ends ([Application](syntax.md#application)), and a
value is written.

## References

- Pulte et al., *CN: Verifying Systems C Code with Separation-Logic
  Refinement Types*, POPL 2023; Fromherz et al., *Steel: Proof-Oriented
  Programming in a Dependently Typed Concurrent Separation Logic*, ICFP 2021;
  Jacobs et al., *VeriFast: A Powerful, Sound, Predictable, Fast Verifier for
  C and Java*, NFM 2011. [The search for tokens](#the-search-for-tokens).
- Jung et al., *Iris from the Ground Up: A Modular Foundation for Higher-Order
  Concurrent Separation Logic*, JFP 2018; the `Fractional` class of Iris.
  [The search for tokens](#the-search-for-tokens).
- The orphan rule of Rust's coherence. [Traits and instances](#traits-and-instances).
- Austral and Clean. Tokens with no garbage collector.
