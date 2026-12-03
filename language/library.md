# System library

The library is in `library/`, under the root `std`. A file of a program with
the same name, `app.memory`, is not the library, and its `external`s are C
symbols. `std.prelude` and `std.fixed_integers` are in scope in every file.
What each definition of the library is and how a program uses it is in its
file.

**The target.** A run checks and builds for one target, `arm64-apple` or
`x86_64-linux`, given by `--target` to `luminus check` and `luminus build`, and this
machine otherwise; `luminus run` builds for this machine. The compiler writes the
module `std.target` for it, and a `target.lus` under `std` is not read:

```lus
public Target = free type { public Arm64Apple, public X86_64Linux };

public target: Target = .Arm64Apple;   // or .X86_64Linux
```

What differs between targets is a `match` on `target`, of which only the branch
of the target is code ([Control](compilation.md#control)). A type that differs is a
function of a `Target`, and a body that builds a value of it matches on
`target` with that function at `target` as the expected type, so each branch is
checked at the type of its own machine ([`match`](syntax.md#match)).

**Files.** The language rests on these files:

| File | Section |
|---|---|
| `prelude.lus` | [Rules](theory.md#rules), [Cells and paths](memory.md), [Equal types](proofs.md#equal-types), [The search for tokens](tokens.md#the-search-for-tokens), [Traits and instances](tokens.md#traits-and-instances) |
| `fixed_integers.lus`, `floats.lus`, `rounding.lus` | [Literals](values.md#literals), [Operators](values.md#operators) |
| `simd.lus`, `memory.lus`, `bytes.lus` | [Cells and paths](memory.md), [`Valid`](proofs.md#valid), [The search for tokens](tokens.md#the-search-for-tokens), [The stack](#the-stack) |
| `effects.lus`, `device.lus` | [`main`](#main), [The trace](#the-trace) |
| `threads.lus` | [Waits](concurrency.md#waits), [Declared functions](compilation.md#declared-functions) |
| `orders.lus`, `decidable_orders.lus`, `stream.lus` | [Traits and instances](tokens.md#traits-and-instances) |
| `invariant.lus`, `trade.lus` | [Invariants](concurrency.md#invariants) |
| `logical.lus`, `prophecy.lus` | [`Splits`](proofs.md#splits), [`Objective`](proofs.md#objective) |
| `atomic.lus` | [Atomics](concurrency.md#atomics) |
| `classical.lus`, which no other file of the library imports | [The classical module](proofs.md#the-classical-module) |

The other files of the library are programs over these. `mutex.lus` is
one: its lock is a ticket lock over a sequential cell of `atomic.lus`, whose
turns wait ([The library's lock](concurrency.md#waits)).

## Roles

A form of the language that stands for a definition of the library reads it
through a **role**: a literal, an operator, `==`, the hypothesis of a `match`,
the fuel, a move of the search. No rule of the language names a definition of
the library. A rule names the role, and the file of the library says which
definition plays it.

- A role is declared once, on the declaration that plays it, by the attribute
  `#[role(name)]` ([Definitions](syntax.md#definitions)). Only a file under
  the root `std` may write it.
- The checker checks the shape of a role where it is declared, against the
  type the checker reads it at. A wrong shape is LUS1015 at the attribute,
  and so is a name that is no role. That type names other roles, and one of
  them that no declaration plays before it is LUS1004 there. Before a
  forward declaration the attribute is the definition's
  ([Definitions](syntax.md#definitions), Attributes): the declaration plays
  the role from its statement on, the statements up to its definition one
  block with it ([A stretch](tokens.md#traits-and-instances)), and its type
  is checked there; what the
  role reads of the constructors of a `type` and of the body of a
  definition is checked where the definition gives them, and a wrong shape
  is said at the same attribute.
- A type whose constructors the checker reads by their place lists them by
  the names and in the order the role reads: `Sign` (`Unsigned`,
  `Signed`), `Width` (`Bits8` to `Bits64`), `Precision` (`Single`,
  `Double`), `Bool` (`Yes`, `No`), `Natural` (`Zero`, `Successor`), the
  `Integer` (`NonNegative`, `Negative`), `List` (`Nil`, `Prepend`),
  `Content` (`Uninitialized`, `Initialized`), `Option` (`None`, `Some`),
  `Result` (`Ok`, `Error`), `Decision` (`Yes`, `No`), `Bound` (`Top`,
  `At`), `Kind` of an invariant (`Atomic`, `Local`, `Sequential`), `Kept`
  (`Alone`, `Exact`), and `Layout` and `Scalar` of the prelude as they
  are declared there; and `Piece`, which it reads as its one constructor,
  has one. Another order, name or count is LUS1015 at the attribute, so
  no answer follows the order in which a library lists them.
- Two declarations of one role are LUS1007 at the later one, as two
  definitions of one name in one file are. The first in the order of the
  names of the modules, then of the statements, plays the role. A role the
  run needs that no declaration plays is LUS1004, naming the form that
  needs it.
- Every module that declares a role, a **module of roles**, is in every run,
  as the prelude is, and is in scope only where it is imported. So a
  program imports nothing for a role it does not name. A file that no
  module of roles reaches waits on each of them and reads every role. A
  module of roles, and a file one reaches, reads the roles of the modules
  it reaches, its own from the statement after the one that declares
  them.

A role has the name of the definition that plays it in the library, and the
chapters of the language write it by that name: `#[role(Natural)]` stands
before `Natural`, and a rule that says `Natural` means the role, whatever a
file binds that name to. The roles are:

- the types `Natural`, `Integer`, `Equal`, `Empty`, `Unit`, `List`,
  `Pointer`, `Content`, `Bool`, `Result`, `Layout` and `Scalar`, and `Sign`,
  `Width` and `Precision` of the integers and the floats;
- `Computes`, `Quotient` and `Equivalent`
  ([Conversion and equality](theory.md#conversion-and-equality));
- `Accessible` and the fuel ([How it ends](values.md#loop));
- the operations of each number system, `Natural`, `Integer`, `Part` and
  `Rational`, that conversion and decided arithmetic read, with the lemmas
  of the library that prove their laws, and the views into the numbers,
  `natural` and `integer`
  ([Conversion and equality](theory.md#conversion-and-equality),
  [Decided arithmetic](proofs.md#decided-arithmetic));
- the traits of the operators ([Traits and instances](tokens.md#traits-and-instances)),
  and `Not` and `Decision`, which a comparison that decides gives
  ([Operators](values.md#operators));
- `Monoid`, the trait a log grows by, whose record the checker reads by the
  places of its fields: `unit`, `join`, `unit_left`, `unit_right` and
  `associative` ([Where paths meet](syntax.md#where-paths-meet));
- the traits of the moves of the search, and the five facts the checker
  states of the tokens it holds ([The search for tokens](tokens.md#the-search-for-tokens));
- the forms of bytes: `Byte`, `Valid`, `Kept`, `Plain`, `to_bytes`,
  `address_as`, `Unaligned`, `pack` and `unpack`, and the laws `held` and
  `held_bounded` ([`Valid`](proofs.md#valid));
- the vectors: `Vector`, the `count` of its lanes, `lane`, and `splat` and
  `insert`, which a vector literal is written with ([Vectors](memory.md#vectors));
- the addresses a value form names, `constant_address`, `text_address`,
  `at_offset` and `retype` ([Constants and keys](values.md#constants-and-keys)),
  and `outer` ([The record of a field](memory.md#the-record-of-a-field));
- the judgments `depth`, `Splits`, `Objective`, `Capturable`, `NoSize` and
  `NoMask`, and the goals `Full` and `Filled` ([Proofs](proofs.md#proofs));
- the `Kind` of an invariant, whose constructors are `.Atomic`, `.Local` and
  `.Sequential` in that order, `Opened`, `Mask`, the instructions of `atomic.lus`,
  atomic and sequential, and `resolve` of `prophecy.lus`, the resolution of a
  prophecy an atomic region admits ([Invariants](concurrency.md#invariants)).
  An operation on values that region admits plays no role: its declaration
  says what it is ([Attributes](syntax.md#definitions));
- `Obligations`, `Signal`, and the signals a loop waits on, `WaitsOn`, with `observe`, the
  token `Observed` it gives and the wait `waited`
  ([Waits](concurrency.md#waits));
- what the body of `main` is entered under: `Mask`, with the names it reads,
  `ThreadId`, `first` and `Bound`, whose constructors are `.Top` and `.At` in
  that order, and `Device` ([`main`](#main));
- `Effects`, `Observable`, with `Progress`, the progress of a turn, and
  `progressed`, the `Effects` a turn of a server loop gives at a call of its
  name ([The trace](#the-trace)), `static`
  ([Constants and keys](values.md#constants-and-keys)) and `alloca`
  ([The stack](#the-stack)).

A definition the chapters name that no form reads, as `Invariant`, `create`,
`make`, `Trade`, the prelude's `cast`, `from_bytes`, `with_address`,
`freeze_bytes`, `layout_apart`, `value_piece`, `Below`, `make_signal`,
`set_signal`, `spawn` and `join`, is read by its type alone and plays no
role, as rustc's lang items are only the items the compiler reads.

What a program declares of its own types, instances and properties, any
module may write ([Traits and instances](tokens.md#traits-and-instances),
[What a type is made of](theory.md#what-a-type-is-made-of)).

## `main`

`main` is that of the root module, the file named on the command line
([Symbols](compilation.md#symbols)). It has one of three types (LUS6005):

```
main = function (effects: Effects(.Nil)) -> (effects: Effects(_)) { ... };
main = function (effects: Effects(.Nil)) -> Exited { ... };
main = function (effects: Effects(.Nil)) -> Result((effects: Effects(_)), Exited) { ... };
```

A root module built with no `main` is LUS6005 too, at the start of the file.
A call of `main`, a `self` inside it, and its name as a value in code that
runs are LUS2041: a second run would get a second `Mask` of the first thread
and a second access to each cell of static memory.

Beside its `Effects`, four kinds of token are in scope in `main` from its first
statement, with no name. Each is a binder of `main` after its `effects`, in
this order, so no term makes them and none is made twice; the rule of `main`
says which binders its type may have, and each once:

- `Mask(invariant.first, .Top)` ([Invariants](concurrency.md#invariants));
- `Obligations(first, .Nil)` of the first thread ([Waits](concurrency.md#waits));
- the whole `Device` of each declared value of type `Pointer(T)`, made with the
  constructor of `device.lus`. No `Access` is at a declared value;
- the access to each cell of static memory of the program, of the root module
  and of every module it reaches ([Definitions](syntax.md#definitions)),
  whole, with the content the cell starts with: `counter =
  memory.static(T = u64, value = 0);` gives `Access(counter, 0)`.

A `main` whose type is none of the three is given none of them. At its `}`
these may be left: any token at an address inside a cell of static
memory, the `Device`s, the `Mask` at `.Top`, and the `Obligations` owing
anything, as `exit` may be called owing anything. A cell of static memory
holds there `.Uninitialized` or a content of class `free` (LUS4006); a content
not known to be `.Uninitialized` counts as full. Any other token left there is
a value used once that is never used ([Classes](theory.md#classes)).

## The trace

The index of an `Effects` is its trace, a **log** that grows at its front by
`append`, through the opposite of the monoid of `append`
([Where paths meet](syntax.md#where-paths-meet)). A function with effects takes
`done: List(Event) = _, effects: Effects(done) = _` and gives
`effects: Effects(append(_, done)) = _`. The `_` is a field of the result with
no name ([Application](syntax.md#application)), what the body did, which the
checker finds at each exit by taking `done` off the back of the trace there
([Where paths meet](syntax.md#where-paths-meet)). A caller learns only that its
trace came back with something in front. Nothing is inferred across functions.
A function whose caller needs its events writes them, `->
(effects: Effects(.Prepend(.Put("b"), .Prepend(.Put("a"), done))))`, and
conversion checks them.

An event is **observable** where the role `Observable`, a definition of
`effects.lus` from an event to a proposition, decides it: the library's says
yes of a read, a write and a put, and no of `Spawned` and `Joined`. A read
of `system.lus` puts a `.Read` on the trace only where bytes came: one that
fails, with `.WouldBlock` among the rest, or that meets the end of a file,
is no event. Only a function that runs makes an event it holds of: each
external that puts one on the trace is an action, which stands nowhere
nothing runs (rule 6 of [Rules](theory.md#rules)), so a server loop where
nothing runs has no turn with such an event, and is accepted or refused as
anywhere. That the library declares them so is an assumption of the
library, as the type of each `external` is. Of the events a turn's `did` holds, one that
`Observable` holds of is the turn's progress, `Progress(did)` of
`effects.lus`, a hole of [Decided holes](proofs.md#decided-holes). A loop
with no measure whose every turn does an observable event is accepted as
[How it ends](values.md#loop) says: at a call of its name the checker gives
the `Effects` through `progressed`, which takes the trace at the head of the
turn and the turn's `did` and holds that proof, and the call's measure need
not go down.

## The stack

A call of `alloca`, a role of `memory.lus`, in code that runs is the cell of a
local with an address ([A local with an address](memory.md#a-local-with-an-address)) of type
`Array(T, natural(count))`, made empty, bound in front of its statement
([Blocks](syntax.md#blocks)), whose scope is the rest of the block. Its type
is what the call gives, the address, the whole access, empty, and the frame
mark, as a local of a type known where the program is built gets them; only
its length is known when the program runs. It has no
`Allocation`, and ends at the `}` of the block, or at the end of each turn in a
loop body, as the cell of a local does
([A local with an address](memory.md#a-local-with-an-address)). The block restores
the stack pointer at its `}`, so the frame does not grow from turn to turn
([Values](compilation.md#values)).

Where the call is the whole value of a binding by name, `buffer = alloca(T =
u8, count = n);`, the local is that name. Anywhere else the local has no
name, and the call is the root of the path it heads: `alloca(T = u8, count =
n).pointer` is its address, and the call read as a value reads the cell. A
call of it is an action that runs, which stands nowhere in erased or tracked
code and nowhere where only terms stand (rule 6 of [Rules](theory.md#rules)).
