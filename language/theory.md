# Core theory

## Classes

Every type has a class, which answers two questions: is a value of it **in
the program**, with bytes or code at runtime, and is it **used once**,
counted with a count that must be 1?

| Class | In the program | Used once |
|---|---|---|
| `free` | yes | no: copied, used any number of times |
| `linear` | yes | yes |
| `tracked` | no | yes |
| `ghost` | no | no |
| `proposition` | no | no, and two values of one type are one value |

A value of a `tracked` type is a **token**. What is `ghost` is **erased**. A
type of class `proposition` is a **proposition** and its value a **proof**,
held and counted as a `ghost` value is
([Conversion and equality](#conversion-and-equality)).

The class comes from the type ([The class](#the-class)): `u64` and
`Pointer(u64)` are `free`, an `ArrayList` and a `Thread(R)` `linear`, `Access`
and `Heap` `tracked`, `Natural` and every proof `ghost`. A variable is **held**
at the class of its type wherever it is bound, unless a mark on its binder says
otherwise ([Where marks are written](#where-marks-are-written)). So a signature
says what exists at runtime: `function (T: free Type, vector:
Pointer(ArrayList(T = T)), held: ghost ArrayList(T = T), read: Access(vector,
held, part = _), index: u64)` takes `vector` and `index` at runtime, and one
token, `read`.

**Counting.** The checker counts the uses of each variable in a body. A use
stands in a position that:

- **runs**: an argument for a binder held `free` or `linear`, or a field or a
  scrutinee in the program of a value in the program, wherever its `match`
  stands but in an erased position;
- **is tracked**: an argument for a binder held `tracked`, or a field or a
  scrutinee held so. A `linear` value given there is used, once;
- **is erased**: inside a type, an argument for a binder held `ghost`, a
  field held `ghost` of a tuple in the program, the value of a binding written
  `ghost`, the body of an erased function
  ([Where marks are written](#where-marks-are-written)), or a lambda where an
  erased value is expected ([Functions](syntax.md#functions)). Every binder a
  term there brings is held `ghost`. The body of a lambda for a tracked
  function type is tracked wherever the lambda stands.

A use counts 0 where it is erased and 1 elsewhere, and a variable that flows
into a binder held `free` counts `*`, many ([Blocks](syntax.md#blocks)). The
result of a function, and each field of the tuple written as its result, is a
use that counts 1 ([Where marks are written](#where-marks-are-written)). Counts
add across the body (`0 + x` is `x`, any other sum `*`) and multiply by the
position (`0 x` is 0, `1 x` is `x`, `* *` is `*`). A position multiplies
what flows into it: a variable, a path, or the value a block or a branch ends
in. An argument of a call or of a constructor that stands there counts by its
own binder, since the call runs once: in `y: u64 = take(token)` the token is
used once, and `y` is copied. A variable held `free`
allows any count, one held `linear` or `tracked` exactly 1, one held `ghost` 0.
Anything else, not used, used twice or used by one branch and not another, is
LUS4001: "usage of `vector` does not match its type, which is used once". A
token is the exception of the last: one branch that uses it and another that
does not leave two sets of tokens, which the paths' meeting compares
([Where paths meet](syntax.md#where-paths-meet)). A
record is counted field by field ([Records](memory.md#records)), so the error
may name a path, `vector.buffer`.

**Known by the checker** is another axis than the class. `ghost` is not
compile-time evaluation: an erased value may depend on the input, as the
`items` of an `ArrayList` do. What the checker knows is a constant,
`constant e`, or a key, `name: constant T`, which has the class of its type, is
known in the body and is erased at the call
([Constants and keys](values.md#constants-and-keys)).

## Where marks are written

A mark, `free`, `linear`, `ghost` or `tracked`, is a prefix of a type that
names a class. Nothing infers one. Before the type of a binder it says how
the binder holds the value:

- `ghost`: the binder only mentions the value, which is neither in the program
  nor counted. On a `ghost type` whose fields, as applied, may hold a token
  (`List(Entry)`, or `List(T)` with `T: Type`), it says that the binder holds
  no token, in a value held `tracked` too
  ([Inductive types](syntax.md#inductive-types)).
- `tracked`: the binder owns the value out of the program, counted and with
  no bytes. It stands on a `linear` type, on a `ghost type` whose fields may
  be used once (`nodes: tracked List(Entry)`), and on a type whose class is
  not known.
- `linear`: the binder uses a copyable value once. On a type whose class is
  not known, `x: linear T`, the type must be `free` or `linear` at each
  instance, as for an argument of a binder of sort `linear Type`, checked at
  each call ([The class](#the-class)).

On a type whose class is not known, a mark is read at each instance, and the
generic body counts the type as `linear` ([The class](#the-class)). At an
instance of class `ghost` the binder holds an erased value and nothing is
counted: `held: tracked match Writes(order) { .Yes { Q } .No { Unit } }` owns a
`Q` or holds a `Unit` ([Atomics](concurrency.md#atomics)). At an instance of
class `free`, `tracked` holds the value at `ghost`. At an instance where its
type has one value, a binder is read as [Decided holes](proofs.md#decided-holes) reads a type of
one value.

A mark that changes nothing changes no class, wherever it stands; on a
binding, `ghost` still makes its value an erased position
([Blocks](syntax.md#blocks)). Such marks: `tracked
Heap`, `free u64`, `ghost Natural`, `linear` on a `linear` type or on one of a
class not known that is known to be used once, `ghost` on `constant T`,
`Option(ghost Natural)`, `-> free u64`. `tracked` on a type known to be `free`
means `ghost`: the binder only mentions the value, and nothing counts it. It is
a warning (LUS2057), whose fix writes `ghost`. A mark the type cannot have is
LUS2018: `free` on a type not known to be `free`, and `linear` on a type of
class `tracked` or `ghost`. A mark that changes a class stands at the head of
the type of a binder or of a field of a result tuple. Inside a larger type, or
at the head of a result, it is LUS2018: `Option(ghost u64)` would run its
payload or make `ghost u64` a type, and `-> ghost T` would leave unsaid whether
the body runs. `ghost function` and `tracked function` state the kind of a
function, and a result tuple marks a field, `-> (out: linear u64)`.

The fields of the tuple the body of a function that runs ends in stand where
the result stands, and what the result holds is the caller's
([The result](syntax.md#functions)).
So a field in the program counts 1 there, whatever its class: `function (v:
linear u64) -> (out: u64) { (out = v) }` uses `v` once. Any other value built
in the body holds its fields at their classes, inside the result too:
`-> Option(u64) { .Some(value = v) }` copies `v` into a `free` field, which
[Classes](#classes) refuses.

A mark before `Type` selects a set of types ([The class](#the-class)), before
`type` states its class ([Inductive types](syntax.md#inductive-types)), and
before `function` states its kind (below). Only `ghost` and `tracked` state a
kind: `free` and `linear` before `function` state none, the function runs,
and the mark is read as on any other type. `proposition` before the type of a
binder changes nothing where the type is a proposition (rule 4 of
[Rules](#rules)), and has no effect. Before any other type, one whose class is
not known included, it is LUS2018: conversion skips arguments held as proofs
([Conversion and equality](#conversion-and-equality)), so with `id = function
(a: proposition Natural) -> Natural { a }`, `id(0)` and `id(1)` would convert
and prove `Equal(0, 1)`.

**Three kinds of function.** A binder is **declared** of the class its type
and its mark give. A function:

- **is erased** when it is written `ghost function`, when its result is a type,
  or when its result is of class `ghost` and no binder is declared of a type
  known to be used once ([The class](#the-class)). A binder of a class not
  known, `a: T` with `T: Type`, does not make it run: `symmetry` of the prelude
  is erased. An erased function counts nothing: every binder is held `ghost`.
  A function whose result is a type is a **type former**: it unfolds where
  types are compared, and a call of it is erased wherever it stands. In a `ghost
  function`, a binder of a type known to be used once that writes no mark is a
  warning (LUS2057), whose fix writes `ghost`: the call does not take it.
- **is tracked** when it is written `tracked function`. It emits no code and
  counts its tokens. Its binders, the fields of its result and every binder of
  its body are held as the fields of a value held `tracked`
  ([Inductive types](syntax.md#inductive-types)): a `free` one at `ghost`, a
  `linear` or `tracked` one `tracked`. So a `free` field of its result is
  erased, and a value given there is not counted. Its type is `ghost`, yet a
  value of it is called where code runs, so its body counts its tokens
  wherever it stands, a binder held `ghost` included. Its body is erased or
  tracked code (rule 6 of [Rules](#rules)), it admits any `match` (rule 5),
  and it ends
  ([Termination](syntax.md#termination)). It is called from a function that
  runs or from another tracked function.
- **runs** otherwise. A function whose result is of a class not known, a
  bare `T` with `T: Type`, runs: `ghost function` erases it, as it does
  `nth`. A function type with no `->` runs. A definition that may not end
  runs, whatever its result ([Termination](syntax.md#termination)).

A declared function, an `external`, has the kind its type gives: one that
runs is code ([Declared functions](compilation.md#declared-functions)), one that is tracked moves
tokens and runs nothing, and an erased one is a lemma or a function of
specification, as `natural`.

These rules find the kind of a function where nothing is expected of it,
as the value of a definition with no type. Where a function type is
expected, a function that writes no kind mark has the kind of that type,
whether its binders are written or not: a function written with its
whole signature is a lambda whose binders are annotated, and annotating a
binder does not change what the function is. So at `Two(Natural)`, with
`Two = type (T: Type) { (sum: function (a: T, b: T) -> T) }`, the field
`sum = function (a: Natural, b: Natural) -> Natural { a }` runs, as the
type of the field says. A kind mark written on the function asks for its
kind, and where that is not the kind expected it is LUS2001.

An erased function is called and mentioned only in erased positions, and a
tracked function is called only where code runs or is tracked. Neither has
an address: used as a value where code runs, either is LUS4002.

## Rules

1. **Types only see the erased fragment.** Every occurrence inside a type
   counts 0, so a value used once may appear in a type after its use:
   `ArrayList(with_last(items, item))` mentions a moved `item`. There a mark
   on a variable's type is not looked at, and building a value counts its
   arguments 0. A mark is looked at where a value must exist: `item < x`
   with `item: ghost u64` is an error at `item`. In an erased position a
   local is its value, and a local with an address is the content of its
   cell ([A local with an address](memory.md#a-local-with-an-address)).
2. **Every type has a class**, a property of the type and not of a binder.
   [The class](#the-class) states it, as the first property of
   [What a type is made of](#what-a-type-is-made-of).
3. **Types are erased.** There are no type descriptors at runtime and no
   `match` on a `Type`. Generic code is compiled once per instance
   ([Instances](compilation.md#instances)).
4. **Proofs are values of propositions.** A proposition is a
   `proposition type`, a call of a former declared `-> proposition Type`,
   `Equal`, a function type to a proposition that does not run, or a tuple
   of propositions. A proof is always erased.

   Which constructor proved a proposition is no data. A `match` on a proof of a
   proposition of several constructors gives a proof, or refutes with no
   branch. A proposition of at most one constructor, whose fields are
   propositions or values its result indices fix, none naming the proposition,
   is taken apart wherever any value is expected, as Lean and Rocq eliminate a
   singleton: `Empty` refutes, and a `match` on `Equal` gives data (the cast of
   [Conversion and equality](#conversion-and-equality)). One with a field that
   is no proposition is taken apart only where a proof is expected. A field of
   a proof is read only where its type is a proposition. Data taken out of a
   proof is LUS2045.

   **What a proposition holds.** A proposition is objective by its sort
   ([`Objective`](proofs.md#objective)). So each field of each constructor of a
   `proposition type` is a proposition; or a value its result indices fix, as a
   variable or under constructors only, as `k` in `Self(from, .Successor(k))`
   of `Reach`; or a value of an objective type
   ([`Objective`](proofs.md#objective)). A field `value: T` with `T` a
   parameter is objective where the former has a parameter
   `objective: Objective(T) = _`, decided at the `T` of each use. Any other
   field is LUS2047: taken apart twice, `Squash(Access(at, value))` would give
   the token twice. No fact of a thread is a proposition
   ([Atomics](concurrency.md#atomics)). An `external` declared
   `-> proposition Type` promises that its propositions are objective.
5. **Matching with nothing to look at.** A constructor is **never built** when
   a field of it is of a type no constructor of which can be built; a type with
   no constructor has none that can be built. Only the declared constructors of
   the head of the field's type are read, never its indices. The fields before
   a field are values whoever builds the constructor chooses: a field's type
   that waits on them is read over every value of them, so a `match` on one
   can be built where one of its branches can, and a type that waits on them
   alone is not shown to have no value. A `match` that waits on any other
   variable is read over every value of it as well: it has no constructor
   that can be built where no branch of it has, each branch read under its
   pattern. With `Gate(n)` a `match` on `n` whose branches are each `Exited`,
   `Gate(k)` has none, whatever `k` is. A branch that is the same `match`
   again, the code of a recursion, is not followed, and such a `match` is not
   shown to have no value. A path that holds
   a value of a type with no constructor that can be built, or such a value in
   a field, has ended, and a constructor that is never built needs no branch
   of a `match` ([`match`](syntax.md#match)). A type with exactly one constructor that can be built
   has that one value, for every value of it, in the program or erased.

   In an erased position and in a tracked function, any `match` is allowed. In
   a function that runs, a `match` on a value not in the program, erased or
   held `tracked`, is allowed only where at most one constructor that can be
   built fits its type ([`match`](syntax.md#match)); otherwise it is LUS4003.
   With none it is a refutation with no branch. With one it binds the fields
   and compiles to its branch; it is no use of an erased value, and the one use
   of a value held `tracked`. A type of several constructors is so taken apart
   where its indices leave one, after a test that runs has told which, as in
   `pop` of `chain.lus`. A value in the program whose type has no tag
   ([No size](proofs.md#no-size), [Layout](compilation.md#layout)) is taken apart
   the same way. A `match` on a value of a type of one constructor that is a
   proof or has no field takes that constructor's branch, whether the value
   reduces or not ([Indexed types](#conversion-and-equality)). Any other
   `match` on a value in the program is a jump on its tag and a use of it. A
   `match` whose value is not in the program, a value nothing keeps (a statement
   whose value is dropped, the end of a function that gives `Unit`) or a value
   held `tracked`, runs where one of its branches runs: uses a value in the
   program used once, calls an action that runs (rule 6), or holds what may
   not end ([Termination](syntax.md#termination)): erased, the code would go
   on where the branch does not. A move, the call of a `tracked function`,
   runs nothing. One whose branches run nothing runs nothing, and on a value
   not in the program it is allowed whatever its constructors; one whose
   branches run is LUS4003 there. A `match` on an
   address is that of [A `match` on an address](syntax.md#match).
6. **An action is not a term.** Two sets of positions are read apart, here
   and in every file. **Erased or tracked code** is an erased position and
   the body of a tracked function or of a function inside one: no
   instruction is emitted there. **Where only terms stand** is an erased
   position, the value of a definition at the top level and the content a
   cell of static memory starts with
   ([The top level](syntax.md#definitions)): no call there gives a new
   value (below). The body of a tracked function is not where only terms
   stand, and the value of a definition at the top level is not erased or
   tracked code.

   A function type **takes or gives a value used once** when the function
   runs or is tracked and a binder or the result is declared of a type known
   to be used once, or a binder is written `tracked`.
   A definition is an **action** when its type is such a type, or when its
   body, outside erased or tracked code, mentions an action or binds a local
   with an address
   ([A local with an address](memory.md#a-local-with-an-address)). A call through a function value of such a
   type, a parameter or a field of a key, mentions an action, and so does
   handing an action on: `twice(f = boxed, n = a)`. The body of a function
   written in place runs where the function is called, so what it mentions
   counts for the definition around it. A mention in an erased position, or
   the name of a definition given as a field of a constructor or a tuple, runs
   nothing. A function written in place as a field of a constructor or a tuple,
   in the value of a top-level definition, is a definition of its own with no
   name, and the field holds it as a name: building the record runs nothing,
   and the function is an action or none by its own body. A call under
   `constant`, or of a function the checker runs, stands for the value form
   the checker computes
   ([Constants and keys](values.md#constants-and-keys)). A binder or a result
   of a type not known to be used once makes no action, so `absurd` and `cast`
   stand in types. The actions are the least set these rules allow, over a
   whole cycle of forward declarations. A declared function is an action by
   its type alone.

   A call is a **term** only when its callee is no tracked function and no
   action, the type of its callee, whatever its head, neither takes nor gives a
   value used once, and, but for a function the checker runs, every argument
   for a binder in the program that holds a code address is closed
   ([Constants and keys](values.md#constants-and-keys)) and holds no action as
   it computes. A key the caller passes on holds no action there. Any other
   call stands only in code, in a position that runs or is tracked, and never
   where only terms stand: in a type, a `ghost` binding, an erased function
   or the value of a top-level definition (LUS4021). It never reduces, and
   gives new values that only its result type speaks of: two calls of
   `memory.allocate` give two addresses. In erased or tracked code a call of
   an action that runs is LUS4021, and what may not end is refused
   ([Termination](syntax.md#termination)). In a tracked function a call of a
   function that runs and is no action is a term.

   A constructor application is no call. So an instance of a trait is a value
   form ([Constants and keys](values.md#constants-and-keys)) and no action, and
   a projection of it reduces to that field: `memory.malloc.Owned` stands in a
   type, whether its other fields hold names or functions written in place. A
   former applied to an action only mentions it.

   A call through a function value that is not known is no term: it is bound in
   front of its statement ([Blocks](syntax.md#blocks)) and gives a new value.
   It is a term through a binder of one of these kinds:

   - A function value held at `ghost` is closed, so a call through it is a
     term unless its type takes or gives a value used once. So is a call
     through a `ghost` field of any value.
   - A key ([Constants and keys](values.md#constants-and-keys)) is a closed
     value of its type in the body, so a call through it is a term.
   - A binder held `linear` or `free` of a top-level definition, a declared
     function, a function type or a lambda, whose type takes and gives
     nothing used once, is a term where the type of its function calls
     through it: a later binder's type or the result holds a call whose
     callee is that binder, or a field of it at any depth whose type takes
     and gives nothing used once, as `ops.forge(n = x)` of a binder `ops` of
     a record. Such a call stands in that type and in the body, and binding
     it gives that call:

     ```
     apply = function (k: function (x: u64) -> u64, x: u64) -> (value: u64, same: value == k(x)) {
         value = k(x);
         (value)                    // `same` is `.Reflexivity`
     };
     ```

   A binder of the last two kinds is given, at each call, only what may stand
   in a type: a definition or a lambda that runs no action and ends, a `ghost`
   function value, a key, or such a binder of its own; a code address in a
   field of a record or in an element of a tuple given there obeys the same,
   where the type of its place takes and gives nothing used once. An action or
   a function value not known is LUS4021, and one that may not end LUS5003. A
   call of another function given the binder, `h(k)`, is no call through it.

   A function that calls through a function value still reduces when given a
   known one: `twice(f = successor, n = 1)` is `3` in a type.

   A declared function that runs and neither takes nor gives a value used once
   is a function of its arguments, so an effect takes a token, the `Effects`
   ([The trace](library.md#the-trace)). A token
   given where a value must exist is LUS4001.

## What a type is made of

A question about every part of a type is a **property of a type**. The
properties are:

- its class ([The class](#the-class));
- whether it holds a code address
  ([Declared functions](compilation.md#declared-functions));
- whether it has one value, `OneValue` of the prelude, or none (rule 5 of
  [Rules](#rules));
- the judgments [Depth](proofs.md#depth), [`Splits`](proofs.md#splits),
  [`Objective`](proofs.md#objective), `Capturable`
  ([`Objective`](proofs.md#objective)), [No size](proofs.md#no-size),
  `Plain` ([`Valid`](proofs.md#valid)), and `NoMask`, which
  holds where it is not of its thread, never stored
  ([Masks](concurrency.md#invariants)).

Each property is read by one walk, and gives only its leaves and how the
answers of the parts combine. Positivity
([Inductive types](syntax.md#inductive-types)) is no property: it reads the
parts of a type by the same polarities, but as written, opening one
definition at a time, since it must tell a definition met inside its own
opening, where the walk reads a type at its weak head.

- **Parts.** The walk reads a type at its head: the fields of each
  constructor of a `type` at its parameters, the fields of a tuple type with
  their marks, the branches of a `match` that waits, the binders and the
  result of a function type, and the arguments of a declared former that its
  polarity lets the walk enter (below).
- **Leaves.** A variable, an application of a variable, a projection and a
  call that does not reduce are answered by a fact in scope at that part of
  the asked type, or by the sort that ends their declared type. A sort or a
  proposition is answered by the property itself. A declared former is
  answered by what its declaration states.
- **Cycles.** A `type` met again at the same parameters counts once. At
  other parameters it counts once where each argument that differs is a
  type with the same answer of the property as the one in its place: no
  rule takes a type apart, so a field reads a type it is given through the
  same property alone. Where a value differs from the one above, and the
  mention is not made of the arguments above it, it is answered by the
  `type` read once at a new variable in place of each value that differs,
  and of each argument whose type then names one of those variables; met
  there again at any value of them, it counts once. That answer holds at
  every value of the variables, the one met among them, since a part that
  reads one is read where it waits on it. Any other mention, and a reach
  of [Depth](proofs.md#depth), are read again, within the budgets of
  [Limits](errors.md#limits). A cycle reads as the least answer for the
  class and as the greatest for the judgments.

**A declared former.** A declared former is an `external` that gives a
sort. `#[polarity(...)]` on it says, of each of its `Type` binders, how its
values hold that argument, which is the polarity of Agda's `POLARITY`:

- `contained`: as a field holds its type, so the values contain values of
  it. The walk enters it as a field, as the `T` of `Array(T, n)`;
- `positive` and `negative`: as a function type holds its result and its
  binders. The walk reads it so, as the `Get` and the `Give` of a `Trade`.
  `positive` is strictly positive, as the result of a function type is: a
  former whose values hold the argument to the left of two arrows, as
  `(T -> R) -> R` does, does not state it `positive`. No sort is
  impredicative, so the proof of `False` from such an occurrence (Coquand
  and Paulin, "Inductively defined types", COLOG-88) does not apply as it is
  written, but no result that such types are consistent with elimination
  into a sort is known, and positivity rests on none;
- `unused`: no value holds one. The walk does not enter it, as the `T` of
  `Pointer(T)`, which is one word whatever `T` is.

A binder not named is mixed: the walk does not enter it, and the former is
positive in it for no property ([Inductive types](syntax.md#inductive-types)).

A former of class `free` or `linear` gives data, which holds no token and
no fact of a thread: `Objective`, `Splits` and `NoMask` hold of it as of the
arguments the walk enters. Any other property, and every property of a
former of class `ghost` or `tracked`, holds where the former has an instance
of the judgment of the property ([Traits and instances](tokens.md#traits-and-instances))
and the premises of the instance hold at its arguments: `Objective(F(...))`,
`NoMask(F(...))`, `Plain(F(...))`, `OneValue(F(...))`, and for `Splits` an
instance of `Fractional` ([`Splits`](proofs.md#splits)). The instance stands
in the place of the walk into the arguments, so `At(P, v)` is objective
whatever `P` is. A premise that reads an unknown nothing fixes yet waits for
it, as all that reads one does ([Application](syntax.md#application),
Unification): once the unknown is fixed the premise is decided, and where
it fails the judgment fails with its own error; where it is never fixed
the one error is that of the unknown, and the judgment says nothing. `#[depth(binder)]` gives its [Depth](proofs.md#depth).

An instance of a judgment is a value of it. An `external` assumes it, trusted
as every `external` is, with its row and its lemma in `model/README.md`; a
definition proves it, as the rules of `Valid` prove `Plain` of an integer
type. A property that holds of a former where it holds of an argument is an
instance with that premise, `function (T: Type, objective: Objective(T)) ->
Objective(F(T))`. Its type is the binders of the former in order, each given
to the former as itself and of the type the former states for it, then its
premises, each a judgment at a type or a proposition that the proof of the
judgment holds as a fact, as `0 < size(T)`: so the
checker applies it to the arguments of the former as they stand and asks each
premise, with no search. An instance at chosen arguments,
`Objective(Lease(1))`, or over a binder narrower than the former's, does not
fit its attribute
([Attributes](syntax.md#definitions)): what depends on an argument is a
premise. A former with no instance does not have the property, so a
declaration that leaves one out is refused where the property is asked, and
never accepted where it should not be: a `tracked` former with no instance of
`NoMask` is of its thread, never stored ([Masks](concurrency.md#invariants)).
Each polarity the library states is paired with a lemma on the reading of its
former in `model/README.md`, as each `external` is.

### The class

The class of a type is found after substitution, on the type as applied:

- a declared type or former writes its class in the place of `Type`
  ([Definitions](syntax.md#definitions)); a declared `tracked Type` is a
  token, and a declared `ghost Type` is not counted;
- a `type` is used once when a field is, and in the program when a field is,
  or when it is used once and needs a tag, having more than one constructor
  whose result types unify ([No size](proofs.md#no-size)). So with no field in
  the program or used once it is `ghost`. A mark before `type`, or else the
  class the sort of its declared type writes, states the class instead
  ([Inductive types](syntax.md#inductive-types));
- a tuple type has the class its fields give;
- a field is read as its mark holds it: a field marked `tracked` over a
  `ghost type` whose fields, as applied, may be used once is used once, as
  the binder `nodes: tracked List(Entry)` is;
- a function type is `free` when the function runs, since its value is a code
  address, and `ghost` when it is erased or tracked: a lemma, a family or a
  move of tokens. A function type to a proposition that does not run is a
  proposition (rule 4 of [Rules](#rules)). One that runs takes a value used
  once and uses it by what it runs, as closing a file and proving it closed
  does, so it is code, `free`, whatever its result. A tracked one is a
  proposition: it gives back no token, and each value of it uses the
  tokens it is given exactly once, since the body of a lambda for it is
  counted wherever the lambda stands and a hole of it is such a lambda
  ([Decided holes](proofs.md#decided-holes)). So a copy of it spends no
  token twice, since each call is given its own, and two of its values,
  which differ only in how they spend what they are given, are one. A
  function type carries
  the marks of its binders, and two are one binder for binder, mark for
  mark, of one kind;
- `Type` is `ghost`;
- a type variable has the class its sort says: `T: free Type` is `free`
  and `T: ghost Type` `ghost`; `T: linear Type` counts as `linear`, `T:
  tracked Type` as `tracked`, and `T: Type` as `linear`;
- an application whose head is a variable or a projection that does not
  reduce, and a call of a definition that does not reduce, have the class
  of the sort that ends the declared type of the head, as a variable
  does: `less(a, b)` with `less: function (a: T, b: T) -> ghost Type` is
  `ghost`. A projection that does not reduce, to a field whose type is a
  marked sort, has the class of that sort;
- a `match` that does not reduce has the class its branches share, a
  branch that is the same `match` again not counting, and counts as
  `linear` where they differ;
- anything else not known counts as `linear`.

A recursive type starts at `ghost` and is raised by its fields, so `Natural`,
`type { Zero, Successor(predecessor: Self) }`, is `ghost`. A mention of the
type inside its own fields adds nothing at its own arguments, and nothing at
others where each argument that differs is a type of the same known class as
the one in its place, since a field reads a type it is given by its class
alone: `Nest(T)` that holds a `Nest((T, T))` has the class of `T`. Any other
mention is read at its arguments.

A class is **known** when these rules give it whatever the type variables
stand for: `Pointer(T)` is `free`. "Counts as" is the class a generic body
is checked at; an instance may have another. A type is **known to be used
once** when its class is known to be `linear` or `tracked`, or a field is of
such a type, as `(a: T, access: Access(at, value))` is; it counts as
`linear`. A type that counts as `tracked` is read as known to be used once
wherever a binder or a result decides an action or a kind of function (rule
6 of [Rules](#rules),
[Where marks are written](#where-marks-are-written)). The classes of
`Pointer(T)` and `Array(T, n)` are in [Addresses](memory.md#addresses) and
[Arrays](memory.md#arrays), those of
the tokens of the library in their declarations and
[The search for tokens](tokens.md#the-search-for-tokens).

The class of an applied type is computed after substitution:
`Option(u64)` is `free`, `Option(Thread(R))` `linear`,
`Option(Equal(a, b))` `ghost`, and `Option(Access(at, value))`
`linear`, since it is used once and its constructors need a tag. A field of
a trait at an instance has the class of its type there: the `sum` of
`Addition(Natural)` is erased and that of `Addition(u64)` runs. There are no
class variables.

A mark on `Type` selects types: `free Type` the `free` ones, `linear Type`
those in the program, `tracked Type` those not in the program, `ghost
Type` the `ghost` ones, `proposition Type` the propositions, which belong
to `ghost Type` and `tracked Type` too, and `Type` all. An argument for a
binder of a marked sort must have a class the sort holds, checked at each
call (LUS2019). Where a sort is expected, a `match` is checked branch by
branch against it (LUS2019). `lowest` before a marked sort puts it at the
lowest level ([Universes](#universes)).

## Universes

`Type` has levels, inferred and never written. Each `Type` stands for an
unknown level, and checking collects constraints `a + k <= b`. A `Type` used
as a value of a `Type` lives one level up, and a type at one level is a type
at every level above. A `type` is at the `max` of the levels of the fields
of its constructors, the lowest level for none; its parameters do not count. The types the checker writes,
of a binding left to inference, a parameter left out or a cell, count as the
program's.

There is a **lowest level**, below every level. A sort marked `lowest`, as
`lowest tracked Type`, is at it: its values hold no type at any depth, and a
value of it that holds one is LUS2006. A declaration writes the mark on a
binder whose content must stay at the lowest level, as the content of an
invariant does ([Invariants](concurrency.md#invariants)). A constraint that
goes up a level into a level at most the lowest one closes a cycle.

**Blocks.** A statement of the top level **mentions** each statement that
brought into scope a name it writes, a forward declaration and its
definition being one. The statements that mention one another, directly or
through others, are one **block**: a cycle of forward declarations with the
statements it goes through. A declaration ahead that the checker reads
through a table and not by a name, an instance or a role, is read by
statements that mention nothing of it, so the statements from it to its
definition, its **stretch**, are one block with it
([A stretch](tokens.md#traits-and-instances)). Any other declaration ahead
keeps the blocks of the mentions: a top-level statement in no cycle and no
stretch is a block of its own, one that stands between such a declaration
and its definition and that the cycle does not mention back included. A block **ends** at the last statement
among its own and those of the blocks it mentions, and the blocks stand in
the order of their ends, a block after those it mentions: a block stands
where it and all it reads are written. A block is polymorphic
in its levels as one. A mention inside the block, `Self`, a recursive call,
a member of the block or a local `type`, stands at the block's levels. Any
other mention, by the program or the checker, is an **instance**: new
levels under the block's constraints. Levels are erased, so every instance
runs as the one definition. So `Z = Type; W: Z = Z;` passes, and `List(u64)`
and `List(Type)` share no level. Inside a stretch the two lines are of its
block and share its levels: `W` reads `Z` at the level `Z` is a sort of,
which goes up a level around a cycle (LUS2006).

The **constraints of a block** are those its terms need, with the types the
checker wrote. They go up a level around no cycle (LUS2006). A level that
only a proof or only a lemma's body names is the block's to choose. The
levels that the type of a cell of static memory names are **levels of the
program**, one at every mention, and the constraints of the whole program go
up a level around no cycle (LUS2006). A block's levels are the least that
refuse no program.

**Variance.** Each level of a block is, by where its terms name it, a
mention of the block itself not counting:

- *irrelevant*: only in a proof, in the sort, the parameters or the indices
  of a `type`, or at an irrelevant level of another mention. Every level of
  an `external` is irrelevant;
- *binder*: only in the types of the leading binders of the function a
  definition's body is, or of its declared type. It is irrelevant in a call
  that gives every argument, and invariant elsewhere. The parameters of a
  `type` are its former's binders, and their levels are irrelevant (above);
- *covariant*: only as a sort at a covariant place: the body of a
  definition, the type of a field, the result of a function type at such a
  place, or a covariant level of another mention;
- *invariant*: anywhere else.

Two calls of one definition are one where their arguments are one and their
levels that are not irrelevant are equal, binder levels aside where both
are calls; those equalities join the constraints. Only otherwise do they
unfold. Two mentions of a `type`, its former or a constructor are one where
their arguments and their invariant and covariant levels are one, and one
fits another where its covariant levels are at most the other's. A lemma's
levels are read by these as any definition's, though no call of it unfolds.

A function type or a tuple type stands at the `max` of the levels of its parts,
as Lean's `max u v`: the least level that far above each, and the lowest level
for none. A term fits the type asked of it where its own type is that type at
levels as low or lower, a function type by its result. Conversion makes two
sorts it meets one level. A mark on `Type` other than `lowest` does not
change its level, and belonging to `c Type` is by class
([The class](#the-class)), not by conversion. `proposition Type` has levels
as `Type` has. No sort is impredicative. The equality a `cast` is along, and
its `ap`, add no constraint: they are at every level, as in CIC^obs
([Conversion and equality](#conversion-and-equality)).

## Conversion and equality

Two terms are **convertible** when computation brings them to one form, up to
the rules below. Computation unfolds a definition, where its cycle is whole
and no argument it goes down on waits
([Termination](syntax.md#termination)), takes a `match` on a
constructor, calls a lambda, reads a field written out, and reduces the
externals of [Constants and keys](values.md#constants-and-keys) on literals.
The names of binders, their defaults, which are implicit and whether an entry
is named are not compared; a mark is part of a type. A comparison works
within the budgets of [Limits](errors.md#limits). A term whose type does
not convert with the type asked of it, and is not cast to it
([Equal types](proofs.md#equal-types)), is a type mismatch, LUS2001.

A definition written `#[unfolds_only_when_closed]` unfolds only where its
arguments are closed, mentioning no variable and no unknown, or where
conversion compares it with a value of another head. A number is no such
value: two numbers are one linear form or not (**Arithmetic**), and a call
on open arguments is an atom there, so `double(n)` does not convert with
`n + n`. `bitwise` and `to_bytes` of the library are such definitions.

**Eta.** `f` converts with `function (x) { f(x) }`. A value of a tuple type,
or of a `type` of one constructor and no index other than a quotient,
converts with that constructor applied to its projections, where there is a
field. A type of one constructor with no field, or a tuple type of none, has
one value, which every value of it is: `u: Unit` is `Unit.()`. So has a
function type into a type of one value, by eta: `f` is `function (x) { f(x)
}`, and `f(x)` is that one value. Having one value is one property of a type
([What a type is made of](#what-a-type-is-made-of)), read the same wherever
it is asked.

**Propositions.** Two proofs of one proposition convert, so two holes decided
for one goal are one value. Conversion skips
arguments, fields and items declared of a proposition, compares two
`match`es on proofs of one proposition by motive and branches only, and
compares two closures of one body by their captures, skipping those whose
type is a proposition. Two `match`es of one term that do not reduce are one
where they wait on the same value and read the same of their scope, a
variable read only through fields being compared at those fields. Two
`match`es of two terms that wait on one value are one where their motives
and their branches are one under the same new variables; a pair of the same
two terms met again inside its own branches is not one, so the comparison
ends, and two functions of one shape that call themselves are not one at a
variable, which only induction shows.

**Lemmas.** A function whose result type is a proposition is a **lemma**. A
call of it never unfolds: what uses it depends on its type alone.

**Tokens.** Two values of a declared former that has an instance of
`OneValue`, such as `Access`, `Allocation`, `Shell` or `Stake`, convert, as
two values of any type of one value do (**Eta**). Each is still used once.
Conversion reads whether a type has one value with no fact in scope: a
fact `OneValue(T)` proves a goal and never makes two values of `T` one,
since a conversion that read hypotheses would make `0` one with `1` under
a false one.

**Declared formers.** Two applications of one declared former convert where
their arguments do, and the search for a value solves an unknown argument
by the other side's ([Unification](syntax.md#application)). A declared
former is not injective: no rule takes two of its applications apart, so
the unification of a `match` leaves their equation
([`match`](syntax.md#match)), and an `Equal` of two of them is compared by
its arguments. Every level of an `external` is irrelevant
([Universes](#universes)), so an injective `Pointer` would map the types
of every level into one, as an injective `type` would (below).

**Equality.** `Equal(a, b)` at `T` is a proposition computed from the head of
`T`, by the first row that applies:

| `T` | `Equal(a, b)` |
|---|---|
| a proposition | `Unit` |
| a function type `function (x: A) -> B` | `function (x: A) -> Equal(a(x), b(x))` |
| `proposition Type`, or any sort where `a` and `b` are propositions | `(to: function (p: a) -> b, back: function (q: b) -> a)` |
| a declared former with a view `v` into a number system ([Decided arithmetic](proofs.md#decided-arithmetic)) | `Equal(v(a), v(b))` |
| a tuple type | the tuple of the equalities of the fields, each under the earlier ones |
| a `type`, `a` and `b` written with one constructor | the tuple of the equalities of its fields, each under the earlier ones |
| a `type` of one constructor, `a` or `b` not written with it | the same, that side read by **Eta**, whatever indices the constructor refines |
| a `type`, `a` and `b` written with two constructors | `Empty` |
| `Quotient(r, T = U, objective = o)`, `a` and `b` written `.Class(u)` and `.Class(v)` | `Equivalent(r, u, v, T = U, objective = o)` |
| `Type`: two function types of one kind | the equality of the parameter types, and under it of the result types; `Empty` for different counts of parameters, or where a binder or the result has two marks ([Classes](#classes): two function types are one mark for mark) |
| `Type`: two tuple types, a some-type among them ([Tuple types](syntax.md#tuple-types)) | the equality of each field type, under the earlier fields cast; `Empty` for different lengths |
| `Type`: two function types of two kinds | `Empty` |
| `Type`: two different formers, or a former and a function type, neither a proposition | `Empty` |
| `Type`: two applications of one former | what its constructors hold (**Two applications of one `type`**) |

Each field of these tuples is named by the field it is the equality of, so
`same.predecessor` of `same: Equal(.Successor(a), .Successor(b))` is
`Equal(a, b)`; the tuple of two propositions names its fields `to` and
`back`, as the row writes. A field whose type mentions earlier fields is compared as CIC^obs compares a
dependent pair: the field of `a` is cast along `ap` of its type over the
earlier fields, and is equal there to the field of `b`. Where a side is stuck
the equality is stuck, but at a type of one constructor; there, where neither
side is written with the constructor and the type reaches itself through its
fields, the equality stays as written, since reading both sides by **Eta**
would never end. Two function types are
of one kind where conversion makes them one, and where a computed class is not
known yet their equality stays as written. A view is injective, so an `Equal`
of two values of a declared former with a view and one of their numbers
convert: two words at a fixed width are compared by their numbers. The view
is the instance of `View` the table holds at the former. A `type` keeps its
row by its constructors, which injectivity makes say the same, so its
equality does not change with where an instance stands; decided arithmetic
and decided equality read it through its view
([Decided arithmetic](proofs.md#decided-arithmetic)). Floats, addresses and
arrays are compared as the types they stand for ([Cells and paths](memory.md),
[Literals](values.md#literals)). Any other two equalities are compared by
their arguments.

The equality of two types of one shape is a tuple with no names: for two
function types, the equality of the type of each binder and then of the
results; for two tuple types, of the type of each field; for one `type` at two
runs of arguments, what its constructors hold (below). Each is under the
binders, or the fields, before it: `function (x: A) -> Equal(B(x), B'(cast(A,
A', _, x)))`. It is never the equality of the arguments: `Equal(List(A),
List(B))` gives `Equal(A, B)` because a field is of type `A`, and a `type`
whose fields do not name a parameter says nothing of it. So no former is
injective in an argument for its own sake. A `type` stands at the level of
its fields, not of its parameters, so `Phantom = type (T: Type) { Phantom }`
is at the lowest level whatever `T` is; made injective in `T`, it would map
the types of every level into the lowest one one to one, which with
`classical.lus` proves `Empty` (Hur's argument against injective type
constructors). Two applications of a declared former are compared by their
arguments (**Declared formers**). The equality of two applications of a
`type` that holds itself holds itself: the two are compared one level at a
time, and two equalities that are being compared are one where they are met
again inside what they stand for.

**Two applications of one `type`.** A value of a `type` is a constructor and
its fields, and it holds more than they say: a constructor that fixes an index
holds the equation of its index (**Indexed types**), and the classes of a
quotient are one by its relation, not by their values. The equality of two
applications of one former holds all of it, as CIC^obs reads an inductive
type once Fordism has made each index a parameter and each equation a field
(Pujet, Leray and Tabareau, TOPLAS 2025, sections 5.1 and 5.2). For each
constructor, in order:

- for each field, the equality of its two types, under the fields before it
  cast;
- where the type has an index, under all the fields, the equality of the two
  equations of the indices. The equation is the equality of two tuples at
  the telescope of the indices (**Equality**, a tuple type): the indices of
  the type, and those the constructor gives at the fields. So it is
  `Equal(X, x, y)` where there is one index, `x` the index of the type and
  `y` what the constructor gives, and where there are several the tuple of
  the equations, each under those before it: an index whose type reads an
  earlier one is compared as a field of any tuple is, cast along the
  equations before it. The two are propositions, so their equality is
  `(to, back)`.

Then, for a quotient, under two values `x` and `y` of the first type's `T`,
the equality of `Equivalent(r, x, y)` and `Equivalent(r', cast(x), cast(y))`
at the second: the classes the two relations make one agree along the cast,
as the equality of two quotient types of CC^obs asks (Pujet and Tabareau,
POPL 2022). Two relations that join the same values give one type, so their
least equivalences are compared, not the relations as written.

So `Equal(IsZero(0), IsZero(1))`, with `IsZero = type (n: Natural) { Yes:
Self(0) }`, holds only where `0 == 0` gives `1 == 0`, and `Equal(Quotient(r),
Quotient(r'))` only where `r` and `r'` join the same values: read by their
fields alone, either would cast a value to a type that does not hold it, and
prove `Empty`.

`.Reflexivity` proves `Equal(a, a)`. Two proofs of one equality are one, which
the K rule of [`match`](syntax.md#match) rests on. Function and propositional
extensionality are proofs, not externals: `same: Equal(f, g) = function (x) {
add_zero(x) };`.

**Quotients.** `Quotient(T, Related, objective)` is the values of `T`, where
related values are one. `.Class(value)` makes one, held as its value with no
tag ([Layout](compilation.md#layout)). Two classes are equal where their values
are `Equivalent(Related, u, v)`, the least equivalence that holds `Related`.
Its constructor that joins two steps holds a value no index fixes, so both
ask `Objective(T)` (rule 4 of [Rules](#rules)). `.Class` is no record: no
eta, path or index unification reads it, and two equal classes say nothing
more of their values ([Decided equality](proofs.md#decided-equality)). Of
every other `type`, two values are one exactly where one constructor builds
them of equal fields. A rule that takes two values apart by their
constructors, or tells two apart by them, reads first which of the two a
`type` is. Only a
`match` reads the value, and its result is one for related values
([`match`](syntax.md#match)).

**Cast.** `cast(A, B, e, x)`, with `e: Equal(A, B)` and `x: A`, is a
primitive value of `B` that computes on the types and the value: between
function types, a lambda casting its argument back and its result forward;
between tuple types, or between applications of one `type` on a value
written with a constructor, field by field, and on any value of a `type` of
one constructor and no index, read by **Eta**; on a quotient, the class of the
cast value; between propositions, the value. It compiles to its value. A
`match` on a proof `e: Equal(a, b)` whose motive is a type, whose one branch
refines a variable `b` to `a`, and where nothing else in scope names `b`, is
`cast(F(a), F(b), ap(F, a, b, e), branch)`, and the same the other way; the
branch is read with `b` as `a`, held as `b` is. The prelude's `cast(Family,
value, equal)` is such a `match`.

**Ap.** `ap(F, a, b, e)`, with `F` a function of one binder to a sort `S`,
proves `Equal(F(a), F(b))` at `S`. The proof `e` of a `cast` or of an `ap`
states its two sides in either order: equality is symmetric, and no rule reads
the proof. It has no level of its own and adds no
constraint ([Universes](#universes)). Only the checker writes it, for the casts
it writes.

**Cast-Reflexivity.** Where `A` and `B` convert, `cast(A, B, e, x)` converts
with `x`, whatever `e` is. The comparison solves no unknown: where `A` or `B`
holds one, the cast waits for it, as all that reads an unknown does
([Application](syntax.md#application), Unification), and is read once it
is solved.

**Indexed types.** A constructor whose result fixes an index holds the equality
of that index with the index of the value. Where the program builds it, that
equality is `.Reflexivity`, and nothing is written. A `cast` between two
applications of such a type, on a value written with a constructor, computes
where the type the constructor gives at the cast fields converts with the
second type: the constructor then stands there, its fields cast. Otherwise the
cast waits: it is a constructor under a `cast`, at an index equal to its own
by the equation the equality it is cast along carries, and not convertible
with it, and a `match` on it waits with it. A path on it is
the field cast along it ([Paths](memory.md#paths)): the constructor holds the
equality of its index, so the cast is the constructor of the fields cast, and
only a `match` would read the fields at the index the constructor is not at. A closed equality of two indices computes, so
a closed cast does not wait. Such a type has no eta. A `match` on a value of a type of one constructor that is a proof or
has no field is that constructor's branch once the indices convert, whatever
the value is: with `p: Equal(a, a)`, `match p { .Reflexivity { v } }` is `v`.
Comparing indices there solves no unknown.

**Arithmetic.** Two values of one number system, `Natural`, `Integer`, `Part`
or `Rational`, convert where they are one linear form: a constant plus atoms
with coefficients. The library states which function of a system is its sum,
its difference, its negation and its product
([Decided arithmetic](proofs.md#decided-arithmetic)), and conversion reads
those: the sum, the difference and the negation as such, and a product only
where a factor is closed, so the forms stay linear. Two values that one linear
form gives are equal by the laws of the system, which the role names as
lemmas of the library and the rules check as they check any lemma: so a
conversion that reads them states nothing the library has not proved, at
`Part` and `Rational` as at `Natural`. A literal is a constant,
and so is a constructor of the system on constants: `.Zero` is 0,
`.Successor(m)` is `m + 1`, `.NonNegative(m)` is `m` and `.Negative(p)` is
`-(p + 1)`. The difference of `Natural` that holds a proof of `b <= a` is
exactly `a - b`: the proof rules out truncation
([Operators](values.md#operators)). Anything else is an atom, compared by
conversion. The rule reads no hypothesis: `Array(T, a + b)` is `Array(T, b +
a)`, while `Array(T, n)` against `Array(T, m)` with `Equal(n, m)` in scope is
a `cast` ([Equal types](proofs.md#equal-types)).

**Rules of computation.** A definition whose type is a function to
`Computes(lhs, rhs)` is a lemma and a rule: a call that is
stuck and matches `lhs` is read as `rhs`. `lhs` is a call of a definition or
of a declared member on patterns: parameters of the lemma, constructors,
types or calls on patterns, and literals, a `Natural` literal matching
`.Zero` and `.Successor` and a list matching `.Prepend` of each item and
then `.Nil`. A parameter that appears twice matches where its two values
convert. A parameter `lhs` does not name is a condition, and its type is a
proposition. A lemma to `Computes` whose `lhs` is no such call, or with a
parameter `lhs` does not name whose type is no proposition, states no rule
(LUS2051). A rule does not fire in evaluation. The type is read as the
lemma's statement writes it: a function type whose result is written
`Computes(...)`, or `Computes(...)` itself. `Computes` is a definition of the
prelude, so a type written through another name that gives it is a lemma
and states no rule, as one whose result is the proposition `Computes`
computes to. A function of no binders is a function: its rule is its lemma
called with no argument.

A rule with no condition is read by conversion, by whoever reads the head of
a value, as the rule of a call does of the type of what is called, and by the
procedures of [Decided arithmetic](proofs.md#decided-arithmetic) and
[Decided equality](proofs.md#decided-equality): a call whose definition
computes is computed, and one that waits is read by the rule, before what it
waits on is looked at.

A rule may have conditions: `function (..., condition: G) -> Computes(lhs,
rhs)`, with `G` a goal of [Decided holes](proofs.md#decided-holes). Such a rule is read only by
the two decided procedures, never by conversion. Its condition is a hole,
decided where the rule is read; where it is neither decided nor refuted, the
goal is checked under each case. What the rule gives there is an equation the
procedure adds to what it reads, the lemma at the values matched and at the
proof of each condition, not a reading of the call, so a rule with a
condition is asked neither to end nor to join. The procedure matches `lhs` up to
the equations it holds: where `lhs` names a call at a position, each value
it holds equal to the argument there is read in its place, so `f(g(x))`
matches where `y == g(x)` is held and `f(y)` is read.

The lemma of a rule stands in the file that defines the head of `lhs`. The
rule computes in the [blocks](#universes) of that file that stand after the
block of its lemma, and in every module that reaches the file. A block stands
after the lemma where it ends after the lemma's block ends, which is the last
statement among the lemma and all it mentions, or where it mentions the
lemma: so no proof rests on the rule it proves, whatever the lemma is proved
by, and the rules on a head are all in one file. Conversion then means the
same in every module that sees the head, a term typed in one module is typed
in another, and no two modules that know nothing of each other state rules
whose left sides meet: every pair is checked where someone can change one of
the two. A fact about a definition of another module is a lemma to `Equal`,
used by `cast` ([Equal types](proofs.md#equal-types)). A lemma that states a
rule is refused, LUS2051, where the head of `lhs` is of another module. A
rule with no condition is refused too unless it keeps conversion decidable:

- it ends: `rhs` is below `lhs` in the recursive path order with a status
  for each member, where a definition is above every one whose body is
  written before its own and every definition of a module its own reaches,
  and constructors, types and literals are below every definition.
  `rhs` is read as parameters and members applied, a list as its
  constructors: one that holds a function, a `match` or a parameter
  applied is not shown to end. Two calls of one member are compared by the
  multiset of their arguments or lexicographically, the arguments in the
  order of the binders but those another binder's type reads, which come
  last. A member has one status in every rule: those of the rules of its
  file are one choice under which every rule of the file ends, multiset
  first where both serve, and a member no rule of its file compares two
  calls of is multiset;
- its pairs with the rules join: where `lhs` and a call inside the left side
  of a rule in force, or that left side whole, match one term, the term read
  by each rule gives two values that convert. So does a call of the head of
  `lhs` inside `lhs` itself. Two left sides that match no term together ask
  nothing;
- it joins the definitions: with each call of `lhs` computed one step by its
  definition, what `lhs` comes to converts with `rhs`. Where a call computes
  to a `match` on a parameter, the parameter is split into its constructors,
  once, and the same is asked at each; a call that does not compute asks
  nothing, and one whose step waits on anything but a parameter, where a
  call in its arguments computed, is the call at those arguments.

The pairs are compared by conversion with every rule in force, the new one
too.

**Rules of a goal.** A definition whose type is a function to `Gives(G)` of
the prelude, `public Gives = function (P: Type) -> Type { P }`, is a lemma
and a rule of the goal `G`, read off its type as written, as a rule of
computation is: `Gives(G)` is `G`, so through another name it is a lemma
of `G` and states no rule. A function of no binders states a rule too, proved by
its call. A hole ([Decided holes](proofs.md#decided-holes))
whose type matches `G`, where no decider of its head proves it, is proved by
the lemma. The head need have no decider: a former a program declares, as
`external Sorted: function (items: List(u64)) -> proposition Type;`, takes
rules of a goal in its file as `Full` takes them in the prelude, and a hole
of it is proved by them alone; the rule is a lemma the rules checked, so
what it proves holds. `G` is a member applied to patterns, as `lhs` is, a
former among them: `Full(content_at(cells, at))`. A binder `G` does not name is a
condition, a goal of class `ghost` or a proposition, decided where the rule
is read; where it is neither decided nor refuted, the goal is checked under
each case. Such a rule is read by the driver of goals alone, never by
conversion, and is asked neither to end nor to join. It stands in the file of
the head of `G`, and is refused elsewhere (LUS2051), and computes where a
rule of computation would. A goal is
stated one way: a judgment the rules read off a type by its walk
([What a type is made of](#what-a-type-is-made-of)), as `Objective`, is
stated at a former by an instance, and a rule of it is refused (LUS2051); an
equation of two values is a rule of computation; any other goal, as
`Filled(v)`, is a rule of a goal.

## References

- Atkey, *The Syntax and Semantics of Quantitative Type Theory*, LICS 2018.
- McBride, *I Got Plenty o' Nuttin'*, 2016. The classes `{0, 1, w}`.
- Brady, *Idris 2: Quantitative Type Theory in Practice*, ECOOP 2021.
- Theocharis and Brady, *Type Theory With Erasure*, 2026. Erasure and
  non-interference; rule 5 of [Rules](#rules) is outside it.
- Letouzey, *Extraction in Coq: An Overview*, CiE 2008. Rule 5 of
  [Rules](#rules).
- Krishnaswami, Pradic and Benton, *Integrating Linear and Dependent Types*,
  POPL 2015. Rule 6 of [Rules](#rules).
- Lattuada et al., *Verus: Verifying Rust Programs using Linear Ghost
  Types*, OOPSLA 2023. `tracked` ([Classes](#classes)).
- Altenkirch, McBride and Swierstra, *Observational Equality, Now!*, PLPV
  2007; Pujet and Tabareau, *Observational Equality: Now for Good*, POPL
  2022, the equality of two quotient types; Pujet, Leray and Tabareau,
  *Observational Equality Meets CIC*, TOPLAS 2025, sections 5.1 and 5.2: two
  applications of an inductive type are equal by the types of the
  arguments of its constructors, not by its parameters, and its indices are
  parameters with an equation each (Fordism)
  ([Conversion and equality](#conversion-and-equality)).
- Hur, *Agda with the excluded middle is inconsistent?*, Agda mailing list,
  2010: injective type constructors and the excluded middle prove `False`.
  No former is injective in an argument here, and neither Lean nor Rocq
  assumes it ([Conversion and equality](#conversion-and-equality)).
