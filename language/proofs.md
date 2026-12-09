# Proofs

A proposition is an inductive type. A proof is a value of it, in an erased
position. Proofs come from:

- library lemmas: total definitions, checked like any other code;
- a decision that runs: a function returning `Decision(P)`, whose `.Yes` brings
  an erased proof of `P` into scope and whose `.No` an erased refutation; in the
  program `Decision` is one tag;
- a `match`: the refinement and the hypothesis of each branch
  ([`match`](syntax.md#match));
- a declaration whose type is a proposition, an assumption about the machine.
  These, the facts declared functions give, and `choice` of the classical
  module where a program imports it
  ([The classical module](#the-classical-module)), are the only unproved
  statements in a program;
- a hole `_`, for what the checker decides: linear arithmetic over the numbers
  ([Decided arithmetic](#decided-arithmetic)), equalities
  ([Decided equality](#decided-equality)), the judgments of a type (`depth`,
  [`Splits`](#splits), [`Objective`](#objective),
  [`Capturable`](#capturable), [`NoSize`](#no-size), [`Plain`](#valid),
  [`OneValue`](#onevalue) and `NoMask` ([Invariants](concurrency.md#invariants)))
  and the forms of bytes ([`Valid`](#valid)). A judgment but `Plain` is a
  proposition: it is read off a type, so it holds at every view and one proof
  of it is as good as another, and a lambda captures it
  ([Functions](syntax.md#functions)). `Plain` is a function type, objective
  as one.

## Decided holes

These hold of a hole of every kind.

**One value.** A binder or a hole whose type has one value that
constructors build is that value ([Rules](theory.md#rules), rule 5): a tuple
type, or a `type` of one constructor and no index other than a quotient,
each of whose fields has such a value. Such a binder is left out of a call,
and such a field of a result is not given. A proposition, a token and a
function type into a type of one value have one value too
([`OneValue`](#onevalue)), which says only that two of their values are
one: no value of them is made from nothing. A token is found by the search
([The search for tokens](tokens.md#the-search-for-tokens)), a proof is
decided as a goal, and a function type is decided under its parameters
(below).

**One constructor.** A hole whose type is a `type` of one constructor is that
constructor. The equations of its indices are decided
([Decided equality](#decided-equality)), and each field is a hole. So a record
of goals is decided field by field: `both: (low: a <= b, high: b <= a) = _;`.

**Under parameters.** A hole whose type is a function type into a goal is
decided under its parameters, which are hypotheses there. A bare `_` is read
as the lambda `function (h) { _ }`, of the kind of that type. `Not(P)` is
such a type. A lambda for a tracked function type uses each token it takes
exactly once ([Functions](syntax.md#functions)), and a goal uses none: so a
hole of a tracked function type that takes a token, as `tracked function
(token: Access(at, value)) -> Unit`, is refused by the count of uses
([Classes](theory.md#classes)), and no token is lost
through a proof made from nothing.

**Contradiction.** Any contradiction in scope decides a hole of any kind. The
contradictions are:

- a hypothesis that computes to `Empty`;
- a value in scope of a type no constructor of which can be built
  ([Rules](theory.md#rules), rule 5), refuted by the `match` with no branch
  on it, or, of a tuple type, on its field of such a type;
- hypotheses that [Decided arithmetic](#decided-arithmetic) refutes;
- two different constructors made equal, of a type that is no proposition
  (at a proposition `Equal` is `Unit`:
  [Conversion and equality](theory.md#conversion-and-equality), Equality);
- a value made equal to a term that holds it under constructors;
- a difference whose two sides the closure of
  [Decided equality](#decided-equality) makes equal.

The proof is a proof of `Empty` and the `match` with no branch on it. A branch
whose hypotheses contradict still gives a value of its type
([`match`](syntax.md#match)).

**Cases.** A goal that waits on a `match` stuck on a variable `s` of a `type`
is decided by cases: the `match` on `s`, one branch per constructor the
unification of [`match`](syntax.md#match) leaves, where the goal and the
hypotheses that wait on `s` reduce. A hypothesis that waits on such a
`match` gives the cases as the goal does, whether it is a parameter the goal
opens (**Under parameters**) or one of the scope: with `h: phase(x) ==
.Held`, where no case of `phase` gives `.Held`, the goal `Empty` waits on
nothing and is decided by the cases of what `phase(x)` waits on, each of
which refutes `h`. An equality is split as a refutation is:
`Equal(next(next(next(c))), c)` over three colours holds in each case. A goal
that waits on a `match` stuck on a value `e` that is no variable, as a call or
a field of one, takes `e` over by a new variable:
`(function (s, h: Equal(e, s), h1: H1(s), ...) { match s { ... } })(e,
.Reflexivity, h1, ...)`, each hypothesis that reads `e` read with `s` in its
place where it types so. One that does not, as `Equal(at_offset(a, e), b)`
with `a: Pointer(Array(T, e))`, whose `a` stays of its type at `e`, is no
binder of that function and stays as it is. Each branch then has
`Equal(e, .C(fields))` and those hypotheses at the constructor. A goal is split only where the procedure that read it did not
prove it, and in each branch it is asked again, split again where it still
waits. A field a split gives is split again only at a type of another
former than the splits it comes from, so `power_of_two(x)` splits `x` and
not the predecessor its second case computes to: a case deeper is written
with a `match`. A split of an inversion ([Decided equality](#decided-equality),
Inversion) is taken whatever splits it comes from, since one case of it lives. The branches are a budget, `splits`
([Limits](errors.md#limits)).

**Disjunction.** A goal that is an erased `type` of two constructors or
more, each of which holds one field or more, each a proposition or such a
disjunction, is decided as their disjunction. A constructor of no field is
a value and no case: a type with one is data, as an enumeration of `ghost`
constructors is, and a hole of it is decided only where its type has one
value (**One value**). A case whose fields the hypotheses prove is the
goal. Otherwise
the hypotheses with every case negated are refuted together: the term is a
`match` on the decision of the first case (`decide`,
[Operators](values.md#operators)), whose `.Yes` is that case and whose `.No`
holds its refutation for the cases after it, down to the last, which is
decided under every refutation before it. A case of one field that has a
decision is taken in turn; a case with none, at most one, is the last.
`Lexicographic` ([Termination](syntax.md#termination)) and `Or` are such
goals: with `a <= c` and `b < d`, `a` goes down or stays and `b` goes down.

**When.** A hole whose type holds no unknown where it stands is decided there,
under the hypotheses there. Any other waits on its unknowns, and is decided
once they are solved, or at the end of its definition, a hole of a judgment as
one of arithmetic. A `_` whose type waits on an unknown is a decided hole at
the end of its definition when its type is then a goal, and is erased. The
length proof a list given for an array carries ([The length of a content](memory.md#the-length-of-a-content))
is decided where it stands. A goal the search for a token asks is decided where
its statement stands
([The search for tokens](tokens.md#the-search-for-tokens)); a hole of the
program it needs is decided then, under the hypotheses where that hole stands.
The measure a recursion is still searching holds no hole back
([`loop`](values.md#loop)). A hole in a `type` written in a block is decided at
the end of that `type`.

**Failure.** A goal no procedure answers is the error of the procedure or the
judgment it asks, given in its section; which of two procedures that read
one goal gives it is said in [Decided equality](#decided-equality), Two
procedures.

**The term.** In the core a decided hole is a `decided` term of its goal,
which the rules check. So a wider search adds no trust. Two proofs of
one proposition convert ([Conversion and equality](theory.md#conversion-and-equality)),
so `nth(items, index, _)` written twice is one value.

**A proof beside a value** is a tuple with a `ghost` field,
`(got: T, same: Equal(got, stored))`, which erases to the value. Transport is
`cast` ([Conversion and equality](theory.md#conversion-and-equality)).

## Decided arithmetic

**Goals.** A hole in an erased position ([Application](syntax.md#application))
whose expected type is one of these is decided by the checker:
`mid_ok: mid < length(items) = _;`.

- `Equal` and the two orders over `Natural`, over `Integer`, over `Part` and
  over `Rational`;
- `Empty`;
- `Not(P)`: the goal is `Empty`, with `P` a hypothesis;
- the disjunctions of [Decided holes](#decided-holes);
- `Full(content)` (below).

A goal that is no goal form is computed, one call at a time, until it is one.
`Less` and `LessOrEqual` at a number system, whose instance is not filled yet,
are that system's order.

**Terms.** The procedure reads the terms of the four number systems in two
sorts: the integer sort, of `Natural` and `Integer`, and the rational sort, of
`Part` and `Rational`.

- Literals and the constructors of each system are their numbers. A term that
  computes to a closed number is that number: `power_of_two(3)`, `natural(5)`,
  and a name a binding or a pattern made a number.
- Each operation of a number system is read as that operation, whatever the
  body of the definition that plays it
  ([Conversion and equality](theory.md#conversion-and-equality), Arithmetic).
  Conversion reads the operations that keep a form linear. The procedure reads
  them all: a product, a quotient and a remainder, the minimum and the
  maximum, the truncated difference and the half.
- A product by a closed number, and a quotient or a remainder by one, are
  exact: the integer sort is linear integer arithmetic with division by a
  constant. A quotient or a remainder by a term that is not closed is bounded
  under the sign of its divisor.
- A product of two terms neither of which is closed is a number of its own, the
  same for the same factors in any order (The facts of products, below).
- A `Natural` is never below zero. A `Part` is above zero, and so is a product
  of parts. A `Rational` has either sign. Each rests on the laws of the type the
  library states.
- A **view** reads a type in a number system: an instance of the trait `View`
  of the prelude at the former of the type, which gives the number of a value,
  into `Natural` or `Integer`, its injectivity and its range, as `natural` on
  the unsigned words and `integer` on the signed ones. A program declares one
  for a type of its own, whose former takes arguments or none, and the type is
  read as the words are. An equation, a
  difference or a negated difference of two values of the type is read as one
  of their numbers, and a goal `a == b` is the goal of their numbers. Each atom
  that is the number of a value through its view is stated in its range,
  whatever it is written as where the procedure meets it first.

Any other call is read through its definition where conversion reduces it, one
step at a time, each result read again by its head. Where it is stuck it is an
**atom**, the call as written, whose arguments are not read:
`natural(count)`, `length(items)`, a stuck `match`. A definition written
`#[unfolds_only_when_closed]` is read as conversion reads it
([Conversion and equality](theory.md#conversion-and-equality)). Two atoms of one type are one unknown when they convert,
and so are two calls of one operation on arguments that convert.

**Hypotheses.** The hypotheses of a hole are:

- every erased variable in scope whose type has a goal form, and every such
  field a pattern matched with `_` or left out ([`match`](syntax.md#match));
- the erased fields of a record, a tuple or a type of one constructor in scope,
  at any depth ([Records](memory.md#records));
- the equation an operator gives ([Operators](values.md#operators)) and the
  fact a statement `e;` leaves ([Blocks](syntax.md#blocks));
- the facts the checker states of the tokens in scope
  ([The search for tokens](tokens.md#the-search-for-tokens));
- the hypotheses of each branch, `Equal(e, .C(fields))` and the index
  equations unification left open ([`match`](syntax.md#match));
- the equations the rules of [Contents](#contents) give;
- the equations [Decided equality](#decided-equality) shares, and the ranges
  of the views.

Every hypothesis in scope is read; a hole sets no bound on them. A hypothesis
`function (g1: G1, .., gk: Gk) -> R`, with one parameter or more, each `G` and
`R` an order or an `Equal` over `Natural` or `Integer` that says nothing of a
parameter, holds `R` where every `G` holds. A function type to `Empty` is a
negation. Any other function type states nothing. `Not(Not(P))` is read as
`P`. An `Equal` or a `Not(Equal)` between terms that are no numbers states
nothing here; [Decided equality](#decided-equality) reads it.

**The facts of products.** Where values found break the goal and give a
product of the integer sort a value other than the product of its factors, the
checker states more facts, and decides again: each fact that names a product
or a factor, a fact that holds under a condition with its condition, times each proper divisor of the product; for
each `x * y`, each bound of `x` times each bound of `y` (a bound being a fact
of one unknown, or `x >= 0`); and for two integers of either sign that a
product joins, the products of their bounds. Each is the product of two facts
at least zero. The set is read off the problem, not off the search.

**Outcomes.** Both sorts are decidable, and the procedure is complete on both.
Without a product the goal holds, or the error is a counterexample (LUS3001):
numbers for the atoms that satisfy the hypotheses and break the goal, an
integer for each of the integer sort, negative where the goal needs it, and
`m/n` in lowest terms for each of the rational sort. With a product there is a third outcome, not decided (LUS3008),
which shows the values and the product they break. The error names each
hypothesis it read, or where it comes from. Atoms are opaque: with
`Equal(items, .Prepend(item, tail))` in scope a counterexample may give
`length(items)` and `length(tail)` numbers no list has, and the missing fact is
a lemma.

### Contents

Before a goal is decided and before a read is checked, the
checker brings each cell read off a list of contents and each length of one to
a constructor where it can. It does so by the rules of computation the library
states over lists ([Conversion and equality](theory.md#conversion-and-equality),
Rules of computation), those with a condition among them, each condition a
hole decided where the rule is read. Where a condition is neither decided nor
refuted, the goal is checked under each case and holds where both hold;
otherwise the error shows the failing side. A cell out of range reads
`.Uninitialized`, and a write out of range changes nothing.

**`Full`.** `Full(content)` of the prelude says that a content is full:

```
public Filled = function (T: Type = _, value: T) -> ghost Type { FilledRep(layout(T), rep(value)) };

public Full = ghost type (T: Type = _, content: Content(T)) {
    public (value: T = _, filled: Filled(value)): Self(.Initialized(value)),
};
```

It is a goal form, and a read asks it ([`Access`](memory.md#access)). A hole of
it is the one constructor of `Full` ([Decided holes](#decided-holes)): the
content is decided equal to `.Initialized(v)`, and `Filled(v)` is a hole. A
rule of the library gives `Full` of another content
([Conversion and equality](theory.md#conversion-and-equality), Rules of a
goal), as of a cell below the length of cells that are filled
(`content_of_filled_cells_is_full`). Where a condition splits, each side holds such
a value, by the `match` of the split. A content that is the `match` of a
scrutinee is full under a `match` on it again. Any other content is not, and
the read is LUS4005.

**`Filled`.** `Filled(value)` says that every cell of every array in `value`,
at any depth, is full, so `Full` is deep. It is defined over the layout of `T`
([Layout](memory.md#layout)). A hole of it is decided by looking at `T`, then
at the value (LUS4005):

- at a type that holds no array, every value is filled. A type holds an array
  when it is an `Array`, has a field in the program that holds one, or is
  `Unaligned` of one; an address and a function type hold none;
- at an array, the cells are read as the list is written, each cell
  `.Initialized(x)` with `x` filled, by the rules of the library over lists; a
  cell `.Uninitialized` fails;
- a tuple or a `type` whose layout computes is read field by field, and
  `pack(x)` at `Unaligned(U)` at `U`;
- a rule the library states gives `Filled` of a value, or `FilledCells` of
  cells, under a condition
  ([Conversion and equality](theory.md#conversion-and-equality), Rules of a
  goal), the condition a hole decided where the rule is read, as a rule of
  [Contents](#contents) is: so an element `nth(items, i, _)` of a list whose
  cells `contents(items)` are all filled is filled
  (`element_of_filled_contents_is_filled`), and `append`, `replicate`,
  `take`, `drop` and `update` of filled cells are filled;
- a fact `Filled(v)` or `FilledCells(cells)`, or `function (value: T) ->
  Filled(value)`, answers for what is not written, and a value in hand is
  filled by `held(value)`, which only the checker writes and the rules take
  of a value in hand alone ([Forgetting](memory.md#forgetting));
- a type whose layout is not known may hold an array, and needs such a fact.

```
public Solid = function (T: Type) -> ghost Type { function (value: ghost T) -> Filled(value) };
```

`Solid(T)` is `Filled` of every value of `T`, decided where `T` holds no array.
Its binder is erased, so it holds at a `linear` type as at a `free` one. A
generic function that reads a `T` whole takes `solid: Solid(T)`.

## Decided equality

A hole whose expected type is `Equal(a, b)`, at any type, is decided by
congruence closure over the `Equal` hypotheses in scope. A lemma is no
hypothesis: the closure uses what a program calls, and instantiates none.

- Both sides and every hypothesis are first brought to normal form by
  computation, which includes the externals that reduce on literals
  ([Constants and keys](values.md#constants-and-keys)) and the rules of
  [Contents](#contents). The closure itself does not compute. Two sides that
  convert ([Application](syntax.md#application)) are proved by `.Reflexivity`.
- `a` and `b` are equal when the hypotheses say so up to symmetry,
  transitivity and congruence.
- Congruence is taken at each argument whose position the type of the result
  does not mention; an argument whose binder is a proposition is skipped, so
  `nth(items, i, p)` and `nth(items, j, q)` are equal where `i` and `j` are.
  Where a later parameter's type mentions a position whose arguments differ,
  the later argument of one call is cast along the equation
  ([Conversion and equality](theory.md#conversion-and-equality)) and compared
  with the other's. Where the type of the result mentions such a position,
  the two calls are of two types, and one of them cast along the equation of
  those types is equal to the other: with `f` of result type `R(x)` and
  `e: Equal(R(a), R(b))`, `cast(R(a), R(b), e, f(a))` and `f(b)` are equal
  where `a` and `b` are. This holds of every function, as congruence does.
  So `at_offset(at, i, count = r)`, cast to the type of
  `at_offset(at, i, count = m)`, is that address where `r == m`.
- A field `e.f` whose type does not depend on the value is the function that
  takes the field, applied to `e`. A hypothesis `Equal(e, (a, b))` says
  `Equal(e.f, a)` of each such field.
- Two values built by one constructor at one type are equal where their
  fields are, as `Equal` reads them
  ([Conversion and equality](theory.md#conversion-and-equality), Equality):
  the type fixes the parameters and the indices of the constructor, so a
  field its result reads is compared as any other. A value of a tuple type,
  or of a `type` of one constructor with an index or none, is read as that
  constructor at its fields: with `Q = type { (x: Natural, small: x < 10) }`,
  `a.x == b.x` gives `a == b`, and the proofs are one. The equation of its
  indices a value holds is not read: with `b: I(k)`, a field of `b` that the
  index fixes is not known equal to `k`, which a `match` on `b` gives.
- No congruence is taken under a call that is no term (rule 6 of
  [Rules](theory.md#rules)).

**Two procedures.** Decided equality and
[Decided arithmetic](#decided-arithmetic) share every equality between terms
they both see, to a fixpoint. A number inside a term the closure reads is
named first, so `Equal(.Some(a), .Some(b + 1))` gives `a == b + 1`, and two
`Natural`, `Integer` or `Part` arguments are equal where the arithmetic decides
it. A call of an operation of a number is one number to the closure, which it
does not open. An equation or a difference of a type with a view is read
through the view: two values of the type that the closure makes equal give
the arithmetic the equation of their numbers, and two arguments of the type
are equal where the arithmetic decides their numbers equal, since the view is
injective. So `natural(x) == natural(y)` of two `u8` makes `f(x)` and `f(y)`
one. The integers are not convex: `1 <= x`, `x <= 2`,
`g(1) == a` and `g(2) == a` give `g(x) == a` with neither `x == 1` nor `x == 2`
implied. Where the two procedures do not prove a goal, two numbers that would
make two calls one, and that neither proves equal, are split on by cases: the
`match` on the decision of their equation, each branch asked again with its
side among the hypotheses ([Decided holes](#decided-holes), Cases). Two values
of a type with a view are split on the equation of their numbers.
Within the budget of the splits this decides every goal the two theories
together decide. A goal both read, `Equal` at a number system, that they do
not prove is the error of [Decided arithmetic](#decided-arithmetic): its
counterexample, values that break it, says more than two normal forms.

**Constructors.** These hold of every `type` that is no proposition, one with
an index too: they are how `Equal` computes
([Conversion and equality](theory.md#conversion-and-equality)). At a
proposition `Equal` is `Unit`, so two proofs are one whatever builds them. A
function call is not injective, but for the inversion below.

- Constructors are injective, except `.Class` of a quotient
  ([Conversion and equality](theory.md#conversion-and-equality)):
  `Equal(.C(a), .C(b))`, one side written with the constructor and the other
  written with it or computing to it, says `Equal(a, b)` of each field whose
  type depends on no other field, and again of a field written with a
  constructor.
- Constructors are disjoint: `Equal(.Prepend(head, tail), .Nil)` is a
  contradiction ([Decided holes](#decided-holes)).
- No value is its own part: an equation that makes a value equal to a term
  that holds it under constructors only, at fields whose type reads no other
  field, is a contradiction (`Equal(t, .Node(u, .Leaf))` with
  `Equal(u, .Node(.Leaf, t))`). It is the cycle of the unification of a
  `match` ([`match`](syntax.md#match)), refuted over the value as a variable.
- These hold of what the closure makes equal, read again until nothing is new.
- What the constructors say of a hypothesis is a fact of the scope, which
  [Decided arithmetic](#decided-arithmetic) reads. A parameter of a goal of
  function type is read as it stands.

**Inversion.** A call that waits on a `match` on a variable, each case of
the variable computing it to a value whose head is a constructor no other case
gives, is inverted, by unification and by decided equality alike: a definition
whose body is a `match` on one parameter, each branch giving a distinct head,
is one. Decided equality inverts by cases on the variable, every case but one
refuted by disjointness, taken whatever splits it comes from. Where a call of it is
equal to a value with one of those heads, its argument is the pattern of that
branch, with new unknowns for its variables, and the value of the branch is
equal to the value. So `contents(x)` equal to a list of cells all
`.Initialized` makes `x` the list of their values.

**Differences.** The closure reads `Not(Equal(c, d))` at a type
[Decided arithmetic](#decided-arithmetic) does not read, and a hypothesis of
a default branch, `function (fields, Equal(e, .C(fields))) -> Empty`
([`match`](syntax.md#match)), as `e` being no value of `.C`: a contradiction
where the closure makes `e` equal to one. Of a `type` with an index the
equation is of the tuples of the indices and the value, and the indices of
two values the closure makes equal are proved equal by it or convert. A goal
`Not(Equal(a, b))` holds where, with `Equal(a, b)` added, the closure makes the
two sides of such a hypothesis equal.

The chain proves the goal at the type it is stated at. An equation between
two erased arrays at `List(Content(T))` ([Arrays](memory.md#arrays)) proves
nothing at `Array(T, n)`: `equal_contents_give_equal_arrays` goes from one to
the other.

The outcome is a proof or LUS3002, which shows the two normal forms and the
first place where they differ. Nothing about `List` is built in: what the
closure knows of a function of lists is a rule the library states or the
instance of a lemma a program brings into scope.

**Fixed arguments.** An argument a request fixes, of any type, is proved the
same as what a candidate holds by conversion, then by decided equality
([The search for tokens](tokens.md#the-search-for-tokens)). The content and
the address are such arguments. Two addresses are **the same** where
`Equal(p, q)` is decided: `at_cell(at, i)` and `at_cell(at, j)` are the same
where [Decided arithmetic](#decided-arithmetic) decides `Equal(i, j)`, by
congruence. An address inside a range of a range is brought into the array by
the rules of computation of `memory.lus` ([At an index](memory.md#at-an-index)). Two
addresses are **apart** where the closure holds `Not(Equal(p, q))`, which the
facts of the tokens in scope and the laws of apartness of `memory.lus` give.

## No size

**A tag.** A `type` needs a tag when two of its constructors may meet: their
result types, unified as in [`match`](syntax.md#match) with the parameters and
both constructors' fields as variables, do not rule one of them out. This is
decided once, at the declaration, with the indices compared by conversion
([Conversion and equality](theory.md#conversion-and-equality)); an equation
left open counts as meeting. `Option` needs one; `Equal`, `Accessible`, `Unit`
and `Holds` of `chain.lus` do not. A type whose indices leave one constructor at
each instance is laid out as one with a tag, less the tag
([Layout](compilation.md#layout)). What a tag makes of the class of a type is in
[Rules](theory.md#rules), rule 2.

**`NoSize`.** `NoSize(T)` of the prelude says that the layout of `T` has no
byte ([Layout](compilation.md#layout) says which layouts have none). It
is a judgment read off the type by the walk of
[What a type is made of](theory.md#what-a-type-is-made-of): a part is answered
by its layout, a variable by a fact `NoSize` in scope at that part, and a
declared former by what its declaration states. A type whose layout is not
known has no layout, and so is not known to have no byte: a type variable of
sort `Type`, `linear Type` or `free Type` needs a fact, while one of sort
`tracked Type` or `ghost Type` has none.

Class and size are two questions: `Tok = linear type { Tok }` is `linear` and
has no size, and `stored: ghost u64` has none at that binder. A program states
it with `NoSize(T)`:

```
public NoSize = function (T: Type) -> proposition Type { size_of(layout(T)) == 0 };
```

The judgment proves what the definition states, and is trusted
([What is trusted](README.md#what-is-trusted)). Where it fails, the error is LUS3003, with the part
that has a byte.

## Equal types

Where a value of type `A` stands where `B` is expected, and the two are one
function applied to arguments that differ, the checker proves each pair of
differing arguments equal by a hypothesis in scope, in either order, by
[Decided arithmetic](#decided-arithmetic) or by
[Decided equality](#decided-equality), and inserts the `cast`. The function is
any: a `type`, a declared former, a variable, a stuck call, at any depth of
arguments of type `Type`. The head of an application is one more argument:
`F(n)` where `G(n)` is expected, with `same: Equal(F, G)` in scope, is cast
along `same`, by the family `function (h) { h(n) }`. A pair of heads, as a
pair of arguments, is proved equal only at a type both have: two functions
of two types are no pair, and the mismatch stands even where the hypotheses
contradict. It does so once both types are fully known. On
failure the error is the type mismatch, LUS2001, followed by the equation
not proved.

The place of a call meets its result before its entries are checked, except
where the result names a binder whose entry is a name or a call: then after,
and so `make2(c = a, d = b, w)` where `Span(x, b)` is expected is a `Span(a,
b)`, cast along `a == x`.

The cast goes one argument at a time, left to right: with `A` as `F(a1, ...,
an)` and `B` as `F(b1, ..., bn)`, position `i` has the family `function (x) {
F(b1, ..., x, ..., an) }`, nested functions around it for a pair inside a
`Type` argument. Where the type of a later argument or of the result
depends on position `i`, the family is no type: the two types are then proved
equal whole, by [Decided equality](#decided-equality), which casts the later
argument along the equation and compares it there, and the value is cast
along that proof. An argument that is no type is proved equal whole and never
taken apart: `Grid(n + 1)` against `Grid(m + 1)` asks `n + 1 == m + 1`, which
the arithmetic proves from `n == m`.

With `same: count + extra == capacity` in scope, a
`Pointer(Array(T, count + extra))` where a `Pointer(Array(T, capacity))` is
expected is cast. Where conversion already makes the two equal there is no
cast. A `cast` compiles to its argument ([Values](compilation.md#values)).

## `Valid`

`Valid(T, bytes)` of `bytes.lus` says that `bytes`, a list of `size(T)`
contents of `Byte`, is a value of `T`. `from_bytes` asks it, and an access to
bytes owes it to become an access to a cell of `T`
([Bytes](memory.md#bytes)):

```
public Valid = ghost type (T: Type, bytes: List(Content(Byte))) {
    public (
        value: T,
        whole: whole(layout(T)) == .Yes,
        long: length(bytes) == size(T),
        filled: Filled(value),
        bounded: Bounded(value),
        read: Reads(layout(T), rep(value), bytes, 0),
    ),
};
public from_bytes = ghost function (T: Type = _, bytes: List(Content(Byte)) = _, valid: Valid(T, bytes)) -> T {
    valid.value
};
```

- `whole(layout)` is `.Yes` where the bytes of a value, read at its type, give
  all of it: no field erased or tracked, no scalar the address of code, no
  array of a count above zero of cells of no size, at any depth, and at the
  niche shape no field of any record held at `ghost` or `tracked`. A type of
  several constructors without a tag is whole where each of its records is:
  its indices say which record a value holds ([No size](#no-size), A tag), as
  a tag says it in the bytes. A type of class `ghost` or `tracked` is not
  whole.
- `long` is the length (below).
- `filled` is `Filled(value)` ([Decided arithmetic](#decided-arithmetic)):
  bytes do not tell an empty cell from a full one, so the value says it.
- `bounded` is `Bounded(value)`: at each address of the value, at any depth,
  the number is not zero and a cell of the type it points to ends below `2^64`
  ([Addresses](memory.md#addresses)).
- `read` says that the bytes at the place of each scalar are its word: an
  integer its pattern, lowest byte first; a `Byte` itself, any full byte; an
  address its eight pieces, in order; at the tag shape the number of the
  constructor in the first bytes and its record after them; at the niche shape,
  for each constructor other than the one held, its number at the place of the
  niche, and the record of the held one for that one; at a type with no tag
  the record of the constructor held, from the first byte. Every other byte is free
  and may be `.Uninitialized`. Every target puts the lowest byte first.

Two proofs of one list of bytes hold one value. A content
`.Initialized(from_bytes(valid))` is full by `valid.filled`.

**The hole.** A hole of type `Valid(T, bytes)` is filled by the checker with a
term the rules check (LUS3005 when it fails). It reads the value off the
bytes by the layout of `T`, then proves each field:

- the value: `item` where the bytes are `to_bytes(item)` at its type;
  otherwise each scalar from the bytes at its place, an integer from its
  numbers, a `Byte` the byte, an address `address_as(of, T = T)` of the address
  whose eight pieces are there, a type with a tag the constructor its tag
  names, a type with no tag the one constructor that can be built and fits
  its arguments ([`match`](syntax.md#match), Unification); where none fits,
  several do, or an equation is left open, the hole fails. No list of numbers
  is an address: a number becomes one by `with_address` or `from_exposed`
  only;
- `whole` and `read` by computation;
- `long` by [Decided arithmetic](#decided-arithmetic), `filled` as a hole of
  `Filled`, `bounded` below.

A tag is read from closed numbers, or from a byte `bytes.number(n = t)` with
`t` a `u8` of the scope: the proof is a `match` on `t == i` for each
constructor `i`, and past the last [Decided arithmetic](#decided-arithmetic)
shows that the facts keep `t` below the count of constructors. A tag of several
bytes is read so one byte at a time from the lowest: the tag of
`#[tag(u16)] type { A(x: u8), B(y: u8) }` is read with `top: high == 0` and
`below: low < 2` in scope. A niche is read from closed numbers only. At a
function type no bytes are a value; at a type whose layout is not known only a
fact in scope answers.

**The bytes of a value.** `to_bytes(item)` of `bytes.lus` places each scalar,
tag and record of `item` where `Reads` reads them, `.Uninitialized` in every
free byte and for an empty cell, and pads to `size(T)` with `.Uninitialized`.
It is written `#[unfolds_only_when_closed]`
([Conversion and equality](theory.md#conversion-and-equality)).
`layout_apart`, the one law of the reading, says that
the parts of the layout of every whole type lie apart. So at the type of
`item` its bytes are read back as `item`, their length is `size(T)`, and a
value in hand gives `Filled` and `Bounded`.

At another type, `to_bytes(value)` is read byte by byte by the layout of the
type of `value`: an address field gives its eight pieces, padding
`.Uninitialized`, an erased or tracked field nothing, a written tuple or
constructor its fields, and a value of a type with a tag only where it computes
to a constructor. A byte no rule reads fails the hole, and the error names it.

**The bytes of an array** are read cell by cell as the list is written,
`.Initialized(x)` giving the bytes of `x` and `.Uninitialized` `size(U)` empty
bytes. Of a cell that is not written, and of every cell from the first part of
the list that is not written on, nothing is known: so `to_bytes(cells)` with
`cells: ghost Array(u8, 4)` is no `u32`. A value in hand holds no empty cell,
so at its own type its bytes are a value.

**The bound of an address.** `Bounded` asks the bound of a `Pointer` of each
address the value holds, at every `Pointer` of the type, under `Unaligned`, in
a constructor a tag names and in the record held:

- an address in hand ([Arrays](memory.md#arrays)), a variable held in the
  program or a field of one, has it: `held_bounded` gives `Bounded` of a value
  in hand;
- `address_as(of, T = T)` has it where `of: Pointer(U)` has and `size(T)` is at
  most `size(U)`; at a larger `T`, `address(of) + size(T) < power_of_two(64)`
  is a goal of [Decided arithmetic](#decided-arithmetic), which `placed` of an
  access in scope can give;
- an address not in hand has both bounds as goals of
  [Decided arithmetic](#decided-arithmetic), `0 < natural(address(of))` and the
  one above.

Otherwise the hole fails (LUS3005), naming the address and its type. Every
`Pointer` made from bytes goes through `Valid`, by `from_bytes` or `as_value`.
The pieces of an erased address such as `at_cell(at, i)` are in no hand, and owe
the bound.

**`Kept`.** `Kept(T, bytes, part)` is what `as_value` owes beside `Valid`
([The search for tokens](tokens.md#the-search-for-tokens)). The move writes no
byte, so the bytes are to be those of the value the cell then holds. At part 1
they may hold more, a full byte where the value has none being forgotten; below
part 1 another holder may keep them, and they are the bytes of the value
exactly:

```
public Kept = ghost type (T: Type, bytes: List(Content(Byte)), part: Part) {
    public Alone(whole: whole(layout(T)) == .Yes, alone: part == 1),
    public Exact(value: T, whole: whole(layout(T)) == .Yes, filled: Filled(value), same: to_bytes(value) == bytes),
};
```

A hole of it is filled as one of `Valid` (LUS3005): `.Alone` where the part
is `1` by conversion (a variable part is below 1), `.Exact` otherwise, `same`
where the bytes are those `Valid` reads and every free byte is `.Uninitialized`.
So below part 1 a full byte in padding is refused. Past a stretch whose count is
no number, `same` holds only where the type leaves no byte free.

**An empty cell over bytes.** `as_uninitialized` owes `Equal(whole(layout(T)),
.Yes)` and no `Valid`: bytes keep no erased field. At `(a: Atom, y: u8)` with
`Atom` of class `ghost` the layout is not whole, and the one byte stays an
empty `u8`: the goal fails ([Decided equality](#decided-equality)).

**The number of a piece.** For `k` below 8, `natural(bytes.value(bytes.piece(of,
k)))` is `natural_total_remainder(natural_total_quotient(natural(address(of)),
power_of_two(natural_product(8, k))), 256)`, by the law `value_piece`.
`freeze_bytes` leaves that number where it was given a piece
(`frozen_keeps_piece`). The equation exposes nothing.

**`Plain`.** `Plain(T)` says that every list of `size(T)` numbers is a value of
`T`:

```
public Plain = function (T: Type) -> ghost Type {
    function (values: List(u8), long: length(numbers(values)) == size(T))
        -> Valid(T, contents(numbers(values)))
};
```

It is a judgment read off the type by the walk of
[What a type is made of](theory.md#what-a-type-is-made-of): it holds where `T`
asks no more of each byte than to be a number or free. A declared former
answers by its instance: the integer types and `Byte` are plain, each proved by
the hole of `Valid` under the two binders, and so is `Unaligned` of a plain type
and an array of one whose cells have a byte; a `Pointer` is not. Tuples and
records of plain types are plain, and so is a `type` of which exactly one
constructor can be built (rule 5 of [Rules](theory.md#rules)), of plain fields,
which is laid out as that one alone ([Layout](compilation.md#layout)), and a
type with no tag at arguments that exactly one constructor that can be built
fits, of plain fields: with `Sized` of `Small(x: u8): Self(0)` and
`Large(y: u16): Self(1)`, `Plain(Sized(0))` holds, its second byte free. A
type with a tag, a type with no tag at arguments that no one constructor is
shown to fit, as `Sized(n)`, a type whose bytes are not whole (above), a type
of no value, a function type, an erased or tracked field and a type whose
layout is not known are not (LUS3005). A type variable takes it as a premise.
`device.read` asks it.

**The length.** The hole owes `Equal(length(bytes), size(T))` first, a goal of
[Decided arithmetic](#decided-arithmetic), the length read off the form of the
list by the rules of [Contents](#contents) (LUS3005, with the counterexample
of Decided arithmetic). A
type no bytes are a value of, or whose layout is not known, fails before.

The bytes are then read as a written list. Bytes before the first stretch whose
count is no number are read at their place; past it, nothing is, except where
the stretch is `contents(numbers(values))` and ends the list: its numbers are
read in order, an integer from the numbers at its place, a `Byte` the number
there, with indices below the length by
[Decided arithmetic](#decided-arithmetic).

## Depth

```
public external depth: function (P: Type) -> Natural;
```

`depth(P)` of the prelude is the largest bound of a `Mask` the type `P` reaches
([Invariants](concurrency.md#invariants)), `0` where it reaches none. The
checker reads it off `P` by the walk of
[What a type is made of](theory.md#what-a-type-is-made-of), the bounds of the
parts gathered:

- a declared former reaches the level of the binder its `#[depth(binder)]`
  names ([Attributes](syntax.md#definitions)), a `Natural` or a `Bound`, and
  what the arguments the walk enters reach, but one of class `ghost`, whose
  values are facts and hold no token: a `Mask(thread,
  .At(b))` reaches `b`, a `Mask` at `.Top` is above every level, a
  `Trade(Give, Get, bound)` reaches what `Give` and `Get` reach and `bound`,
  and an `Invariant` reaches nothing. `trade.make` owes that the kept part
  reaches no more ([A lambda's environment](syntax.md#functions));
- a `Mask` whose bound does not reduce to `.At(b)` reaches `depth` of itself,
  an atom. A bound that names a binder inside the type is never below a level;
- a function type that runs reaches nothing; an erased or tracked one reaches
  what its binders and its result reach;
- a proposition reaches nothing (rule 4 of [Rules](theory.md#rules));
- a call of a definition that does not reduce is an atom.

In a goal or a hypothesis of [Decided arithmetic](#decided-arithmetic),
`depth(P)` is the largest of the bounds `P` reaches, in the order of the type,
read as nested maxima, and `0` where it reaches none; whoever checks the
certificate computes the bounds again. So `depth(P) < level`, what
the level of an invariant owes, holds where each bound is below the level, by
one certificate. A bound that names a binder inside `P`, and that no fact
bounds as below, or a `Mask` at `.Top`, leaves `depth(P)` an atom.

A part of `P` that nothing computes, a type variable, an application of a
variable, a call that does not reduce, is one more bound, `depth` of that part,
which a fact in scope bounds: `depth(X) <= e` or `depth(X) < e`, as
`depth(P) <= depth(Q)`, or a function type that ends in one, which holds at
each part its `X` matches, its parameters found by the match. A fact bounds a
part from above and says nothing of how deep it is, so `depth(P)` stays the
largest of its bounds. The decided term holds each such fact. A part under a
binder inside `P`, as the type of a field that names a field before it, is
bounded by a function type alone, and only where its `e` reads to numbers that
name no binder inside `P`: the part is then `depth` of it at one value of the
binder, below `e` at every value. So the law `shallow` of an allocator bounds
`A.Owned(…)` by its type ([Traits and instances](tokens.md#traits-and-instances)),
in a record that holds the address too, and a generic declaration takes
`deep: depth(P) < level`. When it fails the error is LUS3006, with the `Mask`
reached and where.

## `Splits`

```
public external Splits: function (T: Type) -> proposition Type;
```

`Splits(T)` of the prelude says that every token a content of `T` holds, at any
depth, has a part, so an access to a cell of `T` may be split by part
([The search for tokens](tokens.md#the-search-for-tokens)). It is a judgment
read off `T` by the walk of
[What a type is made of](theory.md#what-a-type-is-made-of), which holds where
every part splits:

- a declared former of class `tracked` splits where it has an instance of
  `Fractional` ([The search for tokens](tokens.md#the-search-for-tokens))
  whose premises hold at its arguments: the instance stands in the place of
  the walk into them ([A declared former](theory.md#what-a-type-is-made-of)).
  So an `Access` to a cell of `U` splits when `U` does, which its instance
  asks, and a `Prophecy`, which has none, does not split;
- a token `r.f(...)` whose instance of `Fractional` is a field of the key
  record `r` ([The moves](tokens.md#the-search-for-tokens)), as `A.Owned`
  of an `Allocator`, splits where that instance's premises hold at its
  arguments, as a declared former does;
- a declared former of class `free` or `linear` splits where the arguments
  the walk enters split, as an `Array(T, n)` where `T` does and a `u64`
  always, and one of class `ghost` holds no token and splits
  ([What a type is made of](theory.md#what-a-type-is-made-of));
- a function type splits;
- a type variable of sort `free Type` or `ghost Type`, or an application of a
  variable whose type ends in one, holds no token and splits; on any other, a
  fact in scope answers, `splits: Splits(T)`.

When it fails the error is LUS4019, which names the token: "the content holds a
`Prophecy`".

## `Objective`

```
public external Objective: function (P: Type) -> proposition Type;
```

`Objective(P)` of the prelude says that a `P` does not depend on what a thread
has seen ([Atomics](concurrency.md#atomics)), so any thread holds it as it is.
`create` and `close` owe it of the content of an invariant any thread opens
([Invariants](concurrency.md#invariants)), and a move between threads with no
memory order asks it ([Atomics](concurrency.md#atomics)). It is a judgment read
off `P` by the walk of
[What a type is made of](theory.md#what-a-type-is-made-of), which holds where
every part is objective, erased fields included:

- a type of sort `proposition` is objective, with no look inside (rule 4 of
  [Rules](theory.md#rules));
- a declared former of class `free` or `linear` is objective where the
  arguments the walk enters are; one of class `ghost` or `tracked` is
  objective where it has an instance of `Objective`, and the premises of
  the instance hold: `Stake` and an
  `At(Q, v)` are, an `Access`, a `Frozen` and the facts of a thread are not;
- a sort is, and a function type is ([Functions](syntax.md#functions)). What
  an index of a type names does not count;
- on a type variable of any sort, an application of a variable or a
  projection, and a call that does not reduce, a fact `Objective` in scope
  answers. The facts in scope are the hypotheses of a hole
  ([Decided arithmetic](#decided-arithmetic), Hypotheses), so an erased
  field of a record in scope is one: a `Law(S)` that holds `plain:
  Objective(S)` answers for `S` wherever the `Law` is.

So `ArrayList` is not objective. A type that is not objective is made so under
a stamp, `At(Q, v)` ([Atomics](concurrency.md#atomics)). A hole that fails is
LUS3007, which names the token and where it stands: "the content holds an
`Access`: put it under `At`". A premise of an instance that reads an unknown
nothing fixes yet waits for it: where the unknown is fixed and the premise
fails it is LUS3007, and where it is never fixed the one error is that of an
unknown nothing fixes, at the place it was left out
([Application](syntax.md#application), Unification).

## `Capturable`

```
public external Capturable: function (P: Type) -> proposition Type;
```

`Capturable(P)` of the prelude says that `P` is objective held at `ghost`, as
what a lambda captures is ([Functions](syntax.md#functions)). It is decided as
`Objective` is, except that a declared former of class `tracked` counts as
objective, a token held at `ghost` being no resource; a fact of one thread,
`In`, still does not. A fact `Capturable` or `Objective` in scope answers for a
part not decided, so only a generic definition writes it.

## `OneValue`

```
public external OneValue: function (T: Type) -> proposition Type;
```

`OneValue(T)` of the prelude says that every value of `T` is one value
([Conversion and equality](theory.md#conversion-and-equality), Eta). It is a
judgment read off `T` by the walk of
[What a type is made of](theory.md#what-a-type-is-made-of):

- a type of sort `proposition` has one value;
- a tuple type, and a `type` of one constructor and no index other than a
  quotient, have one where each field has, erased fields included; a `type`
  met again inside its own fields has no value, and so not one. Any other
  `type` has not;
- a function type has one where its result has, by eta. A sort has not;
- a declared former of class `proposition` has one, and any other has one
  where it has an instance of `OneValue` and the premises of the instance
  hold: `Access`, `Shell`, `Allocation` and `Stake` have one, an `At(P, v)`
  has none;
- a type variable, an application of a variable or a projection, and a
  call that does not reduce, has one where its sort is `proposition`, and
  otherwise where a fact `OneValue` in scope answers.

A hole of the judgment reads the facts in scope; conversion and the mend
read none ([Conversion and equality](theory.md#conversion-and-equality)), so
a fact `OneValue(T)` proves a goal and never makes two values of `T` one. A
hole that fails is LUS3004, with the part that has more than one value.

## The classical module

`classical.lus` of the library adds choice, and excluded middle proved from
it. No other file of the library imports it, so a proof that does not import
it rests on no classical assumption.

```
public Nonempty = proposition type (T: Type, objective: Objective(T) = _) {
    public (value: T),
};

public external choice: ghost function (T: Type = _, objective: Objective(T) = _, nonempty: Nonempty(T)) -> T;

public excluded_middle = function (P: proposition Type) -> Or(P, Not(P)) { ... };
```

- `Nonempty(T)` holds a value of `T`, so `T` is objective (rule 4 of
  [Rules](theory.md#rules)), and `choice` never gives a thread a fact it has
  not seen.
- `choice` is the one `external` of the module. Its `nonempty` is a proof, so
  two calls at one `T` are one value
  ([Conversion and equality](theory.md#conversion-and-equality)).
- `choice` is erased: what it gives stands in erased positions only, a `match`
  on it in code that runs has nothing to look at (rule 4 of
  [Rules](theory.md#rules)), and having no equation it is stuck, which a
  `constant` refuses ([Constants and keys](values.md#constants-and-keys)).
- `excluded_middle` is proved from `choice` alone, by Diaconescu's argument. It
  gives a proof and decides no data.

## References

- Pugh, *The Omega Test*, CACM 1992, and Besson, *Fast Reflexive Arithmetic
  Tactics: the Linear Case and Beyond*, TYPES 2006.
  [Decided arithmetic](#decided-arithmetic).
- Nelson and Oppen, *Simplification by Cooperating Decision Procedures*,
  TOPLAS 1979. [Decided equality](#decided-equality), Two procedures.
- Nelson and Oppen, *Fast Decision Procedures Based on Congruence Closure*,
  JACM 1980, and Nieuwenhuis and Oliveras, *Proof-Producing Congruence
  Closure*, RTA 2005. [Decided equality](#decided-equality).
- PulseCore and VerusBelt. [Depth](#depth).
- Diaconescu, *Axiom of Choice and Complementation*, Proceedings of the AMS,
  1975. [The classical module](#the-classical-module).
