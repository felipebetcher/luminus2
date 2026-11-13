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
- a hole `_`, for what the checker decides: linear arithmetic over the integers
  and over parts, `Empty` and `Full`
  ([Decided arithmetic](#decided-arithmetic)), equalities
  ([Decided equality](#decided-equality)), `NoSize` ([No size](#no-size)),
  `Valid` ([`Valid`](#valid)), the depth of a type ([Depth](#depth)), `Splits`
  ([`Splits`](#splits)), `Objective` ([`Objective`](#objective)), `NoMask`
  ([Invariants](concurrency.md#invariants)), and a function type to one of
  those, decided under its parameters as hypotheses: the hole is
  `function (h) { _ }`. A function type to `Empty`, `Not(P)` or a name that
  computes to one, is decided as it stands.

**The `decided` term.** In the core a hole the checker decided is a `decided`
term: a goal, a list of hypotheses and the evidence. It holds what the evidence
reads and nothing else of the scope.

- **The hypotheses** are those the evidence reads, in the order
  [Decided arithmetic](#decided-arithmetic) gives them: for a certificate of
  [Decided arithmetic](#decided-arithmetic), those that stated a fact or a
  difference one of its steps names; for several certificates or a depth
  ([Depth](#depth)), those any names, each certificate being of its goal under
  the whole list; for a judgment read off a type ([`Valid`](#valid),
  [`Splits`](#splits), [`Objective`](#objective), `NoMask`), the facts of its
  form in scope.
- A fact of the form of `NoSize`, `Splits`, `Objective` or `NoMask` is `J(X)` or
  a function type that ends in one: `each: function (n: Natural) ->
  Splits(F(n))` says `Splits(F(k))` for every `k`. It holds at a part of the
  asked type that its result matches, the parameters as unknowns, where the
  instance converts to the part. Every part is asked, the type itself first,
  and a fact that holds at a part decides it before the rules look at it.
- **The evidence** is a certificate of
  [Decided arithmetic](#decided-arithmetic), a reading of a type, or a term: a
  proof with the lemmas of the library over the goal's own terms, typed against
  the goal.
- **The locals.** The term is closed: its goal is a function type over the
  locals that the goal, a hypothesis it holds, or the type of one of these
  mentions (computed), in the order of the scope where their types allow,
  each after the locals its type reads, and it stands applied to them. A
  local of data with a value, a binding or a variable a branch
  defined, is read as its value, written where it is mentioned; a proof is
  read by its type alone, so a proof bound in a block is one of the locals
  the term stands applied to. A hole
  that mentions no local is the term alone; where its goal is a function type
  and the evidence a certificate, the goal is `function () -> G`.
- **Who checks it** checks it once, over the binders of its goal: the type of
  each hypothesis, then the evidence against them. Being closed, it proves its
  goal wherever it stands applied, to the locals of its site or what a
  substitution made of them; evidence that needs what the site defines is read
  with those definitions. Where the second reading passes the budget of the
  compiler, the term keeps the first certificate with every hypothesis it was
  read from.

A proof beside a value is a tuple with a `ghost` field,
`(got: T, same: Equal(got, stored))`, which erases to the value. Transport is
`cast`: `match equal { .Reflexivity { value } }` on an erased `Equal` (rule 5
of [Rules](theory.md#rules)), compiling to `value`.

## Decided arithmetic

**Goals.** A hole in an erased position ([Application](syntax.md#application))
whose expected type is one of these is decided by the checker:
`mid_ok: mid < length(items) = _;`.

- `Equal`, `NaturalLessOrEqual` and `NaturalLess` over `Natural`, the same over
  `Integer` with its orders, and `Equal`, `PartLessOrEqual` and `PartLess` over
  `Part`;
- `Empty`;
- `Not(P)`: the goal is `Empty`, and `P` a hypothesis read after every other;
- a `Lexicographic` over these ([Termination](syntax.md#termination)), decided
  as its two cases: a term `.LexicographicFirst` or `.LexicographicSecond` of
  the decided holes;
- `Full(content)` (below).

A proposition is read by its head as written, before it is computed: the call
of an order is a goal form, not its body. `NaturalLess(a, b)` is read as
`NaturalLessOrEqual(.Successor(a), b)`. Only where the head is no goal form is
it computed, one call at a time, until the head is one. `Less` and
`LessOrEqual` at `Natural`, `Integer` or `Part`, whose instance is not filled
yet, are that number's order. A goal that is no goal form and computes to
`Unit` holds by `.()`. A goal its procedure does not prove holds where a
hypothesis computes to `Empty`, by the `match` with no branch on it. So `0 < 1`
is decided as an order, and `4 < 4` fails as `4 < 4`.

**Terms.** The procedure reads terms over unknowns of two sorts (**The
problem**, below).

- Interpreted over `Natural`: literals, `.Zero`, `.Successor`, `natural_sum`,
  `truncated_difference`, `half`, `natural_product`, `natural_total_quotient`
  and `natural_total_remainder` by a literal, `natural_minimum`,
  `natural_maximum`, and `natural_difference(a, b, fits)`, which is `a - b`
  with the fact `a - b >= 0` stated where it is read.
- Interpreted over `Integer`: its literals, `.NonNegative(n)` (the term of `n`),
  `.Negative(p)` (`-1` less the term of `p`), `signed_difference`,
  `integer_negation`, `integer_sum`, `integer_difference`, `integer_product`,
  `integer_minimum`, `integer_maximum`, and `integer_total_quotient`,
  `integer_total_remainder`, `floored_quotient` and `modulo` by a literal.
  `magnitude(x)` is an atom; `magnitude_same` of the prelude gives its value
  where `x` is not below zero.
- `natural_operation` and `integer_operation` at a closed `operation` are the
  function it names.
- A term that computes to a closed number is that number: `power_of_two(3)`,
  `natural_total_quotient(7, 2)`, `natural(5)`, and a name a binding or a
  pattern made a number. The rules by a literal and by zero are for a call whose
  other argument is not closed.
- A product by a literal is the other term times the literal. By zero,
  `natural_total_quotient(a, 0)` and `integer_total_quotient(x, 0)` are `0` and
  do not read `a`, the remainders are their first argument, and
  `floored_quotient(x, 0)` and `modulo(x, 0)` are `0` and `x` where `x` is not
  below zero and `-1` and `0` where it is, two guarded facts each.
- `size(T)` and `align(T)` at a closed `T`, one that names no local as written,
  are the numbers the layouts of [Compilation](compilation.md) give, and atoms
  otherwise. `size(Array(T, n))` is `size(T)` times the term of `n`, a product
  (below) where neither is closed.
- Over `Part`, a term that computes to a spelling over closed numbers is that
  fraction, and `part_sum`, `part_half` and `part_product` are interpreted.
  Over `Rational`, `.Zero` and a value over closed numbers are their
  fraction, `.Positive(p)` is the part `p` and `.Negative(p)` its negation,
  `rational_sum`, `rational_difference`, `rational_negation` and
  `rational_product` are interpreted, and
  `RationalLessOrEqual` and `RationalLess` are goal forms; an atom of type
  `Rational` is an unknown of the rational sort of either sign. Each rests on
  the laws of the type the library states (`part_bottom_is_positive`,
  `part_top_is_positive`, `part_fraction_keeps_ratio`,
  `parts_of_equal_cross_products_are_equal` and those of the rationals), which
  the checker checks by their types.

A call of a function named here is read by its rule, whatever its body. Any
other call is read through its definition where conversion reduces it, one step
at a time, each result read again by its head; where it is stuck it is an
**atom**, the call as written, whose arguments are not read: `natural(count)`,
`length(items)`, a stuck `match`. `bitwise` is never computed while one of its
numbers is not closed, and is unfolded only where conversion compares it with
a term of another head. Two atoms of one type are one unknown when they
convert, and so are two calls of one interpreted function on arguments that
convert.

**Hypotheses.** The hypotheses of a hole are:

- every erased variable in scope whose type has a goal form, and every such
  field a pattern matched with `_` or left out ([`match`](syntax.md#match));
- the erased fields of a record, a tuple or a type of one constructor in scope
  ([Cells and paths](memory.md));
- the equations operators leave ([Operators](values.md#operators)) and the fact
  a statement `e;` leaves ([Blocks](syntax.md#blocks));
- the facts the checker states of the tokens in scope
  ([The search for tokens](tokens.md#the-search-for-tokens));
- the hypotheses of each branch, `Equal(e, .C(fields))` and the index
  equations unification left open ([`match`](syntax.md#match)), except an
  `Equal(.C(fields), .C(fields))` where the body already has the scrutinee as
  the constructor;
- the equations of the steps of the contents (below): `Equal(read, normal)`
  for each `content_at` and `length` that a step brings to another term, in the
  order the steps found them, the goal first;
- the hypotheses the checker makes (below).

Every hypothesis in scope is read; a hole sets no bound on them. The limits of
the compiler, how deep a path of records is read and how deep a value is
computed, never answer that a goal does not hold: a goal not proved where a
limit bit is LUS9002, with no counterexample ([Errors](errors.md)).

**Hypotheses the checker makes.** An `Equal` or a `Not(Equal)` between terms
that are not numbers states no fact. What they say of numbers is stated by
hypotheses the checker makes, each with its proof, in two groups:

1. Of two values `a` and `b` of an integer type, read by `natural` on an
   unsigned type and by `integer` on a signed one, in the order of the scope:
   `Not(Equal(a, b))` gives `Not(Equal(natural(a), natural(b)))`, resting on
   `integer_injective`; `Not(Not(Equal(a, b)))` gives `Equal(natural(a),
   natural(b))`, by `not_differing_unsigned_are_equal_naturals` or
   `not_differing_values_are_equal_integers`; `Equal(a, b)` with exactly one
   side a literal gives the same, by `congruence`.
2. The problem is read once with what comes before. Then, of the atoms of that
   reading of type `Natural` or `Integer`:
   - each that the closure of [Decided equality](#decided-equality) proves
     equal from the `Equal` hypotheses to one met before it gives `Equal(s,
     t)`, `s` the first atom of the two, in the order of `t`;
   - each that the closure, read modulo evaluation, proves equal to a closed
     value gives `Equal(atom, k)`, `k` the first such value: a call whose
     arguments are proved equal to terms with a constructor or a literal is
     equal to the call on those, and to its value where that computes, so with
     `Equal(p.items, [1, 2, 3, 4])` in scope, `Equal(length(p.items), 4)` is
     one;
   - last, each call read by a literal (a product, a quotient, a remainder) of
     which the closure proves one argument equal to a closed number gives
     `Equal(atom, call)` with that number in its place.

   The problem is read again with these, and that is the problem.

A made hypothesis is a term under the names in scope at the hole, the
parameters of a hole of function type among them and the `P` of `Not(P)` not.

**Built in.** For each atom `natural(x)` the checker states
`unsigned_value_is_below_power_of_two(x)`; for each `integer(x)` of a signed
type, `integer_range_low(x)` and `integer_range_high(x)`; for each
`integer(x)` of an unsigned type, `integer_natural(x)`. A width that is not
closed leaves `power_of_two(bits(width))` an atom.

**When.** A hole whose expected type holds no unknown where it stands is
decided there, under the hypotheses there; any other is decided last, after
unification. The length proof a list given for an array carries
([Cells and paths](memory.md)) is decided where it stands. A `_` whose type
waits on an unknown is a decided hole at the end of its definition when its
type is then a goal, and is erased. A goal the search for a token asks is
decided where its statement stands
([The search for tokens](tokens.md#the-search-for-tokens)); a hole of the
program it needs is decided then, under the hypotheses where that hole stands.
The measure a recursion is still searching holds no hole back
([`loop`](values.md#loop)). A hole in a `type` written in a block is decided at
the end of that `type`.

**`Empty`** has no atoms: what is decided is that the hypotheses contradict
each other. `absurd()` asks it ([`match`](syntax.md#match)).

**Outcomes.** The integer sort is linear integer arithmetic with division by a
constant, the rational sort linear arithmetic over the rationals; both are
decidable, and the procedure is complete on both. Without a product the goal
holds, or the error is a counterexample, numbers for the atoms that satisfy
the hypotheses and break the goal (LUS3001). With a product there is a third
outcome, not decided (LUS3008). A goal outside the fragment, a fact about
`List`, is proved by a lemma. The procedure always ends; each
`truncated_difference`, minimum, maximum or difference in play may be two
cases, so the repair for a slow goal is a lemma. The facts it reads, over the
integers and over the rationals, are a budget of the run
([Errors](errors.md)); passing it is LUS9003, and says nothing of the
program. Atoms are opaque: with `Equal(items, .Prepend(item, tail))` in scope
a counterexample may give `length(items)` and `length(tail)` numbers no list
has, and the missing fact is a lemma. The error names each hypothesis it read,
or where it comes from.

**The certificate.** The procedure builds no term of `NaturalLessOrEqual`, since
closed values are binary. It builds a **certificate**, a refutation of the
hypotheses and the negated goal (of the hypotheses alone for `Empty`), checked
by multiplying and adding big integers and exact fractions: that is the trusted
part. The certificate says what each hypothesis it uses and the goal read as,
and whoever checks it reads each of them so again. Its format is the
compiler's.

**The problem.** An unknown of the integer sort stands for a natural number
and carries `x >= 0`; one of the rational sort stands for a rational and
carries nothing. A `Part` atom is of the rational sort, and every `Part` atom
and product of parts is stated above zero. A term is a constant and a
coefficient for each unknown; over the integer sort both are whole.

- A **fact** `t` means `t >= 0`, or `t > 0` where it is strict; it names
  unknowns of one sort, and a strict one none of the integer sort. Over
  `Natural` and `Integer`, `a <= b` is `b - a >= 0`, `a < b` is `b - a - 1 >=
  0`, their negations `a - b - 1 >= 0` and `a - b >= 0`, and `Equal(a, b)` the
  two facts `a - b >= 0` and `b - a >= 0`. `Not(Not(P))` is read as `P`.
- A fact over parts stays whole: a closed part `t/b` is a new unknown `c`
  with `b·c - t = 0`, and `part_half(p)` a new unknown `h` with `2h - p = 0`.
  `PartLessOrEqual(p, 1/2)` is `c - p >= 0` with `2c - 1 = 0`, and
  `PartLess(part_half(p), q)` is `q - h > 0` with `2h - p = 0`. An order of
  parts or of rationals is read too as what its definition says of the cross
  products, which says the same.
- A **difference** `t` means `t != 0`, in either sort: `Not(Equal(a, b))` is `a
  - b`.
- A **guarded fact**, over integers only, is guards and terms: where every
  guard is at least zero, every term is. `truncated_difference(a, b)` is an
  unknown `d`, `a - b` where `a >= b` and `0` where `a < b`.
  `natural_minimum(a, b)` is an unknown `m`, `a` where `b - a >= 0` and `b`
  where `a - b - 1 >= 0`, and the maximum the other way; so for the integer
  ones. `half(n)` is an unknown `h` with `2h <= n <= 2h + 1`.
- A hypothesis `function (g1: G1, .., gk: Gk) -> R`, with one parameter or
  more, each `G` and `R` an order or an `Equal` over `Natural` or `Integer` that
  says nothing of a parameter, is a guarded fact: the facts of the `G`s are the
  guards, those of `R` the terms. A function type to `Empty` is a negation, and
  any other states nothing.
- An atom of type `Integer` is two unknowns `u` and `v` of the integer sort,
  its term `u - v`; an atom of type `Natural` is never the same unknown.
- A **quotient** by a literal `k` above zero is an unknown `q` with `a - k*q >=
  0` and `k*q - a + k - 1 >= 0`, the remainder `a - k*q`; a quotient and a
  remainder of the same `a` and `k` share `q`. By a term `n` that is no literal
  it is guarded: under `n - 1` the same with `n*q`, under `-n`, `-q >= 0`.
  `floored_quotient(x, m)` has `q = u - v` and the same facts, `modulo` being
  `x - m*q`. `integer_total_quotient(x, k)`, `n` the distance of `k` from
  zero, has `q = u - v` rounded down where `x >= 0` and up where `x < 0`, two
  guarded facts, its term `q` or `-q` by the sign of `k`, the remainder `x -
  n*q`; `k` and `-k` share `q`. A quotient of one kind is never another's
  unknown: `natural_total_quotient(a, 2)` is not `half(a)`.
- A **product** of two terms neither of which is a literal is multiplied out
  into monomials, each of two unknowns or more an unknown of its own, the same
  for the same factors in any order.

**The facts of products.** Where the values found break the goal and give a
product of the integer sort a value other than the product of its factors, the
checker states once more, and decides again: each fact and each guard that
names a product or a factor, times each proper divisor of the product; for
each `x * y`, each bound of `x` times each bound of `y` (a bound being a fact
of one unknown, or `x >= 0`); and for two integers of either sign that a product
joins, the products of their bounds. Each is the product of two facts at least
zero. The set is read off the problem, not the search. Values that break the
goal and respect every product are a counterexample (LUS3001); finding neither
those nor a certificate is LUS3008, which shows the values and the product they
break.

**A counterexample** gives each unknown of the integer sort a natural number and
each of the rational sort a rational, `m/n` in lowest terms; an atom of type
`Integer` is shown as `u - v`.

**In the core** the hole is a `decided` term ([Proofs](#proofs)), whose
hypotheses come from those of the scope, the equations of the steps and the
made ones, in that order; the `P` of a goal `Not(P)` is read off the goal. Two
`decided` terms with the same goal are the same term: conversion compares only
their goals, so `nth(items, index, _)` written twice is one value.

**Contents.** Before a goal is decided and before a read is checked, the
checker brings every `content_at` and every `length` of a content to a
constructor where it can, each step asking
[Decided arithmetic](#decided-arithmetic) its condition:

- `content_at(update(c, i, v), j)` is `v` when `Equal(i, j)` and
  `NaturalLess(j, length(c))` hold, and `content_at(c, j)` when `Not(Equal(i,
  j))` does;
- `content_at(append(l, r), i)` is `content_at(l, i)` when `NaturalLess(i,
  length(l))`, and `content_at(r, truncated_difference(i, length(l)))` when
  `NaturalLessOrEqual(length(l), i)`;
- `content_at([e; n], i)` is `e` when `NaturalLess(i, n)`;
- `content_at(take(n, c), i)` is `content_at(c, i)` when `NaturalLess(i, n)`,
  and `content_at(drop(n, c), i)` is `content_at(c, natural_sum(n, i))`;
- `content_at(contents(items), i)` is `.Initialized(nth(items, i, p))` with the
  decided `p: NaturalLess(i, length(items))`;
- `length` of `update(c, i, v)`, `contents(items)` and `set_nth(items, i, v)` is
  that of `c` or `items`; of `append(l, r)` the sum; of `[e; n]`, `n`; of
  `take(n, c)`, `n` when `NaturalLessOrEqual(n, length(c))` and
  `truncated_difference(length(c), truncated_difference(length(c), n))`
  otherwise; of `drop(n, c)`, `truncated_difference(length(c), n)`; of an erased
  `Array(T, n)`, `n`.

Where neither `Equal(i, j)` nor its negation is decided, the goal is checked
under each and holds when both hold; otherwise the error shows the failing side
(LUS4008), or LUS9002 where the splits spend the work of the definition.
`content_at` and `update` are total: out of range, `.Uninitialized` and no
change. Each step is a lemma of the prelude, `update_writes_its_index`,
`append_keeps_left_contents` and the others, so the trusted base gains
`array_length` alone.

**`Full`.** `Full(content)` of the prelude says that a content is full:

```
public Filled = function (T: Type = _, value: T) -> ghost Type { FilledRep(layout(T), rep(value)) };

public Full = ghost type (T: Type = _, content: Content(T)) {
    public (value: T = _, filled: Filled(value)): Self(.Initialized(value)),
};
```

It is a goal form, and a read asks it ([Cells and paths](memory.md)). It holds
where the closure of [Decided equality](#decided-equality) over the content,
after the steps, holds `.Initialized(v)` with `Filled(v)`, `v` being what the
read gives; where the steps split and each side holds such a value, by the
`match` of the split; and at `content_at(cells, i)` of the cells of an
`Array(U, n)` that is `Filled`, with `NaturalLess(i, length(cells))`, by
`content_of_filled_cells_is_full`. A content that is the `match` of a scrutinee
is full under a `match` on it again. Any other content is not, and the read is
LUS4005.

**`Filled`.** `Filled(value)` says that every cell of every array in `value`,
at any depth, is full, so `Full` is deep. It is defined over the layout of `T`
([Cells and paths](memory.md)). A hole of it is decided by looking at `T`, then
at the value (LUS4005), and the checker writes the proof with the lemmas of the
prelude:

- at a type that holds no array, every value is filled:
  `value_without_array_is_filled(value, .Reflexivity)`. A type holds an array
  when it is an `Array`, has a field in the program that holds one, or is
  `Unaligned` of one; an address and a function type hold none;
- at an `Array(U, n)`, where `Filled` computes to `FilledCells(U, cells)`, the
  list of cells is read as written, each cell
  `.Initialized(x)` with `x` filled at `U`: a list written out, `contents(l)`
  with each value of `l` filled, `append`, `replicate`, `take`, `drop` and
  `update`, by `prepend_keeps_cells_filled`, `contents_of_solid_type_are_filled`,
  `append_keeps_cells_filled`, `replicate_of_filled_is_filled`,
  `take_keeps_cells_filled`, `drop_keeps_cells_filled` and
  `update_with_filled_keeps_cells_filled`; a cell `.Uninitialized` fails;
- `nth(items, i, in_bounds)` is filled when every value of `items` is
  (`element_of_filled_contents_is_filled`);
- a tuple or a `type` whose layout computes is read field by field, and
  `pack(x)` at `Unaligned(U)` at `U`;
- a fact `Filled(v)`, or `function (value: T) -> Filled(value)`, answers for
  what is not written, and a value in hand is filled by `held(value)`, which
  only the checker writes and the kernel takes of a value in hand alone;
- a type whose layout is not known may hold an array, and needs such a fact.

```
public Solid = function (T: Type) -> ghost Type { function (value: ghost T) -> Filled(value) };
```

`Solid(T)` is `Filled` of every value of `T`, decided where `T` holds no array.
Its binder is erased, so it holds at a `linear` type as at a `free` one. A
generic function that reads a `T` whole takes `solid: Solid(T)`.

## Decided equality

A hole whose expected type is `Equal(a, b)`, at any type, is decided by
congruence closure over the `Equal` hypotheses of
[Decided arithmetic](#decided-arithmetic). A lemma is no hypothesis: the
closure uses what a program calls, and instantiates none.

- Both sides and every hypothesis are first brought to normal form by
  computation, which includes the externals that reduce on literals
  ([Constants and keys](values.md#constants-and-keys)) and the steps of the
  contents of [Decided arithmetic](#decided-arithmetic). The closure itself
  does not compute. Two sides that convert
  ([Application](syntax.md#application)) are proved by `.Reflexivity`.
- `a` and `b` are equal when the hypotheses say so up to symmetry,
  transitivity and congruence. Two `Natural`, `Integer` or `Part` arguments
  are equal where [Decided arithmetic](#decided-arithmetic) decides it.
- Congruence is taken at each argument whose position the type of the result
  does not mention; an argument whose binder is a proposition is skipped, so
  `nth(items, i, p)` and `nth(items, j, q)` are equal where `i` and `j` are.
  Where a later parameter's type mentions a position whose arguments differ,
  the later argument of one call is cast along the equation
  ([Conversion and equality](theory.md#conversion-and-equality)) and compared
  with the other's. The proof is `congruence` over the tuple of the arguments
  that differ.
- A field `e.f` whose type does not depend on the value is the function that
  takes the field, applied to `e`. A hypothesis `Equal(e, (a, b))` says
  `Equal(e.f, a)` of each such field.
- A goal between `contents(x)` and a list of cells all `.Initialized` is the
  goal between `x` and the list of their values.
- No congruence is taken under a call that is no term (rule 6 of
  [Rules](theory.md#rules)).
- A call of `bitwise` is not computed; two are equal when their arguments are.

**Constructors.** These hold of every `type`, one with an index too: they are
how `Equal` computes
([Conversion and equality](theory.md#conversion-and-equality)). `Natural` and
`Integer` are read by [Decided arithmetic](#decided-arithmetic). A function
call is not injective.

- Constructors are injective, except `.Class` of a quotient
  ([Conversion and equality](theory.md#conversion-and-equality)):
  `Equal(.C(a), .C(b))`, one side written with the constructor and the other
  written with it or computing to it, says `Equal(a, b)` of each field whose
  type depends on no other field, and again of a field written with a
  constructor.
- Constructors are disjoint: `Equal(.Prepend(head, tail), .Nil)` is a
  **contradiction**, giving `Empty` by the `match` with no branch on it, and it
  decides every goal of [Decided arithmetic](#decided-arithmetic) and
  [Decided equality](#decided-equality) in scope.
- No value is its own part: an equation that makes a value equal to a term
  that holds it under constructors only, at fields whose type reads no other
  field, is a contradiction, as for two constructors (`Equal(t, .Node(u,
  .Leaf))` with `Equal(u, .Node(.Leaf, t))`). It is the cycle of the
  unification of a `match` ([`match`](syntax.md#match)), refuted over the
  value as a variable.
- These hold of what the closure makes equal, read again until nothing is new;
  each equation taken apart spends the work of the definition (LUS9002 where it
  runs out).
- What the constructors say of a hypothesis is a fact of the scope, held by a
  `decided` term of [Decided arithmetic](#decided-arithmetic) that reads it. A
  parameter of a goal of function type is read as it stands.

**Differences.** The closure reads `Not(Equal(c, d))` at a type
[Decided arithmetic](#decided-arithmetic) does not read, and a hypothesis of
a default branch, `function (fields, Equal(e, .C(fields))) -> Empty`
([`match`](syntax.md#match)), as `e` being no value of `.C`: a contradiction
where the closure makes `e` equal to one. Of a `type` with an index the
equation is of the tuples of the indices and the value, and the indices of
two values the closure makes equal are proved equal by it or convert. A goal
`Not(Equal(a, b))` holds where, with `Equal(a, b)` added, the closure makes the
two sides of such a hypothesis equal. A `Not(Equal(c, d))` whose sides the
closure makes equal is a contradiction for every goal of
[Decided equality](#decided-equality); for a goal of
[Decided arithmetic](#decided-arithmetic) the program brings it in,
`none: Empty = _;`.

The chain proves the goal at the type it is stated at: an equation between two
erased arrays at `List(Content(T))` ([Cells and paths](memory.md)) proves
nothing at `Array(T, n)`; `equal_contents_give_equal_arrays` goes from one to
the other.

**Cases.** A refutation, a goal `Not(Equal(a, b))` or `Empty`, that waits on a
`match` stuck on a variable `s` of a `type` with no index is decided by cases:
the `match` on `s` with one branch per constructor, where `s` is `.C(fields)`
and the goal and the hypotheses that wait on `s` reduce. One that waits on a
`match` stuck on a value `e` that is no variable, as a call or a field of one,
of a `type` with no index and more than one constructor, takes `e` over by a
new variable: `(function (s, h: Equal(e, s), h1: H1(s), ...) -> Empty { match
s { ... } })(e, .Reflexivity, h1, ...)`, each hypothesis that reads `e` read
with `s` in its place, so each branch has `Equal(e, .C(fields))` and those
hypotheses at the constructor. The number of splits is a limit of the
compiler. An equality is not split.

A contradiction decides goals only. A branch whose hypotheses contradict still
gives a value of its type: `absurd()`, `match h { }`, or a body left empty,
which is `absurd()` ([Blocks](syntax.md#blocks)).

The outcome is a proof or LUS3002, which shows the two normal forms and the
first place where they differ. The proof is a chain of `transitivity`,
`symmetry` and `congruence` that the core checks, its arithmetic leaves the
`decided` terms of [Decided arithmetic](#decided-arithmetic). No rule about
`List` is built in but the steps of the contents: a program brings the instance
of a lemma into scope, `grown = length_of_append_is_sum_of_lengths(held.items,
.Prepend(item, .Nil));`.

**The same address.** The search for a token
([The search for tokens](tokens.md#the-search-for-tokens)) compares addresses.
Two are **the same** when `Equal(p, q)` is decided here: inside an array,
`at_cell(at, i)` and `at_cell(at, j)` when
[Decided arithmetic](#decided-arithmetic) decides `Equal(i, j)`, and so the
`from` of an `at_offset`. Two ranges that start at one place and whose counts
[Decided arithmetic](#decided-arithmetic) decides equal are the same, the token
cast along the count and its length proof. An address inside a range of a range
is brought into the array by the three laws of addresses of `memory.lus`
([Cells and paths](memory.md)).

Two addresses are **apart** when the closure holds `Not(Equal(p, q))`, which
the facts of the tokens give
([The search for tokens](tokens.md#the-search-for-tokens)), or when they are
inside two fields of one record before any cell of an array, two cells or two
ranges of one array that [Decided arithmetic](#decided-arithmetic) decides do
not overlap, inside two cells of static memory, or one inside a cell of static
memory or the frame and the other inside a constant, or one inside a local with
an address and the other inside a cell of static memory.

A candidate proved the same answers. Where none is, one not proved apart is
LUS4008, with the counterexample of [Decided arithmetic](#decided-arithmetic):
"I do not know that `p` is `q`: `p = 16`, `q = 24`".

## No size

**A tag.** A `type` needs a tag when two of its constructors may meet: their
result types, unified as in [`match`](syntax.md#match) with the parameters and
both constructors' fields as variables, do not rule one of them out. This is
decided once, at the declaration, with the indices compared by conversion
([Conversion and equality](theory.md#conversion-and-equality)); an equation
left open counts as meeting, and a limit of the compiler there is LUS9002.
`Option` needs one; `Equal`, `Accessible`, `Unit` and `Holds` of `chain.lus` do
not. A type whose indices leave one constructor at each instance is laid out as
one with a tag, less the tag ([Compilation](compilation.md)).

The tag is what rule 2 of [Rules](theory.md#rules) asks: a `type` that is used
once and needs a tag is in the program, so `Option(Access(at, value))` is
`linear`.

**No size.** A type has no size when its layout, read with the classes of the
locals in scope, has no byte ([Cells and paths](memory.md) and
[Compilation](compilation.md)):

- a type of class `tracked` or `ghost` has none, so a type variable `P: tracked
  Type` or `P: ghost Type` has none, and that sort is how a generic declaration
  states it;
- a declared type of class `free` or `linear` has the size the backend gives
  it; an `Array(T, n)` of a closed `n` has none when `n` is 0 or `T` has none,
  and so `Unaligned(T)`;
- a tuple type has none when no field in the program has one;
- a `type` of class `free` or `linear` has none when no field in the program
  of any constructor has one and it needs no tag, or when every constructor
  but one is never built: `Result((gate: Gate), Exited)`;
- a function type that runs has a size, a code address;
- so has a type whose layout is not known: a type variable of sort `Type`,
  `linear Type` or `free Type`, an array of a length that is no number, a type
  that holds itself in a field in the program, and `Text`.

Class and size are two questions: `Tok = linear type { Tok }` is `linear` and
has no size, and `stored: ghost u64` has none at that binder. A program states
it with `NoSize(T)` of the prelude:

```
public NoSize = function (T: Type) -> ghost Type { size_of(layout(T)) == 0 };
```

A hole of that type is proved by `.Reflexivity` where the size computes to `0`,
or by a fact in scope, `NoSize(T)` or a function that gives one, matched
first-order against the goal; otherwise LUS3003, with the reason. Conversion
knows no class of a local, so `NoSize(P)` of a type variable needs a fact.

## Equal types

Where a value of type `A` stands where `B` is expected, and the two are one
type former applied to arguments that differ, the checker proves each pair of
differing arguments equal by a hypothesis in scope, in either order, by
[Decided arithmetic](#decided-arithmetic) or by
[Decided equality](#decided-equality), and inserts the `cast`. It does so once
both types are fully known. At an argument of type `Type` it does so only where
both are again one former that unification takes apart, a `type`, `Pointer` or
`Array`, and then on their arguments. On failure the error is the type
mismatch, followed by the equation not proved.

The place of a call meets its result before its entries are checked, except
where the result names a binder whose entry is a name or a call: then after,
and so `make2(c = a, d = b, w)` where `Span(x, b)` is expected is a `Span(a,
b)`, cast along `a == x`.

The cast goes one argument at a time, left to right: with `A` as `F(a1, ...,
an)` and `B` as `F(b1, ..., bn)`, position `i` has the family `function (x) {
F(b1, ..., x, ..., an) }`, nested formers around it for a pair inside a `Type`
argument. Where the type of a later argument depends on position `i` the
family is no type, and the program writes the `cast` with its `Family`. `F` is
a `type`, a declared former, or a stuck call of a type former; tuple and
function types are compared as they are.

The function of a `congruence` the checker writes, for a move of
[The search for tokens](tokens.md#the-search-for-tokens), a hole or a request,
names nothing of the scope that a lambda does not capture: the values it would
name are passed in a tuple first, `function (held: H, x: A(held)) { .. }`, by
`congruence_with` of the prelude. A value is a variable with its fields taken,
`vector.items`; the tuple also takes each value whose type names one it takes.
It is erased.

`Pointer`, `Array` and `FixedInteger` are injective: unification takes them
apart as it does a `type`. With `same: count + extra == capacity` in scope, a
`Pointer(Array(T, count + extra))` where a `Pointer(Array(T, capacity))` is
expected is cast. Where conversion already makes the two equal there is no
cast. A `cast` compiles to its argument ([Compilation](compilation.md)).

A token in scope is compared with what a request asks as
[The search for tokens](tokens.md#the-search-for-tokens) says.

`Pointer(S)` of a some-type `S` against `Pointer(F(p))` of its full type is no
cast: where an access to the cell or the shell of its cut states
`.Initialized(value)`, and `p` are the parameters `value` packs, the address is
viewed at `F(p)` ([Cells and paths](memory.md)); otherwise it is the mismatch.

## `Valid`

`Valid(T, bytes)` of `bytes.lus` says that `bytes`, a list of `size(T)`
contents of `Byte`, is a value of `T`. `from_bytes` asks it, and an access to
bytes owes it to become an access to a cell of `T`
([Cells and paths](memory.md)):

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

- `whole(layout)` is `.Yes` where the bytes of a value give all of it: no field
  erased or tracked, no scalar the address of code, no type of several
  constructors without a tag, no array of a count above zero of cells of no
  size, at any depth, and at the niche shape no field of any record held at
  `ghost` or `tracked`. A type of class `ghost` or `tracked` is not whole.
- `long` is the length (below).
- `filled` is `Filled(value)` ([Decided arithmetic](#decided-arithmetic)):
  bytes do not tell an empty cell from a full one, so the value says it.
- `bounded` is `Bounded(value)`: at each address of the value, at any depth,
  the number is not zero and a cell of the type it points to ends below `2^64`
  ([Cells and paths](memory.md)).
- `read` says that the bytes at the place of each scalar are its word: an
  integer `number(low_byte(..))` of its pattern, lowest byte first; a `Byte`
  itself, any full byte; an address its eight pieces, in order; at the tag
  shape the number of the constructor, `digits(choice(..), tag)`, in the first
  `tag` bytes and its record at `start`; at the niche shape, for the `j`-th
  constructor other than `held`, `digits(low + j, width)` at `at`, and the
  record of `held` for that one. Every other byte is free and may be
  `.Uninitialized`. Every target puts the lowest byte first.

Two proofs of one list of bytes hold one value (law `from_to_bytes`). A content
`.Initialized(from_bytes(valid))` is full by `valid.filled`.

**The hole.** A hole of type `Valid(T, bytes)` is filled by the checker with a
term the kernel checks (LUS3005 when it fails). It reads the value off the
bytes by the layout of `T`, then proves each field:

- the value: `item` where the bytes are `to_bytes(item)` at its type;
  otherwise each scalar from the bytes at its place, an integer
  `from_numbers(values)`, a `Byte` the byte, an address `address_as(of, T = T)`
  of the address whose eight pieces are there, a type with a tag the
  constructor its tag names. No list of numbers is an address: a number becomes
  one by `with_address` or `from_exposed` only;
- `whole` and `read` by computation, with `numbers_read_as_integer`,
  `numbers_at_read_as_integer` and `pieces_of_retyped_address_are_same`;
- `long` by [Decided arithmetic](#decided-arithmetic), `filled` as a hole of
  `Filled`, `bounded` below.

A tag is read from closed numbers, except a tag byte `bytes.number(n = t)` with
`t` a `u8` of the scope: the proof is a `match` on `t == i` for each
constructor `i`, and past the last `tag_past` asks
[Decided arithmetic](#decided-arithmetic) that the facts keep `t` below the
count of constructors (`tag_after` adds one fact per `.No`). A tag of several
bytes is read so one byte at a time from the lowest, `tag_past_last` refuting
255: the tag of `#[tagged(u16)] type { A(x: u8), B(y: u8) }` is read with
`top: high == 0` and `below: low < 2` in scope. A niche is read from closed
numbers only. At a function type no bytes are a value; at a type whose layout
is not known only a fact in scope answers.

**The bytes of a value.** `to_bytes` of `bytes.lus`:

```
public to_bytes = function (T: Type = _, item: T) -> List(Content(Byte)) {
    fit(size(T), serialize(layout(T), rep(item), 0))
};
public length_of_bytes_is_size = function (T: Type = _, item: T) -> length(to_bytes(item)) == size(T) { .. };
```

`serialize` places each scalar, tag and record where `Reads` reads them, an
integer as `fixed_integer_bytes(x)` (`low_byte(n)` being the `u8` of
`natural_total_remainder(n, 256)`, law `natural_low_byte`), and
`.Uninitialized` in every free byte and for an empty cell; `fit(count, bytes)`
takes the first `count` bytes and pads with `.Uninitialized`. The checker
unfolds a call of `to_bytes` only where conversion compares it with a term of
another head.

```
public serialized_value_reads_back = function (
    layout: Layout,
    value: Rep(layout),
    laid: laid_apart(layout, value) == .Yes,
) -> Reads(layout, value, fit(size_of(layout), serialize(layout, value, 0)), 0) { .. };
public external layout_apart: function (T: Type = _, value: T, whole: whole(layout(T)) == .Yes)
    -> laid_apart(layout(T), rep(value)) == .Yes;
public to_bytes_reads_back = function (T: Type = _, item: T, whole: whole(layout(T)) == .Yes)
    -> Reads(layout(T), rep(item), to_bytes(item), 0) { .. };
```

`laid_apart` says that the parts of a layout lie apart; `layout_apart`, the
one law of the reading, says it of every whole type. So at the type of `item`
the checker proves `read` by `to_bytes_reads_back` and `long` by
`length_of_bytes_is_size`, and a value in hand gives `Filled` and `Bounded`.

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
a constructor a tag names and in the record `held`:

- an address in hand ([Cells and paths](memory.md)), a variable held in the
  program or a field of one, has it: `held_bounded` gives `Bounded` of a value
  in hand;
- `address_as(of, T = T)` has it where `of: Pointer(U)` has and `size(T)` is at
  most `size(U)` (`retyped_smaller_address_keeps_bound`); at a larger `T`,
  `address(of) + size(T) < power_of_two(64)` is a goal of
  [Decided arithmetic](#decided-arithmetic) (`retyped_address_is_bounded`),
  which `placed` of an access in scope can give;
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
by computation where the bytes are `to_bytes(value)` and by a lemma otherwise:

```
public Pads = function (layout: Layout, value: Rep(layout), bytes: List(Content(Byte)), at: Natural) -> ghost Type { .. };
public read_and_padded_bytes_are_to_bytes = function (
    T: Type = _,
    item: T,
    bytes: List(Content(Byte)),
    whole: whole(layout(T)) == .Yes,
    long: length(bytes) == size(T),
    read: Reads(layout(T), rep(item), bytes, 0),
    pads: Pads(layout(T), rep(item), bytes, 0),
) -> to_bytes(item) == bytes { .. };
```

`Pads` says that every free byte is `.Uninitialized`, so below part 1 a full
byte in padding is refused. Past a stretch whose count is no number, `same`
holds only where the type leaves no byte free.

**An empty cell over bytes.** `as_uninitialized` owes `Equal(whole(layout(T)),
.Yes)` and no `Valid`: bytes keep no erased field. At `(a: Atom, y: u8)` with
`Atom` of class `ghost` the layout is not whole, and the one byte stays an
empty `u8` (LUS3002).

**The number of a piece.** For `k` below 8, `natural(bytes.value(bytes.piece(of,
k)))` is `natural_total_remainder(natural_total_quotient(natural(address(of)),
power_of_two(natural_product(8, k))), 256)`, by the law `value_piece`.
`freeze_bytes` leaves that number where it was given a piece (its result
`pieces`). The equation exposes nothing.

**`Plain`.** `Plain(T)` says that every list of `size(T)` numbers is a value of
`T`:

```
public Plain = function (T: Type) -> ghost Type {
    function (values: List(u8), long: length(numbers(values)) == size(T))
        -> Valid(T, contents(numbers(values)))
};
```

A hole of it is the hole of `Valid` under the two binders. It is decided where
`T` asks no more of each byte than to be a number or free: integer types,
`Byte`, `Unaligned` of one, and arrays, tuples and records of those. It fails
(LUS3005) at a `Pointer`, a type with a tag, a function type, an erased or
tracked field, and a type whose layout is not known; a type variable takes it
as a premise. `device.read` asks it. At an
array the proof is `array_of_plain_is_plain(E, n, sized, each)(values, long)`,
`sized` being `NaturalLess(0, size(E))`, so no cell is written out.

**The length.** The hole owes `Equal(length(bytes), size(T))` first, a goal of
[Decided arithmetic](#decided-arithmetic), the length read off the form of the
list by the table of [Cells and paths](memory.md) with
`length_of_append_is_sum_of_lengths`, `length_of_replicate_is_count` and
`contents_keep_length` as hypotheses (LUS3005, with what LUS3001 shows). A type
no bytes are a value of, or whose layout is not known, fails before.

The bytes are then read as a written list. Bytes before the first stretch whose
count is no number are read at their place; past it, nothing is, except where
the stretch is `contents(numbers(values))` and ends the list: its numbers are
read in order, an integer by `numbers_at_read_as_integer`, a `Byte` by
`number_at_reads_as_byte`, with indices below the length by
[Decided arithmetic](#decided-arithmetic).

## Depth

```
public external depth: function (P: Type) -> Natural;
```

`depth(P)` of the prelude is the largest bound of a `Mask` the type `P` reaches
([Invariants](concurrency.md#invariants)), `0` where it reaches none. The
checker computes it from `P`:

- `Mask(thread, .At(b))` reaches `b`. A `Mask` at `.Top` is above every level,
  and one whose bound does not reduce to `.At(b)` reaches `depth` of itself, an
  atom;
- a `type` and a tuple type reach what the types of their fields reach. A
  declared former reaches what its type parameters reach, a family what it
  reaches under its binders;
- a `type` met again at all the same parameters, as `Self` or anywhere after
  it was read to its end, reaches nothing more, and so where its parameters
  differ only in which binders inside the type they name. At other parameters
  it is read again where it stands: with `Step(back: Trade(P, Q, bound = n),
  other: Self(9))`, `Far(3)` reaches 3 and then 9. A reach that does not end
  stops at a budget of the run, of formers nested and in all, a `type` read
  again at the same parameters not counted (LUS9002). A bound that
  names a binder inside the type is never below a level;
- a `match` that does not reduce reaches what its branches reach. Met again on
  the same terms, or on pieces its branches bound (a variable a branch bound in
  the place of a term that reduces no further, the other terms the same or
  reducing on neither side), it adds nothing, by induction; on other terms it is
  read again. A call of a definition that does not reduce is an atom;
- an erased or tracked function type reaches what its binders and result
  reach;
- `Trade(Give, Get, bound)` reaches what `Give` and `Get` reach, and `bound`;
  `trade.make` owes that the kept part reaches no more
  ([The kept part](concurrency.md#the-kept-part));
- an `Invariant` and a `proposition` reach nothing (rule 4 of
  [Rules](theory.md#rules)), nor does any other type.

`NaturalLess(depth(P), level)`, what the level of an invariant owes, is a goal
form: one `NaturalLess(bound, level)` per bound `P` reaches, in the order of
the type, each by [Decided arithmetic](#decided-arithmetic), or
`NaturalLess(0, level)` where there is none. Elsewhere in a goal of
[Decided arithmetic](#decided-arithmetic), `depth(P)` is one unknown, the
largest of its bounds, read as nested `natural_maximum`; whoever checks the
certificate computes the bounds again. A bound that is a binder inside `P`
leaves `depth(P)` an atom.

A part of `P` that nothing computes, a type variable, an application of a
variable, a call that does not reduce, is one more bound, `depth` of that part,
unless a fact in scope bounds it: `NaturalLessOrEqual(depth(P), depth(Q))`,
`NaturalLess(depth(P), .Successor(depth(Q)))`, or a function type that ends in
one, matched as a fact of [`Splits`](#splits); the part then reaches what `Q`
reaches. The decided term holds each such fact. So the law `shallow` of an
allocator bounds `A.Owned(…)` by its type
([Traits and instances](tokens.md#traits-and-instances)), and a generic
declaration takes `deep: NaturalLess(depth(P), level)`. When it fails the error
is LUS3006, with the `Mask` reached and where.

## `Splits`

```
public external Splits: function (T: Type) -> ghost Type;
```

`Splits(T)` of the prelude says that every token a content of `T` holds, at any
depth, has a part, so an access to a cell of `T` may be split by part
([The search for tokens](tokens.md#the-search-for-tokens)). A hole of it is
decided by looking at `T`:

- an `Allocation`, a `Stake`, a `Seen`, a `Shell` and
  `A.Owned(instance, at, part)` of an `Allocator`
  ([Traits and instances](tokens.md#traits-and-instances)) split; an `Access`
  to a cell of `U` splits when `U` does;
- any other declared type of class `tracked` does not: an `Effects`, a
  `Prophecy`, an `Own`, a `Trade`, a `Cell`, a `SequentialCell`, a `Turn`;
- a declared type of class `free`, `linear` or `ghost` splits, an `Array(T, n)`
  when `T` does;
- a `type` and a tuple type split when every field of every constructor does,
  `Self` at all the same parameters counting as one that does; a `Device`
  splits;
- a function type splits;
- a `match` that does not reduce splits when each branch does
  ([Depth](#depth));
- a type variable of sort `free Type` or `ghost Type`, or an application of a
  variable whose type ends in one, splits; on any other, a fact in scope
  answers, `splits: Splits(T)`.

When it fails the error is LUS4019: "the content holds a `Prophecy`".

## `Objective`

```
public external Objective: function (P: Type) -> ghost Type;
```

`Objective(P)` of the prelude says that a `P` does not depend on what a thread
has seen ([Atomics](concurrency.md#atomics)), so any thread holds it as it is.
`create` and `close` owe it of the content of an invariant any thread opens
([Invariants](concurrency.md#invariants)), and a move between threads with no
memory order asks it ([Atomics](concurrency.md#atomics)). A hole of it is
decided by looking at `P`:

- a type of sort `proposition` is objective, with no look inside (rule 4 of
  [Rules](theory.md#rules));
- `At(Q, v)`, `Invariant`, `Permanent`, `Stake`, `Own`, `Allocation`, `Cell`,
  `SequentialCell`, `Wrote` and `Prophecy` are;
- `Access`, `Frozen`, `In`, `Seen`, `Turn`, `Mask`, `Acquires` and `Releases`
  are not, nor any other declared type of class `tracked`;
- any other declared type of class `ghost` or `free` is; one of class `linear`
  is where this list says so, as `Thread(R)`, and `Array(T, n)` when `T` is;
- a `type` and a tuple type are objective when every field of every constructor
  is, erased ones included, `Self` as in [`Splits`](#splits): `ArrayList` is
  not;
- a sort is, and a function type is ([Functions](syntax.md#functions)). What an
  index of a type names does not count;
- a `match` that does not reduce is when each branch is ([Depth](#depth));
- on a type variable of any sort, an application of a variable or a
  projection, and a call that does not reduce, a fact `Objective` in scope
  answers, asked at every part of `P` before looking at it ([Proofs](#proofs)).

A type that is not objective is made so under a stamp, `At(Q, v)`
([Atomics](concurrency.md#atomics)). A hole that fails is LUS3007, which names
the token and where it stands: "the content holds an `Access`: put it under
`At`".

**`Capturable`.** `Capturable(P)` of the prelude says that `P` is objective
held at `ghost`, as what a lambda captures is
([Functions](syntax.md#functions)). It is decided as `Objective` is, except
that a declared type of class `tracked` counts as objective, a token held at
`ghost` being no resource; a fact of one thread, `In`, still does not. A fact
`Capturable` or `Objective` in scope answers for a part not decided.

```
public external Capturable: function (P: Type) -> ghost Type;
```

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
  on it in code that runs is LUS4003, and having no equation it is stuck under
  `constant` (LUS2029).
- `excluded_middle` is proved from `choice` alone, by Diaconescu's argument. It
  gives a proof and decides no data.

## References

- Pugh, *The Omega Test*, CACM 1992, and Besson, *Fast Reflexive Arithmetic
  Tactics: the Linear Case and Beyond*, TYPES 2006.
  [Decided arithmetic](#decided-arithmetic).
- Nelson and Oppen, *Fast Decision Procedures Based on Congruence Closure*,
  JACM 1980, and Nieuwenhuis and Oliveras, *Proof-Producing Congruence
  Closure*, RTA 2005. [Decided equality](#decided-equality).
- PulseCore and VerusBelt. [Depth](#depth).
- Diaconescu, *Axiom of Choice and Complementation*, Proceedings of the AMS,
  1975. [The classical module](#the-classical-module).
