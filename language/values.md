# Literals, operators, loops and constants

## Literals

A literal is typed by the type expected of it. A number may be a `Natural`,
an `Integer`, a value of an integer type, a float, a `Part` or a `Rational`.
A literal is a value form ([Constants and keys](#constants-and-keys)). Each
form of literal reads the library through a role
([Roles](library.md#roles)).

**Numbers.** A number is decimal digits, or `0x` followed by hexadecimal
digits and `_`: `0x4000_1000` is the number `1073745920`. A float literal is
below (**Floats**).

- A literal at an integer type owes that it fits. Its number lies at or
  above the lowest value of the type and below one past its highest. This
  is a hole of [Decided arithmetic](proofs.md#decided-arithmetic), and
  LUS2015 where it fails.
- Where the sign or the width of the type is a key
  ([Constants and keys](#constants-and-keys)), the hole is decided at the
  definition, with the key a variable, by cases where the key's type is
  finite. `300` does not fit `FixedInteger(.Unsigned, width)`, since it
  fails at `.Bits8` (LUS2015). With `fits: 300 < power_of_two(bits(width))`
  in scope it checks. In each copy of the definition the literal is one
  immediate.
- Any contradiction in scope decides the hole ([Decided holes](proofs.md#decided-holes)). So where no value reaches, a literal that
  does not fit is no error. A number of more than 64 bits fits no integer
  type, and its fit is decided the same way.
- No integer type is the default. Outside an erased position, a literal that
  nothing gives a type is LUS2002, "cannot infer".
- A literal whose type is an unknown waits for the end of its definition, as
  any unknown does ([Application](syntax.md#application)). Its hole is
  decided then.
- In an erased position, a literal that nothing gives a type is a `Natural`, or
  an `Integer` where it is negative. This holds in a comparison too: `1 < 2`
  there is the order of two naturals. At the end of a definition the
  literals are decided first, then the binders that the table of instances
  fills ([Traits and instances](tokens.md#traits-and-instances)). What is
  still open is LUS2002.
- `-` right before a number, where an operand starts, is part of the
  literal. A negative literal is an `Integer` or a value of a signed type. At
  an unsigned type it does not fit (LUS2015). At `Natural` it is a value of
  another type (LUS2001).
- There is no unary minus. The negation of a number `x` is `0 - x`. The
  negation of a float is `negation(x)` of `floats.lus`: `0.0 - 0.0` is
  `+0.0`, where the negation of `0.0` is `-0.0`.

**Integers.** There is one integer type for each sign and width, all of one
declared former of `fixed_integers.lus`, of class `free`:

```
public Sign = ghost type { public Unsigned, public Signed };
public Width = ghost type { public Bits8, public Bits16, public Bits32, public Bits64 };

public external FixedInteger: function (sign: Sign, width: Width) -> free Type;

public u8 = FixedInteger(.Unsigned, .Bits8);
public i64 = FixedInteger(.Signed, .Bits64);
```

Its eight definitions are `u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32` and
`i64`. `u64` is the integer of a count of cells and of an index: every target
of [Compilation](compilation.md) is of 64 bits. There is no integer of 128
bits. A word is read as a number through its view, `natural` of an unsigned
word and `integer` of either sign
([Decided arithmetic](proofs.md#decided-arithmetic)). The view of a literal is
that literal: `natural(width = .Bits8, 1)` and `.Successor(.Zero)` are
definitionally equal. In `natural(1)` nothing fixes the width of the
literal.

The operations on integers are externals of `fixed_integers.lus`, one
instruction each ([Declared functions](compilation.md#declared-functions)). Each is declared once for
the eight types, with the sign and the width as keys. A call finds its keys
from the type of an operand, and where both operands are literals the call
writes them. What each owes and gives is in its declaration.

No value of one integer type stands where another is expected. A program
converts by name, with the conversions of `fixed_integers.lus`.

**Floats.** A literal with a point and a digit on each side of it, or with an
exponent (`e` or `E` and a decimal number with a sign or none), is a float
literal: `1.5`, `-0.25`, `6.02e23`. Where a float is expected, a literal with
no point and no exponent is the float of the same number. The type is `f32`
or `f64` by the expected type, or `Float(precision)` with the precision a key.
That one is read as an integer literal at a keyed width is: one literal for
each value of the key. The value is the float nearest the decimal number,
with a tie to the even last digit, and an infinity past the largest finite
float (IEEE 754). `0.1` is the `f64` of bits `4591870180066957722`, and `-0.0`
has the sign bit set. It stands as the float of those bits, a value form, so
the checker reads nothing of the decimal. A number right after a `.` is never a
fraction.

**Parts and rationals.** A number takes the type expected of it, as
everywhere. Where a `Part` is expected, `3` is the part 3, and a number not
above zero is LUS2039. Where a `Rational` is expected, `-3` is the rational
-3. There is no literal of a fraction. `3/4` where a part is expected is
`3 / 4` of two parts, and `-3/4` where a rational is expected is `-3 / 4` of
two rationals, by the exact quotient. So either stands in a type
([Parts](memory.md#parts)). The operators group as usual: `p * 1/2` is
`(p * 1) / 2`, which is `p/2`. A `Natural / Natural` is the quotient of the
naturals, rounded down, and never a part. A part or a rational is made of
numbers that are variables by its conversion: `part(n) / part(m)`, where
`part` owes `n > 0`, or `rational(a) / rational(b)`. A `Natural` where a
`Part` is expected, or a number of the integers where a `Rational` is, is a
type error that names the conversion.

**Strings.** A string literal is a `Pointer(Text)`. It is the address, in
read-only static data, of the bytes the program wrote, followed by one zero
byte. In an erased position it is those bytes, a `Text`, with no zero added.
`Frozen` of the address and of those bytes holds
([The search for tokens](tokens.md#the-search-for-tokens)). This holds for
any bytes, a zero among them included.

**Lists and arrays.** `[a, b, c]` is a literal of `List(T)`, of
`Array(T, 3)`, or of a `Vector` ([Vectors](memory.md#vectors)), by the
expected type. `[]` is the empty one. `[e; n]` is the list of `n` copies of
`e`, the array of them, or the vector of them, by the expected type:
`zero: Vector(u32, 4) = [0; 4]` is the vector `[0, 0, 0, 0]`. `e` is of class
`free`, or `.Uninitialized` ([A cell and its content](memory.md#a-cell-and-its-content)). One of class
`linear` is used `n` times, which [Classes](theory.md#classes) refuses where `n`
is not 1. Of `[e; n]` with `n` closed, `take(m, ...)` at a closed `m` is
`[e; min(m, n)]`, `drop(m, ...)` is `[e; n - m]`, the empty list where `m`
passes `n`, and `length` is `n`, each computed from the counts in one step, as
an operation of numbers is; the rules check `take`, `drop` and `length`
against the definitions that play their roles.

**`Natural`.** `Natural` has two constructors, `.Zero` and `.Successor`. `3`
is `.Successor(.Successor(.Successor(.Zero)))`. Where both sides of an order
carry a closed offset, a tower of `.Successor` or a closed first argument of
a sum, the steps that peel it are taken in one, at both orders: `k + x <=
j + y` is `x <= (j - k) + y` where `j >= k`, and `(k - j) + x <= y`
otherwise, and `<` is `<=` with one more on its left. These are rules of
reduction. An equation is no order: `Equal` of two naturals computes by its
row ([Conversion and equality](theory.md#conversion-and-equality)), and
[Decided arithmetic](proofs.md#decided-arithmetic) reads one with offsets. A call of an order stays the call until it is computed,
so [Decided arithmetic](proofs.md#decided-arithmetic) and the bounds of a
`depth` read it by its head. Its functions are definitions of the prelude, and
conversion and decided arithmetic read the operations it declares
([Conversion and equality](theory.md#conversion-and-equality)).

**`Integer`.** `Integer` has two constructors, `.NonNegative(value)` with
`value: Natural`, and `.Negative(predecessor)`, the number
`-(predecessor + 1)`. So every integer has one spelling: `-1` is
`.Negative(0)`. Its orders are of class `ghost`.

## Operators

The operators are `+`, `-`, `*`, `/` and `%`, and the comparisons `<`, `<=`,
`>`, `>=`, `==` and `!=`. How they bind is [Grammar](syntax.md#grammar). At a
type, each is the operation of the instance the table gives at that type,
with what it owes and the equation it gives
([Traits and instances](tokens.md#traits-and-instances)). `>` and `>=` are
`<` and `<=` with the operands swapped. This section says at which type an
operator is, where it may stand, and what no instance says.

**At which type.**

- Where a sort is expected, a comparison is its proposition
  (**Propositions**, below). Anywhere else it decides it: its value is a
  `Decision` of the proposition as written.
- Where a `Natural` or an `Integer` is expected, or nothing is and an operand
  is a `Natural`, an `Integer` or a constructor of one, an operator of
  arithmetic is at that number.
- Anywhere else an operator takes two operands of one type. The keys of its
  instance come from that type, and an arithmetic result has it. An operand
  with no type of its own takes the type of the other: a literal, or a
  `match` or block whose value is one. The type expected of an arithmetic
  operator reaches its operands. In code that runs, a comparison says nothing
  of its operands, so two literals there are LUS2002.
- Two operands of two types are a type error. One is converted by name
  ([Literals](#literals)).

**Where an operator stands.** An operator stands only where its operation is
erased or is one instruction ([Declared functions](compilation.md#declared-functions)). Its operation
is erased at `Natural`, `Integer`, `Part` and `Rational`, and in erased or
tracked code ([Rules](theory.md#rules), 6), in what the checker computes, the
top level among it, and in a function the checker runs. Erased, it is the
call of the instance's operation in an erased position, whose operands are
erased there: so in tracked code `a + 0` of `a: ghost u64` is a value held
`ghost`, and a comparison is the decision the table gives, computed. It is one
instruction at the eight integer types and the two float types, and for `==` and `!=` on two addresses. Elsewhere it is LUS2016, whose
fix writes the call: `addition.sum(a = a, b = b)`. So `==` and `!=` where code
runs, at a type outside these, are LUS2016, whose fix writes
`instance.decide(a, b)` of an instance of `DecidableEquality`. Where code
runs this comes first: the operator is LUS2016 whether or not the table
gives the type an instance, and the fix is written where it gives one.
Where its operation is erased, an operator at a type to which the table gives
no instance of its trait is LUS2001: an order of a type that has none is
LUS2001.

**What it owes.** What an operator owes is a hole, decided by
[Decided arithmetic](proofs.md#decided-arithmetic). Operands run left to
right, so `f() > g()` runs `f` first. `+` does not wrap and does not trap. It
compiles only where the sum is proved to fit, and the error is the
counterexample. Otherwise the program calls a checked or a wrapping form by
name ([Literals](#literals)). No operator stands for an operation of bits:
`and`, `or`, `xor`, `not`, `shift_left` and `shift_right` are called by name,
and find their keys as an operator does.

**Floats.** A float literal takes the type of the other operand. A comparison
with a NaN is `.No`, and `!=` is `.Yes` there. `%` on a float is a type error,
since the table gives a float no instance of `Remainder`. `a * b + c` is two
roundings. `fused_multiply_add` and `square_root` are called by name.

**Addresses.** `a == b` on two `Pointer(T)` decides
`Equal(address(at = a), address(at = b))`, never `Equal(a, b)`. Two cells with a size, of two allocations, are at two addresses ([Addresses](memory.md#addresses)). Two live
cells with accesses in scope at parts that sum above 1 are apart
([The search for tokens](tokens.md#the-search-for-tokens)), so there equal
numbers say the cells are one. `a != b` decides the negation. No other
operator takes an address.

**Propositions.** Where a sort is expected, a comparison is a proposition and
nothing of it runs. `a < b` is `Less(a, b)` and `a <= b` is
`LessOrEqual(a, b)` at the `Order` the table gives the operands, elaborated
to the definition the instance holds at that number. `a == b` is `Equal(a, b)`
and `a != b` is `Not(Equal(a, b))`. Two kinds of operands differ:

- At two floats of one type, `<`, `<=` and `==` are `Before(a, b)`,
  `BeforeOrSame(a, b)` and `Same(a, b)`, IEEE 754's. `0.0 == -0.0` holds
  where `Equal(0.0, -0.0)` does not.
- At two addresses, `a == b` is `Equal(address(at = a), address(at = b))`, and
  they have no order.

At an integer type the propositions are those of the numbers
([Literals](#literals)), and `Equal(a, b)` computes to the equality of the two
numbers ([Conversion and equality](theory.md#conversion-and-equality)). The
operand with a type of its own is read first, and the other is checked
against it.

**Propositions over numbers.** A proposition is over numbers where an operand
is a `Natural`, an `Integer` or an operator of arithmetic, or where the two
operands are words of two integer types. The operands then meet in `Integer`
where one is an `Integer`, a word of a signed type or of a sign not known, or
a number below zero. Otherwise they meet in `Natural`. An operator of
arithmetic counts here as each of its leaves, so `x * y == y * x` of two
`Integer` meets in `Integer`. A word is read by its view, and a `Natural`
beside an `Integer` by `.NonNegative`. With `count: u64` and `n: Natural`,
`count + 1 <= n` is `natural(count) + 1 <= n` at `Natural`. Two words of one
type are compared as that type. A signed word where a `Natural` is declared
is a type error. `Part` meets no other number, and a float is never read as a
number.

Where no operand has a type of its own and the type of one is not known yet,
the comparison waits for it, an equation as an order, and is read once it is
known: the type says what the operands meet in and which instance decides
them. With `y` of a type a later statement fixes at `u8`, `y == 3` is read at
`u8`. Where the definition ends and nothing gave one, the operands are numbers
by the rules above.

In an erased position, arguments that meet in one binder whose type is still
open meet by the same rule, whichever comes first: the binder is solved from
all of them. Elsewhere two types stay a type error. In a proposition, an
operator of arithmetic whose leaves are all literals is a number at once:
`40 * 40 == 1600` is the equality of the product of two naturals and `1600`.

**Deciding a proposition.** `decide(P)` reads `P` where a sort is expected,
reads its head before each step of computing it, and gives the decision the
table gives for that head: the decision of the instance at the type of the
operands for an order or an equality, and the decision of the addresses for
two addresses. `Not(Q)` is decided by the negation of the decision of `Q`. The
value is the call, of type `Decision(P)` with `P` as written. A proposition
that reaches no decision is LUS2001. A definition named `decide` in scope is
called as it is.

For every `Q` that `decide` reaches, the checker reads
`Not(Not(Q))` in scope as `Q`. So the `.No` of `a != b` and of
`decide(Not(Q))` keeps its fact. Conversion does not take `Not(Not(Q))` for
`Q`.

**Numbers.** At `Natural`, `Integer`, `Part` and `Rational` the operators are
erased: no value of these is in the program. A word where a `Natural` is
expected is read by `natural`, and where an `Integer` is by `integer`,
wherever it stands: an operand, an argument, the length of an `Array`, the
count of `[v; n]`, as the type expected stands where the word is read
([Application](syntax.md#application)). With `capacity: u64`,
`Pointer(Array(T, capacity))` is `Pointer(Array(T, natural(capacity)))`. A
signed word where a `Natural` is expected is LUS2001. A part has no `-` and no `%`, since the table gives it no
instance of either.

**A name standing unapplied.** Where a function is expected, a name of a
function stands without its arguments. It is the lambda over the binders of
the expected type that calls it with every argument, its implicit binders
found and a binder of a trait of the table filled, so `Sorted(Less, items)`
checks. That call is written in the order of the function's binders and read
as any call is ([Application](syntax.md#application)). A binder of the
expected type is the entry of the function's binder of its name, at that
binder's place; the written ones whose name the function has not are, in the
order of the expected type, the entries of the written binders no name took,
in their order; one with a default whose name the function has not is no
entry, and stays in scope for the search. So where `function (a: u8, x: u64)
-> u64` is expected, `take = function (y: u64, a: u8) -> u64` is called as
`take(y = x, a = a)`. A written binder of the expected type that finds no
binder left is an entry too many, and a binder of the function that no entry
fills is left out, each as Application says. Where the table fills the
instance at a number,
the name is the definition the instance holds there: `Accessible(Less, m)`
with `m: Natural` is the accessibility of the order of the naturals. A
proposition among the binders that nothing fills is LUS2001: `sum` at `u64`
owes that the sum fits, and is no function of two `u64`.

**Hoisting.** An operator, and a call that is no term
([Blocks](syntax.md#blocks)), inside an expression is bound in front of the
statement it stands in, left to right, to a fresh name. Its equation is a
hypothesis of every later hole, and a program names it only by a tuple
pattern: `(sum = s, same = e) = a + b;`.
`mid = lower + { upper - lower } / 2;` is:

```
t1 = upper - lower;                // e1: t1 == truncated_difference(upper, lower)
t2 = t1 / 2;                       // e2: t2 == natural_total_quotient(t1, 2)
mid = lower + t2;                  // e3: mid == lower + t2
```

- A block with no statement inside an expression only groups.
- The body of a function, a lambda, a branch or a loop is a block of its own:
  an operator in its last expression is bound inside it.
- In an erased position an operator is bound in front of a statement there,
  erased too. Where none stands, in a type or an erased argument, it is the
  call in place, and its equation is no hypothesis.
- A proposition and a function of a number are never bound: they stand where
  written, erased.

In what the checker computes, the top level among it
([Constants and keys](#constants-and-keys)), nothing is bound in front: the
call stands in place and computes.

## `loop`

```
lower: u64 = 0;
upper = count;
loop search (upper_ok: upper <= length(items)) {
    .Yes = lower < upper else {
        .No { .None }
    };
    mid = lower + { upper - lower } / 2;
    ...
    match ord.less(a = key, b = probe) {
        .Yes { mutable upper = mid; search() }
        .No { mutable lower = mid + 1; search() }
    }
}
```

A `loop` is a function called where it is written. Every call of it in code
that runs is a jump, and grows no stack ([Control](compilation.md#control)). Its
name is required, and is in scope in its body only. `search()` is the next
turn, and `search.break(value)` leaves the loop with `value`, from any depth
inside it. `self` names the innermost `function`, never a loop
([Definitions](syntax.md#definitions)).

- **Written variables.** What changes from turn to turn is held in locals of
  the scope, bound before the loop. The body writes them with `mutable`
  ([Blocks](syntax.md#blocks)), not through an address, at any depth, inner
  loops included. These are the loop's **written variables**, and no list
  declares them. At the head of a turn each holds what the turn before left.
  They form a telescope in the order of their bindings. The type of each is
  its type at the entry, and a type that names another written variable reads
  its current value. At every call and every exit a written variable has that
  type (LUS2001 at the first that does not fit).
- **A local with an address** that the body writes keeps its cell, made where
  it was bound ([A local with an address](memory.md#a-local-with-an-address)). Its access is a token the loop
  carries (below). Where its content at the entry is `.Initialized` of its
  value, the value follows the local, and the content is `.Initialized` of
  its current value at every call and every exit.
- **Invariants.** The list after the name holds the invariants: binders that
  do not run, facts, erased values and tokens. They are stated over the
  current values of the written variables. Each is held at the class of its
  type ([Classes](theory.md#classes)), and the list is a telescope. At the
  entry and at every call, an invariant left out is found as a binder with
  `= _` is ([Application](syntax.md#application)), a token by the search
  ([The search for tokens](tokens.md#the-search-for-tokens)), and a default
  `= e` is that of a parameter. A call may write one by name:
  `search(upper_ok = proof)`. In the body each is a local of its name. An
  invariant is a binder of the loop's function, so one that runs is LUS2022,
  as for any binder ([Application](syntax.md#application)): a value that runs
  is a written variable. With no invariant the parentheses are left out.
- **Calls.** `name()` jumps to the top of the body, with the written variables
  as they are and the invariants found or written. `name.break(e)` leaves the
  loop with the value `e`. `name.break()` leaves with a block of no value, so
  where the loop gives a tuple it gives that tuple with every field found
  ([Blocks](syntax.md#blocks)). LUS2012 and LUS2027 are said where these do
  not fit. Each ends its path: it is the last expression, or the last
  statement, of its block. A block or a branch that ends in one agrees with
  any type, as a `match` with no branch does ([`match`](syntax.md#match)). A
  value used once in scope there goes to the turn or the exit it jumps to,
  and is counted there ([Classes](theory.md#classes)).
- **Where a call stands.** A path from the body down to a call goes only
  through blocks, branches and the bodies of inner loops. A `match`, block or
  loop that holds a call and is no end of the body is bound in front of its
  statement, in the order the statement runs, as [Blocks](syntax.md#blocks)
  says. The code after it is a local function its ends call
  (**The translation**, below). A call anywhere else in code that runs, as an
  argument, inside a lambda or under `constant`, is LUS5002: it would read as
  a call that comes back, and it would not. A loop's name is no value, and
  `break` is its only field (LUS2011).
- **In erased or tracked code** ([Rules](theory.md#rules), 6), in an erased
  or a tracked function or an erased position, `name()` may also stand where
  any call may. It then comes back. It is a run of the loop from the current values, which gives the value of the
  loop, and after it the written variables hold what that run left, as after
  the loop. Walked before an exit makes the loop's type
  ([Tuple types](syntax.md#tuple-types)), it reads that type not known yet,
  and waits for it as any reading of an unknown does; where the loop ends
  with no exit having made it, that section says the error. The
  meeting of the entry, the calls and the exits is of the types carried,
  not of the loop's value (**The carried type**, below). It ends by the
  measure as any call does. `name.break(...)` ends its path there too.
- **Exits.** A path of the body that ends in no call of a loop leaves the
  innermost loop, with the value at its end or with none. `name.break` leaves
  the loop it names. A binding with exits ([Blocks](syntax.md#blocks)) leaves
  early. The value has the expected type, the same at every exit. With none
  expected it is an unknown made outside the loop ([`match`](syntax.md#match)).
  Where no value is expected the loop is a statement. A loop with no exit has
  any type and agrees with any tokens, as a `match` with no branch does. An
  exit whose value holds a value of a type no constructor of which can be
  built, as an `Exited`, has ended, and gives nothing beside it
  ([`match`](syntax.md#match), A path that has ended).
- **After the loop** each written variable holds the value it had at the exit
  taken, at its type read over those values, and the type of the value may
  name them. A type written for the name the loop's value is bound to names
  them so too ([Blocks](syntax.md#blocks)): in
  `done: (zero: count == 0) = loop step { ... }`, with `count` written by the
  body, each exit gives a proof over `count` as it is there, and after the
  loop `done.zero` is over `count` as the exit left it. A type expected of
  the loop by anything else names what was bound before the loop ran, and no
  exit reads it again. What else is known is what the value of the exit says. An
  invariant need not hold at an exit, and what the body learned stays in it.
- **Tokens.** The body reads the locals around it as they are, a loop being no
  value that holds them. A value used once from outside that the body uses and
  does not write enters the loop, which **carries** it. Whether a value is
  used once is read from its type where the loop begins
  ([Application](syntax.md#application), Unification). At every call, and at
  every exit that does not take it, it is in scope at its carried type
  (below), read over the current values of the written variables. After the
  loop it has that type with its opened parts as at the exit taken. So the
  body takes it only on a path that leaves, and the count refuses it elsewhere
  ([Classes](theory.md#classes)). A token of an
  invariant leaves at an exit in the value, or as a token of the scope after
  the loop with the type the first exit gives it, as a token leaves a `match`
  ([`match`](syntax.md#match)). Where the value takes a token as a `tracked`
  field, or several where it is split by part
  ([The search for tokens](tokens.md#the-search-for-tokens)), every exit takes
  the same ones. The tokens a loop takes come back after it with no name, as
  what a call gives back.
- **Locals of the body** are new at every turn. The cell of one with an
  address ends at the `}` of its block, before a jump leaves the block
  ([A local with an address](memory.md#a-local-with-an-address)).

Loops nest, and a call may jump to or leave any loop around it:

```
row: u64 = 0;
found = loop rows {
    .Yes = row < height else { .No { .None } };
    column: u64 = 0;
    loop columns {
        .Yes = column < width else { .No { } };
        ...
        match hit {
            .Yes { rows.break(.Some(cell)) }
            .No { mutable column = column + 1; columns() }
        }
    };
    mutable row = row + 1;
    rows()
};
```

**The carried type.** The entry of a loop, each call of its name and each exit
are one meeting ([Where paths meet](syntax.md#where-paths-meet)). The carried
type of a token is its type at the entry with the parts that differ between
these paths opened, as at any meeting. An index the token's former declares a
log is carried as that rule says, and the `Effects` is no exception. What the
loop adds:

- An opened part is an erased invariant with no name, of the type of its
  place. So the carried type holds at the entry and at every call and exit by
  construction.
- The written variables are paths of the meeting too. An opened part whose
  value at the entry is that of a written variable of its type, or the view
  of an unsigned one, follows the first such variable in the order of their
  bindings, as a type that names the variable does. Where a call gives it
  another value it follows the next, and with none left it is a value with no
  name.
- An index at a log is `join(t0, entry)` from the head on, `t0` its value at
  the entry and `entry` the part, the unit at the entry: a log only grows, so
  the paths begin at `t0`. A step that reads the index reads `t0` under what
  the turns add, and keeps nothing for it.
- What the body asks at a call waits on what the call gives. The body is read
  once, with the opened parts as unknowns. Which order the calls are met in
  changes nothing.
- A step that takes a value apart where it stands cannot wait: the rest of
  its block is read under what it takes apart. A read of a cell is one, since
  it takes apart the equation of what it read. A part such a step reads is
  kept, its value at the entry, and a call that gives it another value is
  LUS2001 at the call. Where a turn changes it, the loop's list states the
  token as an invariant.

```
counted: u64 = 0;                   // a `Tally(0, .Nil)` is in scope
loop tally {
    .Yes = counted < limit else { .No { } };
    note(item = counted);           // `Tally(c, items)` becomes `Tally(c + 1, .Prepend(counted, items))`
    mutable counted = counted + 1;
    tally()                         // carried as `Tally(natural(counted), _)`
}
```

`Tally` is a token of the program's own module. At the call both parts of its
type differ from the entry. The count was `0` at the entry, as `counted` was,
so it follows `counted`. The items open to a value with no name. The body is
read with `Tally(natural(counted), items)`, and the call fits.

A read in the body keeps what it reads:

```lus
(Pointer, Access) = std.memory;

total = function (at: Pointer(u64), v: ghost u64, h: Access(at, v), n: u64)
    -> (h: Access(at, v), last: u64) {
    i: u64 = 0;
    last: u64 = 0;
    loop step {
        .Yes = i < n else { .No { } };
        mutable last = at.dereference;  // the content of `h` is kept: `.Initialized(v)`
        mutable i = i + 1;
        step()                          // fits: the content is the same
    };
    (h = _, last = last)
};
```

Had the body written `mutable at.dereference = i;` after the read, the
call would give `.Initialized(i)` where `.Initialized(v)` is kept: LUS2001
at `step()`.

**What is written.** What no call changes, and what follows a written
variable, is kept of the type at the entry. The rest is opened. A relation
that the entry does not show is written as an invariant. In `fill` below the
content is `[.Uninitialized; n]` at the entry and a prefix of `i` cells filled
at every call, which the meeting opens to a value with no name. Where an
opened part is too little for a step of the body that waits on it or for
what follows the loop, the error stands where more is asked, a proof that
reads it, a read of a cell not full after the loop or a result that asks a
content, with a note at the call that opened it. Its fix states the
invariant.

A buffer filled by a loop has its access as an invariant:

```lus
(Pointer, Access) = std.memory;

fill = function (n: Natural = _, buffer: Pointer(Array(u64, n)), access: Access(buffer, [.Uninitialized; n]) = _,
                 count: u64, same: count == n = _, value: u64)
    -> (access: Access(buffer, [value; n])) {
    i: u64 = 0;
    loop cells (
        i_ok: i <= n,
        access: Access(buffer, append([Content.Initialized(value); i], [.Uninitialized; truncated_difference(n, i)])),
    ) {
        .Yes = i < count else {
            .No {
                full = filled_prefix_without_spare_is_full(value, i, n = n, _, spare = truncated_difference(n, i), _);
                (access)
            }
        };
        mutable buffer[i] = value;
        next = i + 1;
        step = writing_next_cell_grows_filled_prefix(value, k = i, next, _, spare = truncated_difference(n, i), rest = truncated_difference(n, next), _);
        mutable i = next;
        cells()                        // `access` is found, with the content `step` names
    }
};
```

**How it ends.** A definition that calls itself ends. This holds for a `loop`,
a `function` written in a body that calls itself, and a definition of the top
level, alone or in a cycle of forward declarations
([Termination](syntax.md#termination)). It holds alike where the definition
runs and where it is erased. A `loop` marked `unbounded` owes nothing. Any
other is accepted by the first that holds:

1. **Structural.** A list of the parameters of a function, or of the written
   variables of a loop, by which every call is smaller
   ([Termination](syntax.md#termination)). For a loop, the call passes a piece
   of what it held at the head of the turn. `fuel.below(p)` is a piece of
   `fuel: Accessible(less, x)`. A definition accepted so is kept as written,
   and unfolds as [Termination](syntax.md#termination) says.
2. **Inferred measure.** Only where no list goes down. The first of these that
   goes down at every call:
   - `truncated_difference(natural(b), natural(a))` for each test `a < b` with
     a side that leaves;
   - the view `natural(x)` for each written variable or parameter of an
     unsigned type;
   - `x` for each `Natural` one;
   - `length(x)` for each `List` one;
   - `nodes(x)` for each one of another inductive type, the number of its
     constructors.

   Else an order of them, the first counting most, where at each call one
   goes down and each before it stays the same by computation. Which one is
   found changes nothing. In a cycle, each member has a measure, all into one
   order, and every call of the cycle makes the callee's measure lower than
   the caller's. A candidate that a limit of the checker kept undecided is not
   ruled out. Where none goes down and one stopped at a limit, the error is
   that limit's ([Limits](errors.md#limits)).
3. **Turns that wait.** Each turn either makes a measure of 1 or 2 go down,
   or waits: it spends an observation that a signal the loop names is unset
   ([A turn that waits](concurrency.md#waits)). The turn after it may have any measure below that of
   the call that entered the loop, in the order of their cycle, and any
   measure where the loop is alone in its cycle
   ([Waits](concurrency.md#waits)). The loop names the signals it may
   wait on in its list, as an erased invariant whose type is the role "the
   signals a loop waits on", `WaitsOn` ([Roles](library.md#roles)):
   `waits: WaitsOn([ready])`.
4. **A server loop.** A loop with no measure where each turn's `did` holds an
   event the library declares observable ([The trace](library.md#the-trace)),
   and the thread owes nothing at each call of its name. Its measure is the
   observable events left before an arbitrary N-th one. A turn may instead
   keep the events and make a limit go down, which a turn with an event may
   set again, to any value. The measure is then the pair of the events left
   and the turns left, in lexicographic order. A turn's `did` is found at
   the call as at an exit: the trace at the head of the turn taken off the
   trace at the call ([Where paths meet](syntax.md#where-paths-meet)). The
   thread owes nothing where the loop carries the `Obligations` of its
   thread with nothing owed, as an `unbounded` loop does
   ([Termination](syntax.md#termination), May not end). A turn that changes
   what the thread owes and changes it back opens it in the carried type,
   so the loop states it as an invariant, `owes: Obligations(thread, .Nil)`.
   A loop that does not carry it is no server loop. A read that fails with
   `.WouldBlock` is no
   event, so a loop that polls states a limit, and its measure is the turns
   left:

   ```
   tries: u64 = 0;
   loop poll {
       match read_now(stream, buffer) {
           .Read(n) { poll.break(.Got(n)) }
           .WouldBlock {
               .Yes = tries < limit else { .No { poll.break(.TimedOut) } };
               mutable tries = tries + 1;
               poll()
           }
       }
   }
   ```

5. **Error.** LUS5005, "cannot prove that it ends". It says what was tried,
   the counterexample of the best candidate, and the ways out: a written
   `fuel`, and for a `loop` that runs, `unbounded`.

A definition with an inferred measure is the definition with a fuel. It is a
function of its parameters and a fuel, structural on the fuel, and the
definition calls it with the accessibility of its measure. In a cycle each
definition has its own, of one order. A cycle in which a declared type calls
a member of it goes down by its lists or not at all: a type is no body, and
is given no fuel. The fuel is not
part of the definition's type, so callers see the type as written. It unfolds
as a definition with a written fuel does: where its measure is closed, and not
where the measure is open. A definition that runs compiles to the same code
either way, since the fuel is erased.

A loop's measure goes down from the head of its turn to each call of it. A call
from inside an inner loop that writes a variable knows of it what that loop's
invariants state: a `ghost` copy bound before the inner loop names the value at
the head of the outer turn.

A written fuel is a written variable bound to the accessibility of the
measure, which every turn writes before it calls:

```
fuel = every_natural_is_accessible(n = length(rest));
loop walk {
    ...
    mutable node = next;
    mutable rest = tail;
    mutable fuel = fuel.below(shorter(tail));
    walk()
}
```

**`unbounded`**, after the name and the invariants of a `loop`, has no measure.
The loop may still leave, and the definition around it may not end. What a
thread owes where it enters one is
[Termination](syntax.md#termination), May not end.

**The translation.** A `loop name (p1: P1, ..., pk: Pk) { body }` whose
written variables are `x1: T1, ..., xn: Tn`, whose opened parts are
`o1: O1, ..., ol: Ol`, and that carries the values used once
`c1: C1, ..., cm: Cm` at their carried types, is the function

```
function (x1: T1, ..., xn: Tn, o1: ghost O1, ..., ol: ghost Ol, c1: C1, ..., cm: Cm,
          p1: P1, ..., pk: Pk, fuel: Accessible(Less, m)) -> (x1: T1, ..., xn: Tn, value: R, ...) {
    body
}
```

with `m` the measure and `R` the type of the value. It is applied at the
entry to the current values, the opened parts and the invariants found there,
and to the accessibility of the measure. Its result holds the written
variables, the value and the tokens that leave beside it. After the loop each
`xi` is bound to its field. In the body every `name(a1, ..., ak)` is that
function applied to the current values, the opened parts found there,
`a1, ..., ak`, and `fuel.below(_)`. Every exit and every `name.break(e)` is
that result, with `e` as `value`. A call that comes back is the same call:
the written variables are bound to the fields of its result, and its value is
the call's value.

- On the path from the body to a call of a loop, the code after each `match`,
  block or loop, to the end of the body, is a local function of the values it
  reads, called at each end of that `match`, block or loop. So every call of a
  loop is a tail call of the core.
- The body takes the fuel apart first, `.(below) = fuel;`, so a call computes
  only on a fuel that is a constructor ([Termination](syntax.md#termination)).
  An inner loop calls an outer one with the outer fuel's `below`.
- An `unbounded` loop is the same without `fuel`: the one recursion the core
  takes on trust.
- The opened parts are erased fields of the result, values with no name after
  the loop.

## Constants and keys

`constant e` says the checker computes `e`. `constant T`, with `T` a type, is
the type of a `T` the checker computed. A key, `name: constant T`, is given
such a value at every call, and the definition is compiled once per value
([Instances](compilation.md#instances)). A function whose result is
`constant U` runs in the checker at every call. `ghost` is another thing: it
says what is not in the program ([Classes](theory.md#classes)).

**Grammar.** `constant` is a prefix of an expression, last in the order of
prefixes, tighter than an operator and looser than an application
([Grammar](syntax.md#grammar)): `constant { f(x) + y }` covers the sum. Before
a type it is the type of its computed values, and before any other expression
it computes it. `constant Type` is `Type`. The type `constant T` stands only at
the head of the type of a binder, where it makes a key or, in a function the
checker runs, a binder of that function. It also stands at the head of a
result, where it makes a function the checker runs. Anywhere else it is
LUS2018.

**One modality.** `constant e` has the type `constant T` when `e` has the type
`T`, and a value form of `T` fits `constant T` too. A value of `constant T`
stands wherever a `T` is expected, as its value form. A constant is copied
wherever it is read, into every call and every copy, so it is of no type
used once: a key, a constant or a binder of a function the checker runs
whose type is known to be used once is LUS2018, and so is a value the
checker computes at an instance where its type is used once. A `T` stands where a
`constant T` is expected only where the checker computes it: a term that
mentions a variable of the program there is LUS2030. `constant` on a term the
checker already computes, a value form or a term of class `ghost`, changes
nothing.

**Value forms.** A **value form** is one of these:

- a literal, a float literal, or the float of the bits of an integer literal
  ([Literals](#literals));
- a vector literal whose items are all closed, which is one constant vector in
  code that runs;
- a string;
- a constructor or a tuple applied to value forms, with its erased fields
  dropped;
- an array literal of value forms, the one value form of an `Array(T, n)`
  ([Arrays](memory.md#arrays));
- a lambda, which captures erased variables only
  ([Functions](syntax.md#functions));
- the name of a function, a type, a declared value in the program, or the
  name of a cell of static memory;
- `.pointer` of a constant;
- the address of a field, or of an element at a closed index, inside one of
  those three: a symbol and a constant offset, which the linker resolves.

A closed index is a number the checker knows inside the array. The address is
then `at_cell(table.pointer, 3)` itself, and no instruction computes it. A vector literal
with an item that is not closed is built when the program runs
([Vectors](memory.md#vectors)).

**What is closed.** A term is **closed** when it mentions no variable of the
program. A variable of the program is a parameter, or a name bound by a
binding or a pattern, held at `linear` or `free`. These are no variables of
the program: a variable held at `ghost`, a top-level name, a key or another
binder of type `constant T`, and a binder the type of its function calls
through (rule 6 of [Rules](theory.md#rules)). A mention in an erased position
mentions nothing that runs, and is none either. A term that mentions a token
is not closed. A binding is transparent ([Blocks](syntax.md#blocks)), so a
name bound to a closed term is closed. A name bound to a call that is no term
is a new value, and not closed. A name a pattern binds out of a closed value
is closed: a `match` on a key is decided in each copy. A block is read once,
in order, with the names so.

**Computing.** `constant e` normalizes `e`, and its value is the normal form,
which has to be a value form. An array literal is a value form of the array
type when its length is that of the type, by computation or by a cast of
[Equal types](proofs.md#equal-types). Otherwise it is LUS2029, naming the head
that stopped it: "stuck at `input`, a parameter", "stuck at `puts`, an
external with no equation", "stuck at `spin`, which may not end", "stuck at
`fixed_integer_sum`, whose result does not fit". That is the one error: the
hole of the operation is not reported beside it. Evaluation works within the
limits of the run ([Limits](errors.md#limits)). A call that is no term runs
where it is written, in the order of its block, whatever its binder.

**In code that runs** a value of `constant T` stands as its value form
([Values](compilation.md#values)). A value code that runs uses holds no token
and no address of the checker's memory (LUS2035): an empty `Stack` holds the
`.Nil` of `Holds` (`chain.lus`) and is no constant.

**What runs.** A binder runs, and has a layout
([Layout](compilation.md#layout)), exactly where the value it binds is in the
program: in the body of a function that is code, where code runs. The result
of a function that is code is such a binder, the value the function gives
back, whether or not a caller names it: `function (g: Flag) -> F(g)` with `F`
of two types of two layouts has none, and with `g` a key each copy has one. A function
is code where its value reaches the program: a definition that runs, a
function written where code runs, and a function the value of a `constant`, or
of a definition of the top level, holds. A function written inside what the
checker computes that is not the whole of it is run by the checker as the
value is computed, as a function of result `constant U` is, and its binders
need no layout there. Where the type of what is computed holds a function, the
value may hold this one: its body is then code, and owes what code owes.
Where a definition writes no type, that type is the one its value is found
at, and what in the function's body reads whether it is code waits for it.

```
// `Tree` has no layout: its `Forest` holds itself.
two: Tree = {
    meeting = function () -> { Tree } { { meeting: Tree = .Node(children = .Nil); meeting } };
    meeting()
};
```

Here no function reaches the program, so `meeting` runs nowhere and `two` is a
`Tree` the checker computed. A binder the checker adds, as the name a part is
bound to in front of its statement ([Blocks](syntax.md#blocks)), is a binder as
any other: it runs where what it binds is in the program. Only what is asked
for exists, and code is asked for by what reaches the program: rustc makes
code of a constant from the value it computes, not from how it was computed,
and Zig analyses the body of a function only where code that runs reaches it.

**The address of a constant.** A constant is a top-level definition that is a
value in the program, a key, or a local of type `constant T`. `.pointer` of it
is the address of its value in read-only static data, a value form that makes
no cell in the frame. It comes with the fact
`Frozen(table.pointer, .Initialized(table))`
([The search for tokens](tokens.md#the-search-for-tokens)). Two constants with
equal values may share an address. The address of a field, or of an element at
a closed index, is made with the same `Frozen`, and so is each mention of a
top-level definition whose value is such an address. An element `table[i]` is
read in place, through that `Frozen`, owing `natural(i) < n`.

`constant Pointer(T)` is an address the checker knows, a symbol and a constant
offset: only static memory has one. As a value form it may stand in a constant
or a cell of static memory: `places: Array(Pointer(u64), 2) = [counter,
table[3].pointer];`. An address loaded from such a table when the program runs
is a new value with no `Frozen`. The program carries the `Frozen` of each
entry as a fact beside the table. The name of a cell of static memory, or of a
declared value of type `Pointer(T)`, is the address. `.pointer` of it is the
address of a word of static data holding that address.

**Keys.** A binder `name: constant T` of a function that runs is a **key**,
written at a call as any binder is ([Application](syntax.md#application)).

- At a call that is compiled, its argument is computed as `constant` computes.
  Such a call is of a function that runs or of a constructor, in a position
  that runs, outside the body of a tracked function or of a function the
  checker runs. A tracked function is counted and emits no code: a call of
  it is not compiled. Stuck, the argument is LUS2029.
  Mentioning a variable of the caller it is LUS2030: "`n` is a key: give it a
  constant", listing the instances in scope for an instance. The argument of
  a `Type` binder or of a binder of a family of types is a type, and a
  variable of the program it mentions is erased in it
  ([Classes](theory.md#classes), Counting): it is computed up to those
  variables, instances that differ only in them are one
  ([Instances](compilation.md#instances)), and where the layout reads one the
  type has no layout ([Layout](compilation.md#layout)). At the call a key is
  erased.
- At a call that is not compiled, its argument is an erased argument as any
  other, neither computed nor asked to be closed.
- Inside the body a key is a closed value of its type, an immediate. A call
  through it is a term, and runs no action
  (rule 6 of [Rules](theory.md#rules)). Every call through a key is direct.

A `match` on a key is decided in each copy. A proof a keyed term owes, such
as a literal that fits or what an operation owes, is a hole decided at the
definition, with the key a variable, by cases where its type is finite. A
`constant`, or a key's argument, stuck only at keys of the definition is
computed in each copy, and is LUS2029 at a copy where it stays stuck. A type
stuck on a key has a layout. `T: Type` and a binder of a family of types are
keys without the word. A binder `n: constant T` of a `type`, and a key that a
`type` written inside a definition closes over, is a key of the type: the type
is laid out at each value of it, and a fact of the type that reads it counts
there ([Layout](compilation.md#layout)). An instance of a trait, `ord: constant Ord(T)`, is a
key whose fields are code addresses, so every call through it is direct
([Traits and instances](tokens.md#traits-and-instances)). A default on a key
is allowed, and `ghost` on a key changes nothing.

**What is chosen at compile time belongs to a definition.** A key, a result
`constant U`, and a `Type` binder or a binder of a family of types of a
function that runs are chosen where a definition is compiled:

- They stand among the binders of a definition at the top level or of a
  declared function, or on its result. On a lambda, or on a function a
  definition gives back, they are LUS2018.
- The type of a key names no binder that runs and is not chosen at compile
  time (LUS2018). An erased binder may be named.
- A local function that runs, that a block binds by name, may have them. It is
  a definition at the top level, made where the block binds it, whose first
  binders are the locals of the scope it names: a key stays a key, and any
  other becomes an erased binder. Its name stands only as a callee (LUS2018).
  In erased or tracked code it is never compiled, and is no error.
- A function type with a key or a `Type` binder has no value in the program. A
  value of it is held at `ghost`, or is a key or a field of a key. A binder or
  result in the program of a type that holds one, at any depth, is LUS2018.

A definition has one body per value of its keys reached from `main`. Inside a
cycle of forward declarations, an argument of an instance binder at a call of
the cycle is the caller's very binder, or a piece of it that a pattern takes
out, or mentions none, or grows from those it mentions. An instance binder is a
key, a `Type` binder or a binder of a family of types. One that grows from
another may not reach it again through the cycle (LUS6004). `f(n = n + 1)`
and `f(T = Pair(T))` are refused. `f(A = B, B = A)`, `f(n = 3)` and, in the
branch `.More(less)` of a `match` on `n`, `f(n = less)` are not: a piece is
smaller, and makes as many copies as the value has levels. A function a block binds that calls
itself is a cycle of one. A variable the body binds counts by what it is bound
to. A function the checker runs has no key, so its calls choose nothing.

```
scan = function (input: u64, n: constant u64) -> u64 {
    step = constant crc_step(crc = 255);   // an immediate
    next = crc_step(crc = input);       // runs
    bad = constant crc_step(crc = input);  // error: stuck at input (LUS2029)
    ...
};

scan(input = x, n = 8);                 // scan compiled for n = 8
```

**Constants that change.** A local of type `constant T` has no cell in code
that runs. `mutable n = e;` writes it in the checker, with `e` closed, on a
path the checker decides. Where paths meet, at the end of a `match` and at
the head of a loop ([Where paths meet](syntax.md#where-paths-meet)), the
constant is computed as any constant is, and it is LUS2034, once, at the
`match` or the loop:

- after a `match` whose subject the checker does not compute, a constant
  written in a branch stops at that branch, whether read after or not. The
  subject may be a value of the program or a call that does not reduce, as
  of an `external`;
- a constant written in the body of a loop that runs stops at the loop,
  since a turn reads it before the turns that write it are read.

A `match` reduces only on a subject the checker knows, whatever its branches
give. So two branches that write one value stop as any two do: the `match`
would be that value only by eta for sums, which conversion does not have. An
or-pattern is a branch for each constructor it names, even where it names
every one. A constant bound inside a branch meets no other path there, so
the branch decides it. A key is written the same way.

**The checker's memory.** Under `constant`, and in a function the checker runs,
code runs as the program would. It has memory of the checker's own: cells,
addresses and tokens, at the layouts of the target
([Layout](compilation.md#layout)).

- The allocators of `memory.lus`, the read and the write, `move_array`,
  `index` and `slice` have equations there, so an allocator written in
  Luminus runs there unchanged. `memory.checker_heap` gives the `Heap` of the
  checker's `malloc`, and `memory.close_checker_heap` takes it back.
- An allocation never fails. Past the limit of the memory the evaluation stops
  ([Limits](errors.md#limits)). A cell ends where the program ends it.
- An `external` with no equation is stuck there, and so is `address` or
  `expose` of an address of the checker's memory. Such an address stands
  only in what the checker runs and in erased positions (LUS2035), and
  so does every token the checker's computation gives, as the checker's
  `Heap` and the access to a cell of its own: no constant is of a type
  used once (LUS2018, One modality). The checker's memory ends wherever a
  value is counted outside its computation: in a function that runs and
  in a tracked function, whose tokens code takes. There the value of a
  call of a function the checker runs is judged as a `constant` is. A
  token so given would be one made from nothing.
- A cell holds a value until a view at another type reads it. `retype` is the
  same place at the other type. `bytes_of` turns it into `to_bytes` of its
  value ([`Valid`](proofs.md#valid)), the value kept while no byte is
  written. An address is its eight pieces, `piece(at, k)`.
- A read through a view reads the bytes back by the layout of its type
  ([Layout](compilation.md#layout)). An integer is read from numbers, lowest
  first. An address is read from the eight pieces of one address. A type with
  a tag or a niche is read by its number. A field or an element of a view is
  read from the range of bytes its layout gives.
- A write through a view puts the bytes of the value in place, and a write at
  the type of the place puts a value there again.
- A byte that holds nothing where one is read, a piece where a number is read,
  a code address and a type with no layout are stuck. `number(n)` of a literal
  is a value form there, and `value(number(n))` is `n`. `freeze_bytes` gives
  the numbers of bytes that are numbers, an undefined byte becoming a number
  the checker does not know: one number, the same at every read, and no
  value form.

**Functions the checker runs.** A function whose result type is `constant U`
runs in the checker at every call, with its memory. Each of its binders of
class `linear` or `free` is a `constant`, written or not, and no key: the
function is not compiled per value. Its body is no code that runs. A call
writes no constant of its caller and gives a value form, so it stands on any
path, as `constant e` does. Its result stands as its value form where code
that runs uses it:

```
crc_table = function (poly: constant u64) -> constant Array(u64, 256) { ... };

table = crc_table(poly = 3988292384);   // runs in the checker: a constant
entry = table.pointer;                  // the address of the table in static data
```

Such a function is a definition at the top level, a declared function, or a
local function a block binds by name. A local one names no local of the scope
(LUS2018), and is decided at its end. A function whose result is a type is the
checker's already ([Functions](syntax.md#functions)).

**`memory.static`** plays the role of the static cell
([Roles](library.md#roles)), and is a function the checker runs.
`memory.static(T = A, value = e)` makes a cell of static memory that holds
`e`, a `constant A`, when the program starts. It gives the address of the
cell, a `constant Pointer(A)`. It stands only as the whole value of a
definition at the top level ([Definitions](syntax.md#definitions)), each a
cell of its own. Anywhere else, called or not, it is LUS2029, "stuck at
`static`". [`main`](library.md#main) says where the access is in scope.

The name so defined is the address of its cell, and does not unfold to the
call: two definitions are two cells, each an allocation of its own
([Addresses](memory.md#addresses)), whatever they hold, so no two are equal
and their accesses are told apart. The checker computes `e` as it computes
every value the program takes, and judges it by its form alone: a value
form that holds no address of its memory (LUS2029, LUS2035). Its class asks
nothing, so `A` may be used once: the cell holds `e` once, and nothing
copies it. The program writes the cell through its address,
`mutable counter.dereference = 1;`, by the access to it.

**The top level** follows this section with no variable of the program in
scope ([Definitions](syntax.md#definitions)).

**What the checker evaluates.**

- A declared function reduces where its type names its value. Its result is an
  integer of a fixed type and an equation, `(r: FixedInteger(s, w), same:
  P(r))`, where `P(r)` comes to an equality of the view of `r` and a closed
  number. The call is the integer of that number, where the type holds it,
  and a proof of `P` at it. So the externals of `fixed_integers.lus` reduce on
  literals to the value their equation names: `4000 + 96` is `4096`. The view
  of the sum of two literals and the literal of the sum are equal by
  computation. The rule reads the type and nothing else, so a declared
  function of a program of that shape reduces the same way. A decision of the
  fixed integers on literals is decided the same way: `3 < 4` is `.Yes`. So
  is a checked form, `checked_convert` among them, `.Ok` or `.Error` with
  the refutation.
- The externals of `floats.lus` on float literals, and `from_integer` on an
  integer literal, reduce the same way. A float they give is the float literal
  of its bits, and `bits_of` of a float literal is its bits. A test of floats
  on literals gives `.Yes` or `.No`, with the proof decided from the bits by
  `class_of`, `sign_bit` and `order_key`, which the rules check as any decided term.
- The allocators, read, write, `move_array`, `index`, `slice`, the cell of a
  local and a constructor started in a cell run in the checker's memory.
- Any other declared function has no equation and never reduces, nor does a
  definition that may not end ([Termination](syntax.md#termination)). A
  `constant` that reaches either is stuck, and a closed call of it runs.
  Whether a call reduces is read off signatures.
- Everything else reduces as erased code does. A `match` on a proof of a
  `ghost` type of one constructor takes its branch whether the proof reduces
  or not (rule 5 of [Rules](theory.md#rules)), so a loop turns as its test
  says, never as its fuel unfolds.

`constant` is not looked at in a type or a proof, and a mention of a `constant`
value where code runs does not make a definition erased
([Where marks are written](theory.md#where-marks-are-written)).

## References

- Pulte et al., *CN: Verifying Systems C Code with Separation-Logic
  Refinement Types*, POPL 2023; Fromherz et al., *Steel: Proof-Oriented
  Programming in a Dependently Typed Concurrent Separation Logic*, ICFP 2021;
  Jacobs et al., *VeriFast: A Powerful, Sound, Predictable, Fast Verifier for
  C and Java*, NFM 2011. The frame of a loop ([`loop`](#loop)).
- Müller, Schwerhoff and Summers, *Viper: A Verification Infrastructure for
  Permission-Based Reasoning*, VMCAI 2016. [`loop`](#loop).
- Maurer, Downen, Ariola and Peyton Jones, *Compiling without Continuations*,
  PLDI 2017. Calls of a loop as jumps ([`loop`](#loop)).
- Ullrich and de Moura, *`do` Unchained: Embracing Local Imperativity in a
  Purely Functional Language*, ICFP 2022. Written variables as the state of the
  function of a loop ([`loop`](#loop)).
- Jacobs, *Modular Verification of Liveness Properties of the I/O Behavior
  of Imperative Programs*, ISoLA 2020. The measure of a server loop ([`loop`](#loop)).
- Davies and Pfenning, *A Modal Analysis of Staged Computation*, JACM 2001,
  and Kovács, *Staged Compilation with Two-Level Type Theory*, ICFP 2022.
  [Constants and keys](#constants-and-keys).
