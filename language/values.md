# Literals, operators, loops and constants

## Literals

A decimal literal is typed by the expected type: `Natural`, `Integer`, an
integer type whose sign and width are closed, a float type, or a `Part`. A
literal is a value form ([Constants and keys](#constants-and-keys)).

- A literal that does not fit its integer type is LUS2015, except where no
  value reaches (below).
- No integer type is the default. In code that runs, a literal that nothing
  gives a type is LUS2002, "cannot infer".
- A literal whose type is an unknown waits for the end of its definition, as
  any unknown does ([Application](syntax.md#application)), and is checked to
  fit then.
- Where nothing runs, a literal that nothing gives a type is a `Natural`, or an
  `Integer` where it is negative: `1 < 2` there is `NaturalLess(1, 2)`. At the
  end of a definition the literals are decided first, then the binders that the
  table of instances fills
  ([Traits and instances](tokens.md#traits-and-instances)); what is still open
  is LUS2002.
- Where the sign or the width of the expected type is a key
  ([Constants and keys](#constants-and-keys)), the literal stands as a `match`
  on the key, one immediate in each copy, and has to fit each integer type the
  keys can give (LUS2015 at the first that it does not): `300` does not fit
  `FixedInteger(.Unsigned, width)`.
- Where the hypotheses in scope refute themselves no value reaches, and a
  literal that does not fit is no error: it stands as the `match` with no
  branch on a proof of `Empty` from them ([Proofs](proofs.md)). With
  `fits: 300 < power_of_two(bits(width))` in scope, `300` at
  `FixedInteger(.Unsigned, width)` checks.
- `-` right before a number where an operand starts is part of the literal. A
  negative literal is an `Integer` or a value of a signed type: at an unsigned
  type it does not fit (LUS2015), and at `Natural` it is a value of another
  type (LUS2001). There is no unary minus: the negation of `x` is `0 - x`.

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
bits. `FixedInteger` is injective ([Equal types](proofs.md#equal-types)).
`bits(width)` is the number of bits of a width, a `Natural`.

```
public external natural: function (width: Width = _, x: FixedInteger(.Unsigned, width)) -> Natural;
public external integer: function (sign: Sign = _, width: Width = _, x: FixedInteger(sign, width)) -> Integer;
```

`natural(x)` is the value of an unsigned integer, and `integer(x)` the value of
an integer of either sign. `integer_low(width)` is the lowest value of a signed
type and `integer_high(width)` one past its highest; `range_low(sign, width)`
and `range_high(sign, width)` are the same of either sign, an unsigned type
going from zero to below `power_of_two(bits(width))`. The laws:

- `integer_natural`: `Equal(integer(x), .NonNegative(natural(x)))` of an
  unsigned `x`;
- `integer_range_low` and `integer_range_high`: every integer lies between the
  two bounds of its type;
- `integer_injective`: two integers of one type with the same value are one;
- proved from those: `unsigned_value_is_below_power_of_two`,
  `NaturalLess(natural(x), power_of_two(bits(width)))`, and
  `equal_naturals_give_equal_unsigned`, `integer_injective` over `natural`.

**The operations.** Every operation on integers is an external of
`fixed_integers.lus`, one instruction each ([Compilation](compilation.md)):

| Externs | What each is |
|---|---|
| `fixed_integer_sum`, `fixed_integer_difference`, `fixed_integer_product`, `fixed_integer_quotient`, `fixed_integer_remainder` | `+`, `-`, `*`, `/`, `%`: owe what [Operators](#operators) says, and give the result with `Is` |
| `and`, `or`, `xor`, `not` | the bits of two integers combined, or of one flipped |
| `shift_left`, `shift_right` | the bits shifted by a count below the width |
| `decide_fixed_integer_less`, `decide_fixed_integer_less_or_equal`, `decide_fixed_integer_equal`, `decide_fixed_integer_not_equal` | `<`, `<=`, `==`, `!=`, each a `Decision` of `FixedIntegerLess(a, b)`, `FixedIntegerLessOrEqual(a, b)`, `Equal(a, b)` or `Not(Equal(a, b))` |
| `wrapping_sum`, `wrapping_difference`, `wrapping_product` | owe nothing; the value modulo `power_of_two` of the width |
| `checked_sum`, `checked_difference`, `checked_product`, `checked_quotient`, `checked_remainder`, `checked_shift_left`, `checked_shift_right` | decide when the program runs what the operation owes, and give a `Result` whose `.Error` carries the refutation |
| `convert`, `checked_convert`, `wrapping_convert` | the conversions (below) |
| `count_ones`, `count_leading_zeros`, `count_trailing_zeros`, `swap_bytes`, `reverse_bits` | how many ones; how many zeros above the highest one, and below the lowest one, the width where there is none; the bytes, and the bits, in the other order. A count has the type of the operand |
| `fixed_integer_minimum`, `fixed_integer_maximum` | the lesser and the greater |
| `rotate_left`, `rotate_right` | the bits turned by a count modulo the width |
| `wide_product`, `sum_with_carry`, `difference_with_borrow` | on unsigned integers, a result in two words |

Each is declared once for the eight types, with the sign and the width as keys
([Constants and keys](#constants-and-keys)) that a call finds from the type of
an operand; where both operands are literals the call writes them.
`wide_product`, `sum_with_carry` and `difference_with_borrow` have the width as
their one key:

```
public external fixed_integer_sum: function (
    sign: constant Sign = _,
    width: constant Width = _,
    a: FixedInteger(sign, width),
    b: FixedInteger(sign, width),
    fits: Fits(.Sum, a, b),
    under: Under(.Sum, a, b),
) -> (sum: FixedInteger(sign, width), same: Is(.Sum, sum, a, b));
```

What an operation owes and gives is a former of `fixed_integers.lus` that
`match`es on the sign, so at a call it is one branch: a fact about `Natural` on
an unsigned type, about `Integer` on a signed one. A binder whose branch is
`Unit` is left out ([Application](syntax.md#application)).

| Former | On an unsigned type | On a signed type |
|---|---|---|
| `Is(operation, result, a, b)` | `Equal(natural(result), natural_operation(operation, natural(a), natural(b)))` | `Equal(integer(result), integer_operation(operation, integer(a), integer(b)))` |
| `Fits(operation, a, b)` | for `.Difference`, `NaturalLessOrEqual(natural(b), natural(a))`; for any other, `NaturalLess(natural_operation(operation, natural(a), natural(b)), power_of_two(bits(width)))` | `IntegerLessOrEqual(integer_low(width), integer_operation(operation, integer(a), integer(b)))` |
| `Under(operation, a, b)` | `Unit` | `IntegerLess(integer_operation(operation, integer(a), integer(b)), integer_high(width))` |
| `Misses(operation, a, b)` | `Not(Fits(operation, a, b))` | a function from `Fits(operation, a, b)` to `Not(Under(operation, a, b))` |
| `FixedIntegerLess(a, b)` | `NaturalLess(natural(a), natural(b))` | `IntegerLess(integer(a), integer(b))` |
| `FixedIntegerLessOrEqual(a, b)` | `NaturalLessOrEqual(natural(a), natural(b))` | `IntegerLessOrEqual(integer(a), integer(b))` |
| `NotZero(b)` | `Not(Equal(natural(b), 0))` | `Not(Equal(integer(b), 0))` |
| `Divides(a, b)` | `Unit` | a function from `Equal(integer(a), integer_low(width))` to `Not(Equal(integer(b), -1))` |
| `DivisionMisses(a, b)` | `Equal(natural(b), 0)` | a function from `Not(Equal(integer(b), 0))` to `Equal(integer(a), integer_low(width))` and `Equal(integer(b), -1)` |
| `Counts(b)` | `Unit` | `IntegerLessOrEqual(0, integer(b))` |
| `Shifts(b)` | `NaturalLess(natural(b), bits(width))` | `IntegerLess(integer(b), .NonNegative(bits(width)))` |
| `ShiftMisses(b)` | `Not(Shifts(b))` | a function from `Counts(b)` to `Not(Shifts(b))` |
| `ShiftedRight(result, a, b)` | `Equal(natural(result), natural_total_quotient(natural(a), power_of_two(shift(b))))` | `Equal(integer(result), floored_quotient(integer(a), power_of_two(shift(b))))` |
| `Complement(result, a)` | `Equal(natural(result), truncated_difference(truncated_difference(power_of_two(bits(width)), 1), natural(a)))` | `Equal(integer(result), integer_difference(-1, integer(a)))` |
| `Minimum(result, a, b)` | `Equal(natural(result), natural_minimum(natural(a), natural(b)))` | `Equal(integer(result), integer_minimum(integer(a), integer(b)))` |
| `Maximum(result, a, b)` | `Equal(natural(result), natural_maximum(natural(a), natural(b)))` | `Equal(integer(result), integer_maximum(integer(a), integer(b)))` |

- `Arithmetic` is `.Sum`, `.Difference`, `.Product`, `.Quotient` and
  `.Remainder`. `natural_operation(operation, a, b)` is `natural_sum`,
  `truncated_difference`, `natural_product`, `natural_total_quotient` or
  `natural_total_remainder` of two `Natural`, and `integer_operation` the same
  of two `Integer`.
- `shift(b)` is the count of a shift: `natural(b)`, and `magnitude(integer(b))`
  on a signed type.
- `pattern(x)` is the bits of an integer as a number below `power_of_two` of its
  width: `natural(x)`, and `modulo(integer(x), power_of_two(bits(width)))` on a
  signed type. The operations on bits, `shift_left` and the wrapping forms give
  an equation over it: `and` gives `Equal(pattern(result), bitwise(.And,
  bits(width), pattern(a), pattern(b)))`.

The operations called by name owe nothing, except the carry of
`sum_with_carry` and the borrow of `difference_with_borrow`, which owe
`NaturalLessOrEqual(natural(carry), 1)`. With `w` for `bits(width)`, each gives
its result with:

| Extern | Its equation |
|---|---|
| `not(a)` | `Complement(result, a)` |
| `count_ones(a)` | `Equal(integer(count), .NonNegative(ones(w, pattern(a))))` |
| `count_leading_zeros(a)` | `Equal(integer(count), .NonNegative(leading_zeros(w, pattern(a))))` |
| `count_trailing_zeros(a)` | `Equal(integer(count), .NonNegative(trailing_zeros(w, pattern(a))))` |
| `swap_bytes(a)` | `Equal(pattern(result), reverse_digits(8, natural_total_quotient(w, 8), pattern(a)))` |
| `reverse_bits(a)` | `Equal(pattern(result), reverse_digits(1, w, pattern(a)))` |
| `fixed_integer_minimum(a, b)`, `fixed_integer_maximum(a, b)` | `Minimum(result, a, b)`, `Maximum(result, a, b)` |
| `rotate_left(a, b)` | `Equal(pattern(result), rotation(w, natural_total_remainder(pattern(b), w), pattern(a)))` |
| `rotate_right(a, b)` | `Equal(pattern(result), rotation(w, truncated_difference(w, natural_total_remainder(pattern(b), w)), pattern(a)))` |
| `wide_product(a, b)` | `(low, high)` and `Equal(natural_sum(natural(low), natural_product(natural(high), power_of_two(w))), natural_product(natural(a), natural(b)))` |
| `sum_with_carry(a, b, carry)` | `(sum, carry_out)` and `Equal(natural_sum(natural(sum), natural_product(natural(carry_out), power_of_two(w))), natural_sum(natural_sum(natural(a), natural(b)), natural(carry)))` |
| `difference_with_borrow(a, b, borrow)` | `(difference, borrow_out)` and `Equal(natural_sum(natural(difference), natural_sum(natural(b), natural(borrow))), natural_sum(natural(a), natural_product(natural(borrow_out), power_of_two(w))))` |

**Conversions.** No value of one integer type stands where another is
expected. Three externals go from any integer type to any other:

```
public external convert: function (
    from_sign: constant Sign = _,
    from_width: constant Width = _,
    sign: constant Sign = _,
    width: constant Width = _,
    x: FixedInteger(from_sign, from_width),
    fits: range_low(sign, width) <= x = _,
    under: x < range_high(sign, width) = _,
) -> (to: FixedInteger(sign, width), same: integer(to) == integer(x));

public external checked_convert: function (
    from_sign: constant Sign = _,
    from_width: constant Width = _,
    sign: constant Sign,
    width: constant Width,
    x: FixedInteger(from_sign, from_width),
) -> Option((to: FixedInteger(sign, width), same: integer(to) == integer(x)));

public external wrapping_convert: function (
    from_sign: constant Sign = _,
    from_width: constant Width = _,
    sign: constant Sign,
    width: constant Width,
    x: FixedInteger(from_sign, from_width),
) -> (to: FixedInteger(sign, width), same: pattern(to) == modulo(x, power_of_two(bits(width))));
```

`convert` finds the target from the expected type or is written it, keeps the
value, and owes that it fits, holes of
[Decided arithmetic](proofs.md#decided-arithmetic). `checked_convert` gives
`.None` where it does not fit. `wrapping_convert` cuts the bits to the target
width or extends them by the sign of the source.

**Floats.** A literal with a point and a digit on each side of it, or with an
exponent (`e` or `E` and a decimal number with a sign or none), is a float
literal: `1.5`, `-0.25`, `6.02e23`. Where a float is expected, a literal with
no point and no exponent is the float of the same number. The type is `f32` or
`f64` by the expected type, or `Float(precision)` with the precision a key,
one literal for each value of the key. The value is the float nearest the
decimal number, a tie to the even last digit, an infinity past the largest
finite float (IEEE 754): `0.1` is the `f64` of bits `4591870180066957722`, and
`-0.0` has the sign bit set. It stands as `from_bits(precision = p, bits =
n).x` of those bits, a value form, so the kernel reads nothing of the decimal.
A number right after a `.` is never a fraction: `pair.0.1` is a path.

**Parts and rationals.** A number takes the type expected of it, as
everywhere: where a `Part` is expected, `3` is the part 3, and a number
not above zero is LUS2039; where a `Rational` is expected, `-3` is the
rational -3. There is no literal of a fraction: `3/4` where a part is
expected is `3 / 4` of two parts, and `-3/4` where a rational is expected
`-3 / 4` of two rationals, by the exact quotient (**Parts and rationals**
in [Operators](#operators)), so either stands in a type ([Cells and
paths](memory.md)). The operators group as usual: `p * 1/2` is `(p * 1) /
2`, which is `p/2`. A `Natural / Natural` is the quotient of the naturals,
rounded down, and never a part: a part or a rational is made of numbers that
are variables by its conversion, `part(n) / part(m)`, where `part` owes `n >
0`, or `rational(a) / rational(b)`. A `Natural` where a `Part` is expected,
or a number of the integers where a `Rational` is, is a type error that names
the conversion.

**Strings.** A string literal is a `Pointer(Text)`: the address of its bytes,
ending in a zero byte, in read-only static data. In an erased position it is
those bytes, a `Text`. `Frozen(literal, bytes)` holds of it
([The search for tokens](tokens.md#the-search-for-tokens)).

**Lists and arrays.** `[a, b, c]` is a literal of `List(T)`, of `Array(T, 3)`,
or of a `Vector` ([Cells and paths](memory.md)), by the expected type; `[]` is
the empty one. `[e; n]` is `replicate(n, e)`; `e` is of class `free`, or
`.Uninitialized`, and one of class `linear` is used `n` times (LUS4001). The
checker keeps `replicate(n, e)` with a closed `n`, and `update` at a closed
index over it, as calls: a `match` unfolds one copy at a time, and `length`,
`content_at` at a closed index and the equality of two repeats are each one
step. So `[0; 100000]` costs the checker what `[0; 4]` does.

**`.Uninitialized`** is the content of an empty cell, a constructor of
`Content(T)` ([Cells and paths](memory.md)). It is written in types, in
`[.Uninitialized; n]` and for a field of a constructor written into a cell,
never as a value: a value is never half built (LUS2024).

**`Natural`.** `Natural` is declared in the prelude with `Zero` and
`Successor`, and closed values are kept in binary: `3` is
`.Successor(.Successor(.Successor(.Zero)))`. Its functions are definitions of
the prelude:

| | |
|---|---|
| `natural_sum(a, b)`, `natural_product(a, b)` | the sum and the product |
| `truncated_difference(a, b)` | the difference, `0` where `b` is above `a` |
| `half(n)` | `n / 2`, rounded down |
| `power_of_two(w)` | 2 to the power `w` |
| `natural_total_quotient(a, b)`, `natural_total_remainder(a, b)` | the quotient rounded down, and the remainder; by `0`, `0` and `a` |
| `bitwise(operation, w, a, b)` | `.And`, `.Or` or `.Xor`, a `Bitwise`, on the low `w` bits of `a` and `b` |
| `natural_minimum(a, b)`, `natural_maximum(a, b)` | `truncated_difference(a, truncated_difference(a, b))` and `natural_sum(b, truncated_difference(a, b))` |
| `ones(w, n)` | how many of the low `w` bits of `n` are ones |
| `leading_zeros(w, n)`, `trailing_zeros(w, n)` | of `n` below `power_of_two(w)`, the zeros above its highest one, and below its lowest one; `w` where `n` is zero |
| `reverse_digits(d, k, n)` | the low `k` digits of `n` in base `power_of_two(d)`, in the other order |
| `rotation(w, s, n)` | `n` below `power_of_two(w)` turned left by `s`, at most `w` |
| `NaturalLessOrEqual(m, n)`, `NaturalLess(m, n)` | the orders |

On closed values these compute in binary, each in one step:
`NaturalLess(4095, 4096)` is `Unit` at once. Where both sides of an order carry
a closed offset, a tower of `.Successor` or a closed first argument of
`natural_sum`, the steps that peel it are taken in one: `k + x <= j + y` is
`x <= (j - k) + y` where `j >= k`, and `(k - j) + x <= y` otherwise. These are
rules of reduction: a call of an order stays the call until it is computed, so
[Decided arithmetic](proofs.md#decided-arithmetic) and the bounds of a `depth`
read it by its head.

`ones`, `leading_zeros`, `trailing_zeros` and `reverse_digits` are stuck on an
`n` that is not closed, atoms of
[Decided arithmetic](proofs.md#decided-arithmetic); the lemmas
`ones_are_at_most_width`, `leading_zeros_are_below_width` and
`trailing_zeros_are_below_width` bound them. `rotation` takes nothing apart, so
[Decided arithmetic](proofs.md#decided-arithmetic) reads it through its body.

**`Integer`.** `Integer`, in the prelude, has two constructors,
`.NonNegative(value)` with `value: Natural`, and `.Negative(predecessor)`, the
number `-(predecessor + 1)`, so every integer has one spelling: `-1` is
`.Negative(0)`. Closed values are kept in binary. Its functions:

| | |
|---|---|
| `signed_difference(a, b)` | `a - b` of two `Natural` |
| `integer_negation(x)`, `magnitude(x)` | the negation, and the distance from zero, a `Natural` |
| `integer_sum(x, y)`, `integer_difference(x, y)`, `integer_product(x, y)` | the sum, the difference, the product |
| `integer_total_quotient(x, y)`, `integer_total_remainder(x, y)` | the quotient rounded towards zero, and the remainder with the sign of `x`, as the machine divides |
| `floored_quotient(x, m)`, `modulo(x, m)` | with `m: Natural`, the quotient rounded down, and the remainder, a `Natural`: `-1` and `m` give `-1` and `m - 1` |
| `integer_minimum(x, y)`, `integer_maximum(x, y)` | the lesser and the greater |
| `IntegerLessOrEqual(x, y)`, `IntegerLess(x, y)` | the orders, of class `ghost` |

**What the checker treats specially** is the definitions of `prelude.lus`,
`fixed_integers.lus` and `memory.lus` themselves: `Natural`, `natural_sum`,
`truncated_difference`, `half`, `power_of_two`, `natural_product`,
`natural_total_quotient`, `natural_total_remainder`, `Integer` with its
functions and orders, `natural`, `integer`, `Equal`, `NaturalLessOrEqual`,
`NaturalLess`, `Not`, `List`, `length`, `replicate`, `update`, `contents`,
`content_at`, `Accessible`, `every_natural_is_accessible`, `Full`, `Part` with
its functions and orders, `size`, `align`, and the externals of
`fixed_integers.lus` that compute. A local definition with one of those names
is just another function. On a literal, `natural` and `integer` reduce to the
same literal, so `natural(1)` and `.Successor(.Zero)` are definitionally equal.

## Operators

The operators are `+`, `-`, `*`, `/` and `%`, and the comparisons `<`, `<=`,
`>`, `>=`, `==` and `!=`. The table is fixed: no user type can use them, so an
operator is never a hidden call. How they bind is [Grammar](syntax.md#grammar).
The expected type says which operation an operator is, and its position whether
it runs:

- Where a sort is expected, a comparison is its proposition (**Propositions**,
  below). Anywhere else it decides it: its value is a `Decision`.
- Where a `Natural` or an `Integer` is expected, or nothing is and an operand
  is a `Natural`, an `Integer` or a constructor of one, an operator of
  arithmetic is the function of that number (**Numbers**, below).
- Anywhere else it is the machine's, on the eight integer types and the two
  float types, and `==` and `!=` on two addresses: sugar for an external of
  `fixed_integers.lus`, `floats.lus` or `memory.lus`, one instruction
  ([Compilation](compilation.md)), erased in an erased position.

**Integers.** An operator of the machine takes two operands of one integer
type; the keys of its external come from that type, and an arithmetic result
has it. An operand with no type of its own, a literal or a `match` or block
whose value is one, takes the type of the other, and the type expected of an
arithmetic operator reaches its operands. A comparison says nothing of its
operands: two literals there are LUS2002. Two operands of two types are a type
error; one is converted by name ([Literals](#literals)).

What each owes is a hole, decided by
[Decided arithmetic](proofs.md#decided-arithmetic), stated with the formers of
[Literals](#literals):

| Operator | Extern | Owes |
|---|---|---|
| `a + b`, `a - b`, `a * b` | `fixed_integer_sum`, `fixed_integer_difference`, `fixed_integer_product` | that the result fits: `Fits` and `Under` of the operation. A product of two variables is one atom of [Decided arithmetic](proofs.md#decided-arithmetic), so it needs a fact in scope that bounds it |
| `a / b`, `a % b` | `fixed_integer_quotient`, `fixed_integer_remainder` | `NotZero(b)`, and on a signed type `Divides(a, b)`: not the lowest value divided by `-1` |
| `a < b`, `a <= b` | `decide_fixed_integer_less`, `decide_fixed_integer_less_or_equal` | nothing |
| `a > b`, `a >= b` | the same, of `b` and `a` | nothing |
| `a == b`, `a != b` | `decide_fixed_integer_equal`, `decide_fixed_integer_not_equal` | nothing |

Operands run left to right, so `f() > g()` runs `f` first. `+` does not wrap
and does not trap: it compiles only where the sum is proved to fit, and the
error is the counterexample; otherwise the program calls a checked or a
wrapping form by name ([Literals](#literals)). The arithmetic operators leave
`Is` of [Literals](#literals); on a signed type `/` and `%` compute
`integer_total_quotient` and `integer_total_remainder`.

No operator stands for an operation of bits: `and`, `or`, `xor`, `not`,
`shift_left` and `shift_right` are called by name,
`and(a = x, b = mask).result`, find their keys as an operator does, and give
`(result, same)` with the equation of [Literals](#literals). A shift owes
`Shifts(b)`, and on a signed type `Counts(b)`; `shift_right` gives
`ShiftedRight`. An equation over `pattern` is an atom of
[Decided arithmetic](proofs.md#decided-arithmetic): what a program needs of it
is a lemma.

**Floats.** On two operands of one float type, `+`, `-`, `*` and `/` are
`float_sum`, `float_difference`, `float_product` and `float_quotient` of
`floats.lus`, and `<`, `<=`, `==` and `!=` are `decide_before`,
`decide_before_or_same`, `decide_same` and `decide_not_same` (`>` and `>=` swap
the operands). The precision is found as a width is, and a float literal takes
the type of the other operand. None owes anything: each rounds and is always
defined ([Cells and paths](memory.md)), and an arithmetic operator leaves its
`Gives` fact. A comparison with a NaN is `.No`, and `!=` is `.Yes` there. `%`
on a float is a type error. `a * b + c` is two roundings; `fused_multiply_add`
and `square_root` are called by name.

**Addresses.** `a == b` on two `Pointer(T)` is `decide_address_equal` of
`memory.lus`, of `Equal(address(at = a), address(at = b))`, never of
`Equal(a, b)`: two addresses of two allocations are never equal
([Cells and paths](memory.md)). Two live cells with accesses in scope at parts
that sum above 1 are apart
([The search for tokens](tokens.md#the-search-for-tokens)), so there equal
numbers say the cells are one. `a != b` is `decide_address_not_equal`. No other
operator takes an address.

**Propositions.** Where a sort is expected, a comparison is a proposition and
nothing of it runs. Where the table of instances gives the operands an `Order`
([Traits and instances](tokens.md#traits-and-instances)), `a < b` is
`Less(a, b)` and `a <= b` is `LessOrEqual(a, b)` at that instance, elaborated
to the definition the instance holds at that number; `>` and `>=` swap the
operands. `a == b` is `Equal(a, b)` and `a != b` is `Not(Equal(a, b))`:

| Operands | `a < b` | `a <= b` | `a == b` |
|---|---|---|---|
| two integers of one type | `FixedIntegerLess(a, b)` | `FixedIntegerLessOrEqual(a, b)` | `Equal(a, b)` |
| two floats of one type | `Before(a, b)` | `BeforeOrSame(a, b)` | `Same(a, b)` |
| two `Natural` | `NaturalLess(a, b)` | `NaturalLessOrEqual(a, b)` | `Equal(a, b)` |
| two `Integer` | `IntegerLess(a, b)` | `IntegerLessOrEqual(a, b)` | `Equal(a, b)` |
| two parts | `PartLess(a, b)` | `PartLessOrEqual(a, b)` | `Equal(a, b)` |
| two addresses | none | none | `Equal(address(at = a), address(at = b))` |
| two values of any other type | none | none | `Equal(a, b)` |

The row of floats is IEEE 754: `0.0 == -0.0` holds where `Equal(0.0, -0.0)`
does not. At an integer type the propositions are those of the numbers
([Literals](#literals)), and `Equal(a, b)` computes to the equality of the two
numbers ([Conversion and equality](theory.md#conversion-and-equality)). An
order of a type that has none is LUS2001. The operand with a type of its own is
read first, and the other is checked against it.

**Propositions over numbers.** A proposition is over numbers where an operand
is a `Natural`, an `Integer` or an operator of arithmetic, or where the two
operands are words of two integer types. The operands then meet in `Integer`
where one is an `Integer`, a word of a signed type or of a sign not known, or
a number below zero, and in `Natural` otherwise; an operator of arithmetic
is each of its leaves here, so `x * y == y * x` of two `Integer` meets in
`Integer`. A word is read by `natural` or `integer`, a
`Natural` beside an `Integer` by `.NonNegative`. With `count: u64` and `n:
Natural`, `count + 1 <= n` is `NaturalLessOrEqual(natural_sum(natural(count),
1), n)`. Two words of one type are compared as that type. A signed word where a
`Natural` is declared is a type error. `Part` meets no other number, and a
float is never read as a number.

Where nothing runs, arguments that meet in one binder whose type is still open
meet by the same rule, whichever comes first: the binder is solved from all of
them. In code that runs, two types stay a type error. In a proposition, an
operator of arithmetic whose leaves are all literals is a number at once:
`40 * 40 == 1600` is `Equal(natural_product(40, 40), 1600)`.

**Deciding a proposition.** `decide(P)` reads `P` where a sort is expected,
reads its head before each step of computing it, and calls the first row that
matches:

| Proposition | Call |
|---|---|
| `Equal(address(at = a), address(at = b))` of two `Pointer(T)` | `decide_address_equal` of `memory.lus` |
| `Not(Equal(address(at = a), address(at = b)))` | `decide_address_not_equal` of `memory.lus` |
| `FixedIntegerLess(a, b)`, `FixedIntegerLessOrEqual(a, b)` of two integers of one type | `decide_fixed_integer_less`, `decide_fixed_integer_less_or_equal` |
| `Equal(a, b)` of two integers of one type | `decide_fixed_integer_equal` |
| `Not(Equal(a, b))` of two integers of one type | `decide_fixed_integer_not_equal` |
| `Before(a, b)`, `BeforeOrSame(a, b)`, `Same(a, b)` of two floats of one type | `decide_before`, `decide_before_or_same`, `decide_same` |
| `Not(Same(a, b))` of two floats of one type | `decide_not_same` |
| `NaturalLess(a, b)`, `NaturalLessOrEqual(a, b)`, `Equal(a, b)` of two `Natural` | `decide_natural_less`, `decide_natural_less_or_equal`, `decide_natural_equal` of the prelude |
| `IntegerLess(a, b)`, `IntegerLessOrEqual(a, b)`, `Equal(a, b)` of two `Integer` | `decide_integer_less`, `decide_integer_less_or_equal`, `decide_integer_equal` of the prelude |
| `PartLess(a, b)`, `PartLessOrEqual(a, b)`, `Equal(a, b)` of two parts | `decide_part_less`, `decide_part_less_or_equal`, `decide_part_equal` of `memory.lus` |
| `Not(Q)` of any other `Q` of this table | `decide_not` of the prelude on the decision of `Q` |

Each entry is `function (a: T, b: T) -> Decision(…)`: an `external` of one
instruction at the machine's numbers and addresses, a ghost function by
recursion at `Natural`, `Integer` and `Part`. The value is the call, of type
`Decision(P)` with `P` as written. A proposition that reaches no entry is
LUS2001. A definition named `decide` in scope is called as it is.

For every `Q` of the table, the checker and the kernel read `Not(Not(Q))` in
scope as `Q`, so the `.No` of `a != b` and of `decide(Not(Q))` keeps its fact:
over the numbers [Decided arithmetic](proofs.md#decided-arithmetic) reads it
so, and elsewhere `decided_is_double_negation(d, twice, P = Q)` of the prelude
decides the hole, `d` the call of the row of `Q`. Conversion does not take
`Not(Not(Q))` for `Q`.

**Parts and rationals.** Where a `Part` is expected, or nothing is and an
operand is a part, `+`, `*` and `/` are `part_sum`, `part_product` and
`part_quotient` of `memory.lus`, and `<` and `<=` are `PartLess` and
`PartLessOrEqual`; a part has no `-` and no `%`. `/` is the exact quotient
of two positive rationals: it is total and owes nothing. Where a `Rational`
is expected, or an operand is one, `+`, `-`, `*` and `/` are
`rational_sum`, `rational_difference`, `rational_product` and
`rational_divided` of `rationals.lus`, and the orders `RationalLess` and
`RationalLessOrEqual`; `/` is exact and owes a divisor that is not zero. At
`Natural`, `Integer` and the integer types `/` stays the quotient of
integers, so the `/` that runs and the `/` of a proof are one.

**Numbers.** Where a `Natural` or an `Integer` is expected, the arithmetic
operators are `natural_sum`, `natural_difference`, `natural_product`,
`natural_quotient`, `natural_remainder`, or `integer_sum`,
`integer_difference`, `integer_product`, `integer_quotient`,
`integer_remainder`, of the prelude. They are erased: no value of `Natural` or
`Integer` is in the program. `-` on `Natural` owes `b <= a`, kept in the term
`natural_difference(a, b, fits)`, and `/` and `%` owe a divisor that is not
zero; nothing else is owed. Each computes as its total function,
`truncated_difference`, `natural_total_quotient`, `natural_total_remainder`,
`integer_total_quotient` or `integer_total_remainder`, which a program calls
by name where it means the total one.

A word where a `Natural` is expected is read by `natural`, and where an
`Integer` is by `integer`, wherever it stands: an operand, an argument, the
length of an `Array`, the count of `[v; n]`. With `capacity: u64`,
`Pointer(Array(T, capacity))` is `Pointer(Array(T, natural(capacity)))`. A
signed word where a `Natural` is expected is LUS2001.

**A name standing unapplied.** Where a function is expected, a name of a
function stands without its arguments: it is the lambda over the binders of the
expected type that calls it with every argument, its implicit binders found and
a binder of a trait of the table filled, so `Sorted(Less, items)` checks. Where
the table fills the instance at a number, the name is the definition it holds
there: `Accessible(Less, m)` with `m: Natural` is `Accessible(NaturalLess, m)`.
A proposition among the binders that nothing fills is LUS2001: `sum` at `u64`
owes `Fits` and `Under`, and is no function of two `u64`.

**The equation of an operator.** A tuple pattern on an operator of arithmetic
names its result and its equation: `(sum = s, same = e) = a + b;`. The result
is named `sum`, `difference`, `product`, `quotient` or `remainder`.
`minimum(a, b)` and `maximum(a, b)` of two integers of one type are
`fixed_integer_minimum` and `fixed_integer_maximum`, one instruction, with
`(minimum, same)` and `(maximum, same)`.

**Hoisting.** An operator, and a call that is no term
([Blocks](syntax.md#blocks)), inside an expression is bound, left to right, in
front of the statement it stands in, to a fresh name; its equation is a
hypothesis of every later hole, and a program names it only by a tuple pattern.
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

An operator of the machine in a position that runs, where no statement
stands to bind it in front, is LUS2016. In what the checker computes, the top
level among it ([Constants and keys](#constants-and-keys)), nothing runs: the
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

A `loop` is a function called where it is written, and every call of it in
code that runs is a jump. Its name is required, and is in scope in its body
only: `search()` is the next turn, and `search.break(value)` leaves the loop
with `value`, from any depth inside it. `self` names the innermost `function`,
never a loop ([Definitions](syntax.md#definitions)).

- **Written variables.** What changes from turn to turn is held in locals of
  the scope, bound before the loop. The body writes them with `mutable`
  ([Blocks](syntax.md#blocks)), not through an address, at any depth, inner
  loops included: these are the loop's **written variables**, and no list
  declares them. At the head of a turn each holds what the turn before left.
  They form a telescope in the order of their bindings: the type of each is its
  type at the entry, and a type that names another written variable reads its
  current value. At every call and every exit a written variable has that type
  (LUS2001 at the first that does not fit). One bound to a literal with no type
  takes its type as a literal does, from its uses in the body too
  ([Literals](#literals)).
- **A local with an address** that the body writes keeps its cell, made where
  it was bound ([Cells and paths](memory.md)). Its access is a token the loop
  carries (below): where its content at the entry is `.Initialized` of its
  value, the value follows the local, and the content is `.Initialized` of its
  current value at every call and every exit.
- **Invariants.** The list after the name holds the invariants: binders that do
  not run, facts, erased values and tokens, stated over the current values of
  the written variables. Each is held at the class of its type
  ([Classes](theory.md#classes)), and the list is a telescope. At the entry and
  at every call, an invariant left out is found as a binder with `= _` is
  ([Application](syntax.md#application)), a token by the search
  ([The search for tokens](tokens.md#the-search-for-tokens)), and a default
  `= e` is that of a parameter. A call may write one by name:
  `search(upper_ok = proof)`. In the body each is a local of its name. An
  invariant that runs is LUS2022: it would be a hidden argument, where a value
  that runs is a written variable. With no invariant the parentheses are left
  out.
- **Calls.** `name()` jumps to the top of the body, with the written variables
  as they are and the invariants found or written. `name.break(e)` leaves the
  loop with the value `e`, and `name.break()` leaves a loop that gives none
  (LUS2012 and LUS2027 where these do not fit). Each ends its path: it is the
  last expression, or the last statement, of its block. A block or a branch
  that ends in one agrees with any type, as a `match` with no branch does
  ([`match`](syntax.md#match)); a value used once in scope there goes to the
  turn or the exit it jumps to (LUS4001).
- **Where a call stands.** A path from the body down to a call goes only
  through blocks, branches and the bodies of inner loops. A `match`, block or
  loop that holds a call and is no end of the body is the whole value of a
  statement, `less = match n { ... };` or `match n { ... };`, and the code
  after it is a local function its ends call (The translation, below). One
  inside an expression, as an argument or an operand, is LUS5006: it would
  run before the parts of the expression written before it, so it is named
  as a local first, which says where it runs. A call anywhere else in code
  that runs, as an argument, inside a lambda or under `constant`, is
  LUS5002: it would read as a call that comes back, and it would not. A loop's name is no value, and `break` is its only field
  (LUS2011).
- **Jumps.** Maurer et al. compile a local function as a join point, a label
  and no closure, when every call of it is saturated and stands in a tail
  context of its scope, with no lambda in between: such a call leaves nothing
  on the stack. The translation (below) makes the code after each `match`,
  block and loop on the path to a call a local function called at its ends, so
  the paths above are tail contexts, and every call of a loop in code that
  runs is a jump.
- **Where nothing runs**, in an erased or a tracked function or an erased
  position, `name()` may also stand where any call may. It then comes back: it
  is a run of the loop from the current values, which gives the value of the
  loop, and after it the written variables hold what that run left, as after
  the loop. It ends by the measure as any call does. `name.break(...)` ends its
  path there too.
- **Exits.** A path of the body that ends in no call of a loop leaves the
  innermost loop, with the value at its end or with none; `name.break` leaves
  the loop it names. A binding with exits ([Blocks](syntax.md#blocks)) leaves
  early. The value has the expected type, the same at every exit; with none it
  is an unknown made outside the loop ([`match`](syntax.md#match)). Where no
  value is expected the loop is a statement. A loop with no exit has any type
  and agrees with any tokens, as a `match` with no branch does. An exit whose
  value holds an `Exited` gives nothing beside it ([`match`](syntax.md#match)).
- **After the loop** each written variable holds the value it had at the exit
  taken, at its type read over those values, and the type of the value may name
  them. What else is known is what the value of the exit says: an invariant
  need not hold at an exit, and what the body learned stays in it.
- **Tokens.** The body reads the locals around it as they are, a loop being
  no value that holds them. A value used once from outside that the body uses
  and does not write enters the loop, which **carries** it. At every call, and at every
  exit that does not take it, it is in scope at its carried type (below), read
  over the current values of the written variables, and after the loop it has
  that type with its opened parts as at the exit taken. So the body takes it
  only on a path that leaves (LUS4001 otherwise). A token of an invariant
  leaves at an exit in the value, or as a token of the scope after the loop
  with the type the first exit gives it, as a token leaves a `match`
  ([`match`](syntax.md#match)). Where the value takes a token as a `tracked`
  field, or several where it is split by part
  ([The search for tokens](tokens.md#the-search-for-tokens)), every exit takes
  the same ones. The tokens a loop takes come back after it with no name, as
  what a call gives back.
- **The `Effects`** of a body that does an effect is a token the body changes,
  and the one whose carried type is not found by opening parts. Where the
  list does not state it, its invariant is `Effects(append(did, t))`, with `t`
  its trace at the entry and `did`, what the turns did, an erased invariant
  with no name ([The trace](library.md#the-trace)). Opening parts would take
  `Effects(t)` and `Effects(.Prepend(e, t))` to `Effects(_)` and lose `t`,
  which every function with effects asks at its end: `append(did, t)` is in
  neither type, and two turns give one `append` only by
  `append_is_associative`, a lemma.
- **Locals of the body** are new at every turn; the cell of one with an address
  ends at the `}` of its block, before a jump leaves the block
  ([Cells and paths](memory.md)).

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

**The carried type** of a token is its type at the entry where that fits
every call and every exit. Where one of them leaves the token with another
type, the checker **opens** the parts that differ and checks the body again,
in rounds. An opened part is an erased invariant with no name, of the type of
its place. So the carried type holds at the entry and at every call and exit
by construction.

- **Parts.** The two types are compared from the top, each before any
  definition in it is unfolded. A part that is the same, by conversion and,
  for an address, a `Natural`, an `Integer` or a `Part`, by
  [Decided equality](proofs.md#decided-equality), is kept. Where both have one
  head, a type former, a constructor, a definition applied or a stuck `match`,
  their arguments are compared in turn. Any other part is opened. A part under
  a binder, in a lambda, a function type or a branch, is compared whole. The
  type former of the token is never opened.
- **Well formed.** A part whose type names an opened part is opened with it.
- **Shared.** Opened parts that hold one value at the entry and one value at
  each call and exit are one invariant, so indices that change together, in
  one token or in several, stay together.
- **Following.** An opened part whose value at the entry is that of a written
  variable of its type, or `natural` of an unsigned one, follows the first such
  variable in the order of their bindings, as a type that names the variable
  does. Where a call gives it another value it follows the next, and with none
  left it is a value with no name.
- **Which token.** At each call and exit, the carried type with its opened
  parts open is a request
  ([The search for tokens](tokens.md#the-search-for-tokens)). Where no token
  answers it, the token that comes back is the one of its type former that
  keeps the most of it: each part that another token of that former has the
  same as the request, it has the same too. With none of that former the body
  took it (LUS4001); where no one keeps the most, it is LUS4023.
- **Rounds.** Each round checks the whole body against one carried type of
  each token, then opens at once every part that some call or exit opens, so
  the order in which calls are met changes nothing. The rounds end when none
  opens a part. What the checker says of the body is what it finds in the last
  round.

**What it costs.** A round opens a part, splits a shared one, or drops a
variable a part followed. So a loop has at most `1 + N·(V + 2)` rounds, with
`N` the parts of the types of its tokens at the entry and `V` its written
variables; a token that changes by a step each turn takes two rounds. A round
checks the body once and compares each call and exit with the carried types,
in time linear in `N`; the carried types take space linear in `N`. An inner
loop keeps what it opened from one round of the loop around it to the next, so
a body is checked at most once more than the rounds, of its loop and of the
loops around it, that open something.

```
counted: u64 = 0;                   // a `Tally(0, .Nil)` is in scope
loop tally {
    .Yes = counted < limit else { .No { } };
    note(item = counted);           // `Tally(c, items)` becomes `Tally(c + 1, .Prepend(counted, items))`
    mutable counted = counted + 1;
    tally()                         // carried as `Tally(natural(counted), _)`
}
```

`Tally` is a token of the program's own module. The first round finds
`Tally(1, .Prepend(counted, .Nil))` at the call, so both parts open. The
count was `0` at the entry, as `counted` was, so it follows `counted`. The
second round checks the body with `Tally(natural(counted), items)`, `items`
with no name, and the call fits.

**What is written.** The rounds keep, of the type at the entry, what no call
changes and what follows a written variable, and open the rest. A relation
that the entry does not show is written as an invariant: in `fill` below the
content is `[.Uninitialized; n]` at the entry and a prefix of `i` cells filled
at every call, which the rounds open to a value with no name. Where an opened
part is too little for the body or for what follows the loop, the error stands
where more is asked, a read of a cell not full or a result that asks a
content, with a note at the call that opened it. Its fix states the invariant.

A buffer filled by a loop has its access as an invariant:

```lus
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
                full = filled_prefix_without_spare_is_full(value, i, _, _, n = n, spare = truncated_difference(n, i));
                (access)
            }
        };
        mutable buffer[i] = value;
        next = i + 1;
        step = writing_next_cell_grows_filled_prefix(value, next, _, _, k = i, spare = truncated_difference(n, i), rest = truncated_difference(n, next));
        mutable i = next;
        cells()                        // `access` is found, with the content `step` names
    }
};
```

**How it ends.** A `loop` marked `unbounded` owes nothing. A `loop`, or a
`function` written in a body that calls itself, is accepted by the first that
holds:

1. **Structural.** A list of the parameters of a function, or of the written
   variables of a loop, by which every call is smaller
   ([Termination](syntax.md#termination)): for a loop, a piece of what it held
   at the head of the turn. `fuel.below(p)` is a piece of
   `fuel: Accessible(less, x)`.
2. **Inferred measure.** The first of these that goes down at every call:
   `truncated_difference(natural(b), natural(a))` for each test `a < b` with a
   side that leaves; `natural(x)` for each written variable or parameter of an
   unsigned type; `x` for each `Natural` one; `length(x)` for each `List` one;
   `nodes(x)` for each one of another inductive type, the number of its
   constructors. Else an order of them, the first counting most, where at each
   call one goes down and each before it stays the same by computation. Which
   one is found changes nothing. A candidate that a limit of the checker kept
   undecided is not ruled out: where none goes down and one stopped at a limit,
   the error is its LUS9002.
3. **Error.** LUS5005, "cannot prove that it ends": what was tried, the
   counterexample of the best candidate, and the two ways out, a written
   `fuel` or `unbounded`.

A definition of the top level, alone or in a cycle of forward declarations,
has no inferred measure: it goes down by a list or is LUS5001
([Termination](syntax.md#termination)). Whether a body needs a fuel is known
once the body is read, and the checker reads it once; the fuel of a loop or
of a function in a body is a binder of its join point from the start, whose
measure is chosen at the end, where a definition of the top level would have
to be written as such a join point whether it needs one or not. A recursion
that only a measure shows is written as a `loop`, or as a function in the body
that calls itself, or with a written `fuel`.

A loop's measure goes down from the head of its turn to each call of it. A call
from inside an inner loop that writes a variable knows of it what that loop's
invariants state: a `ghost` copy bound before the inner loop names the value at
the head of the outer turn.

A written fuel is a written variable bound to
`every_natural_is_accessible(n = measure)`, which every turn writes before it
calls:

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
The loop may still leave, and the definition around it may not end
([Termination](syntax.md#termination)).

**The translation.** A `loop name (p1: P1, ..., pk: Pk) { body }` whose
written variables are `x1: T1, ..., xn: Tn`, whose opened parts are
`o1: O1, ..., ol: Ol`, and that carries the values used once
`c1: C1, ..., cm: Cm` at their carried types, is the function

```
function (x1: T1, ..., xn: Tn, o1: ghost O1, ..., ol: ghost Ol, c1: C1, ..., cm: Cm,
          p1: P1, ..., pk: Pk, fuel: Accessible(NaturalLess, m)) -> (x1: T1, ..., xn: Tn, value: R, ...) {
    body
}
```

named `name#fuel`, with `m` the measure and `R` the type of the value. It is
applied at the entry to the current values, the opened parts and the
invariants found there, and `every_natural_is_accessible()`. Its result holds
the written variables, the value and the tokens that leave beside it; after
the loop each `xi` is bound to its field. In the body every `name(a1, ...,
ak)` is `name#fuel(x1, ..., xn, o1, ..., ol, c1, ..., cm, a1, ..., ak, fuel =
fuel.below(_))` over the current values and the opened parts found there, and
every exit and every `name.break(e)` is that result, with `e` as `value`. A
call that comes back is the same call: the written variables are bound to the
fields of its result, and its value is the call's value.

- **Join points.** On the path from the body to a call of a loop, the code
  after each `match`, block or loop, to the end of the body, is a local
  function of the values it reads, called at each end of that `match`, block or
  loop. So every call of a loop is a tail call of the core, and a jump of the
  machine ([Compilation](compilation.md)).
- An order of measures is one measure over nested pairs, `Lexicographic` at
  each ([Termination](syntax.md#termination)); its first fuel is
  `lexicographic_accessible` of the first fuels, with
  `natural_first_pairs_are_accessible` for an inner order.
- In a cycle, each member `name` has a function with fuel, `name#fuel`, which
  the members call one another's with `fuel.below(_)`.
- The body takes the fuel apart first, `.(below) = fuel;`, so a call
  computes only on a fuel that is a constructor
  ([Termination](syntax.md#termination)). An inner loop calls an outer one
  with the outer fuel's `below`.
- A `function` whose measure was found is the same, on an inner function the
  declared one calls with `every_natural_is_accessible()`.
- An `unbounded` loop is the same without `fuel`: the one recursion the core
  takes on trust.
- The opened parts and the `did` of an `Effects` are erased fields of the
  result, values with no name after the loop.

## Constants and keys

`constant e` says the checker computes `e`. `constant T`, with `T` a type, is
the type of a `T` the checker computed. A key, `name: constant T`, is given
such a value at every call, and the definition is compiled once per value. A
function whose result is `constant U` runs in the checker at every call.
`ghost` is another thing: it says what is not in the program
([Classes](theory.md#classes)).

**Grammar.** `constant` is a prefix of an expression, last in the order of
prefixes, tighter than an operator and looser than an application
([Grammar](syntax.md#grammar)): `constant { f(x) + y }` covers the sum. Before
a type it is the type of its computed values, and before any other expression
it computes it. `constant Type` is `Type`. The type `constant T` stands only at
the head of the type of a binder, where it makes a key or, in a function the
checker runs, a binder of that function, and at the head of a result, where it
makes a function the checker runs; anywhere else it is LUS2018.

**One modality.** `constant e` has the type `constant T` when `e` has the type
`T`, and a value form of `T` fits `constant T` too. A value of `constant T`
stands wherever a `T` is expected, as its value form. A `T` stands where a
`constant T` is expected only where the checker computes it: a term that
mentions a variable of the program there is LUS2030. `constant` on a term the
checker already computes, a value form or a term of class `ghost`, changes
nothing.

**Value forms.** A **value form** is a literal, a float literal or `from_bits`
of an integer literal ([Literals](#literals)), a vector constant (below), a
string, a constructor or a tuple applied to value forms with its erased fields
dropped, an array literal of value forms (the one value form of an
`Array(T, n)`, [Cells and paths](memory.md)), a lambda (it captures erased
variables only, [Functions](syntax.md#functions)), the name of a function, a
type, a declared value in the program, the name of a cell of static memory,
`.pointer` of a constant, or the address of a field or of an element at a
closed index inside one of those three: a symbol and a constant offset, which
the linker resolves. A closed index is a number the checker knows inside the
array; the address is then `at_cell(table.pointer, 3)` itself, and nothing
runs.

A vector literal whose items are all closed is a vector constant: its value
form is the term `splat(sign, width, lanes, x).v` and `insert(..., v, i, x,
inside).result` of integer literals, to which a literal of closed items
computes, and which code that runs receives as one constant vector. A literal
with an item that is not closed is calls of `splat` and `insert` that run
([Cells and paths](memory.md)).

Two lambdas made from one lambda of the source are one value when what they
captured is one; their bodies are not compared. So a call of a function the
checker runs, at value forms, whose value holds a lambda whose body runs an
action, is its own value form.

**What is closed.** A term is **closed** when it mentions no variable of the
program: a parameter, or a name bound by a binding or a pattern, held at
`linear` or `free`. A variable held at `ghost` is none, nor a top-level name,
nor a key or another binder of type `constant T`, nor a binder the type
of its function calls through (rule 6 of [Rules](theory.md#rules)). A mention
in an erased position mentions nothing that runs and is none either. A term that
mentions a token is not closed. A binding is transparent
([Blocks](syntax.md#blocks)), so a name bound to a closed term is closed; a
name bound to a call that is no term is a new value, and not closed. A name a
pattern binds out of a closed value is closed: a `match` on a key is decided
in each copy. A block is read once, in order, with the names so.

**Computing.** `constant e` normalizes `e`, and its value is the normal form,
which has to be a value form. An array literal is a value form of the array
type when its length is that of the type, by computation or by a cast of
[Equal types](proofs.md#equal-types). Otherwise it is LUS2029, naming the head
that stopped it: "stuck at `input`, a parameter", "stuck at `puts`, an external
with no equation", "stuck at `spin`, which may not end", "stuck at
`fixed_integer_sum`, whose result does not fit". That is the one error: the
hole of the operation is not reported beside it.

Evaluation works within budgets of the run ([Errors](errors.md)): of steps,
of calls nested that are not in tail position, of depth, and of cells and
elements in the checker's memory (below). Passing one cuts it short, LUS9005,
naming the budget. The checker and the kernel that checks it again (LUS7001)
count the same steps. A step is a call of a function, a loop, a
global unfolded, a `match` that takes a branch, a projection; a call of an
`external` with an equation; each cell an array literal builds or a read, a
write or `move_array` moves; and a cell of a local made or ended. Building a
value, binding it, reading a variable and a call of a tracked function are no
steps. A call that is no term runs where it is written, in the order of its
block, whatever its binder.

**In code that runs** a value of `constant T` is materialized as its value
form: at class `free`, an immediate at each mention, a function its code
address, and a table copied at each mention (its address, `table.pointer`,
reads it in place); at class `linear`, a fresh value at each mention, always a
constructor with no token inside; at class `ghost`, nothing, but a type stuck
on it has a layout and a `match` on it is decided. A materialized value holds
no token and no address of the checker's memory (LUS2035): an empty `Stack`
holds the `.Nil` of `Holds` (`chain.lus`) and is no constant.

**The address of a constant.** A constant is a top-level definition that is a
value in the program, a key, or a local of type `constant T`. `.pointer` of it
is the address of its value in read-only static data, a value form that makes
no cell in the frame, with the fact
`Frozen(table.pointer, .Initialized(table))`
([The search for tokens](tokens.md#the-search-for-tokens)). Two constants with
equal values may share an address. The address of a field, or of an element at
a closed index, is made with the same `Frozen`, and so is each mention of a
top-level definition whose value is such an address. An element `table[i]` is
read in place, through that `Frozen`, owing `NaturalLess(natural(i), n)`.

`constant Pointer(T)` is an address the checker knows, a symbol and a constant
offset: only static memory has one. As a value form it may stand in a constant
or a cell of static memory, `places: Array(Pointer(u64), 2) = [counter,
table[3].pointer];`. An address loaded from such a table when the program runs
is a new value with no `Frozen`: the program carries the `Frozen` of each entry
as a fact beside the table. The name of a cell of static memory, or of a
declared value of type `Pointer(T)`, is the address; `.pointer` of it is the
address of a word of static data holding that address.

**Keys.** A binder `name: constant T` of a function that runs is a **key**,
written at a call as any binder is ([Application](syntax.md#application)).

- At a call that is compiled, a counted callee in a position that runs outside
  the body of a function the checker runs, its argument is computed as
  `constant` computes; stuck, it is LUS2029, and mentioning a variable of the
  caller it is LUS2030: "`n` is a key: give it a constant", listing the
  instances in scope for an instance. At the call a key is erased.
- At a call that is not compiled, its argument is an erased argument as any
  other, neither computed nor asked to be closed.
- Inside the body a key is a closed value of its type, an immediate, and a call
  through it is a term (rule 6 of [Rules](theory.md#rules)). So a code address
  given to a key, as the key, a field of a record or an element of a tuple, at
  a place whose type takes and gives nothing used once, is no action: otherwise
  LUS4021, "the key `j` is given an action that its type does not show". A
  place whose type takes or gives a value used once, as `allocate` in
  `A: constant Allocator`, holds any; so does a place of class `ghost`.

The definition is compiled once per value of its keys and its `Type` binders. A
`match` on a key compiles to the branch taken. A `constant`, or a key's
argument, stuck only at keys of the definition is computed in each copy, and is
LUS2029 at a copy where it stays stuck. A type stuck on a key has a layout.
`T: Type` and a binder of a family of types are keys without the word. An
instance of a trait, `ord: constant Ord(T)`, is a key whose fields are code
addresses, so every call through it is direct
([Traits and instances](tokens.md#traits-and-instances)). A default on a key is
allowed, and `ghost` on a key changes nothing.

**What is chosen at compile time belongs to a definition.** A key, a result
`constant U`, and a `Type` binder or binder of a family of types of a function
that runs are chosen where a definition is compiled:

- They stand among the binders of a definition at the top level or of a
  declared function, or on its result; on a lambda or on a function a
  definition gives back they are LUS2018.
- The type of a key names no binder that runs and is not chosen at compile
  time (LUS2018); an erased binder may be named.
- A local function that runs, that a block binds by name, may have them: it is
  a definition at the top level, made where the block binds it, whose first
  binders are the locals of the scope it names (a key stays a key, any other
  becomes an erased binder). Its name stands only as a callee (LUS2018). Where
  nothing runs, it is never compiled and no error.
- The function the checker makes of a body whose measure it infers
  ([Termination](syntax.md#termination) and [`loop`](#loop)) is that definition
  again, passing its binders on unchanged (LUS6004).
- A function type with a key or a `Type` binder has no value in the program: a
  value of it is held at `ghost`, or is a key or a field of a key. A binder or
  result in the program of a type that holds one, at any depth, is LUS2018.

A definition has one body per value of its keys reached from `main`. Inside a
cycle of forward declarations, an argument of an instance binder (a key, a
`Type` binder, a binder of a family of types) at a call of the cycle is the
caller's very binder, or mentions none, or grows from those it mentions; one
that grows from another may not reach it again through the cycle (LUS6004).
`f(n = n + 1)` and `f(T = Pair(T))` are refused; `f(A = B, B = A)` and `f(n =
3)` are not. A variable the body binds counts by what it is bound to. A
function the checker runs has no key, so its calls choose nothing.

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
path the checker decides: not in a branch of a `match` on a value of the
program, nor in the body of a loop that runs (LUS2034). A key is written the
same way.

**The checker's memory.** Under `constant`, and in a function the checker runs,
code runs as the program would, with memory of the checker's own: cells,
addresses and tokens, at the layouts of the target
([Compilation](compilation.md)).

- The allocators of `memory.lus`, the read and the write, `move_array`, `index`
  and `slice` have equations there, so an allocator written in Luminus runs
  there unchanged. `memory.checker_heap` gives the `Heap` of the checker's
  `malloc`, and `memory.close_checker_heap` takes it back.
- An allocation never fails: past the budget of the memory the evaluation is
  cut short (LUS9005). A cell ends where the program ends it.
- An `external` with no equation is stuck there, and so is `address` or
  `expose` of an address of the checker's memory. Such an address, and its
  token, stand only in what the checker runs (LUS2035).
- A cell holds a value until a view at another type reads it. `retype` is the
  same place at the other type. `bytes_of` turns it into `to_bytes` of its
  value ([`Valid`](proofs.md#valid)), the value kept while no byte is written;
  an address is its eight pieces, `piece(at, k)`. A read through a view reads
  the bytes back by the layout of its type ([Compilation](compilation.md)): an
  integer from numbers, lowest first; an address from the eight pieces of one
  address; a type with a tag or a niche by its number; a field or an element of
  a view, by the range of bytes its layout gives. A write through a view puts
  the bytes of the value in place, and a write at the type of the place puts a
  value there again. A byte that holds nothing where one is read, a piece where
  a number is read, a code address and a type with no layout are stuck.
  `number(n)` of a literal is a value form there, and `value(number(n))` is
  `n`. `freeze_bytes` gives the numbers of bytes that are numbers, an undefined
  byte becoming a number the checker does not know.

**Functions the checker runs.** A function whose result type is `constant U`
runs in the checker at every call, with its memory. Each of its binders of
class `linear` or `free` is a `constant`, written or not, and no key: the
function is not compiled per value. Its body is no code that runs. A call
stands on a path the checker decides (LUS2034), and its result is materialized
where code that runs uses it:

```
crc_table = function (poly: constant u64) -> constant Array(u64, 256) { ... };

table = crc_table(poly = 3988292384);   // runs in the checker: a constant
entry = table.pointer;                  // the address of the table in static data
```

Such a function is a definition at the top level, a declared function, or a
local function a block binds by name; a local one names no local of the scope
(LUS2018) and is decided at its end. A function whose result is a type is the
checker's already ([Functions](syntax.md#functions)).

**`memory.static`** is a function the checker runs.
`memory.static(T = A, value = e)` makes a cell of static memory that holds `e`,
a `constant A`, when the program starts, and gives its address, a
`constant Pointer(A)`. It stands only as the whole value of a definition at the
top level ([Definitions](syntax.md#definitions)), each a cell of its own;
anywhere else, called or not, it is LUS2029, "stuck at `static`".
[`main`](library.md#main) says where the access
is in scope.

**The top level** follows this section with no variable of the program in
scope ([Definitions](syntax.md#definitions)).

**What the checker evaluates.**

- A declared function reduces where its type names its value. Its result is
  an integer of a fixed type and an equation, `(r: FixedInteger(s, w), same:
  P(r))`, where `P(r)` comes to an equality of `natural(r)` or `integer(r)`
  and a closed number: the call is the integer of that number, where the type
  holds it, and a proof of `P` at it. So the externals of `fixed_integers.lus`
  reduce on literals to the value their equation names: `4000 + 96` is `4096`,
  and the `natural` of the sum of two literals and the literal of the sum are
  equal by computation. The rule reads the type and nothing else, so a
  declared function of a program of that shape reduces the same way. A
  decision of the fixed integers on literals is decided the same way, `3 < 4`
  is `.Yes`, and so is a checked form, `.Ok` or `.Error` with the refutation,
  and `checked_convert`, `.Some` or `.None`.
- The externals of `floats.lus` on float literals, and `from_integer` on an
  integer literal, reduce the same way; a float they give is the float literal
  of its bits, and `bits_of` of a float literal is its bits. A test of floats on
  literals gives `.Yes` or `.No` with the proof decided from the bits, by
  `class_of`, `sign_bit` and `order_key`, which the kernel decides again.
- The allocators, read, write, `move_array`, `index`, `slice`, the cell of a
  local and a constructor started in a cell run in the checker's memory.
- Any other declared function has no equation and never reduces, nor does a
  definition that may not end ([Termination](syntax.md#termination)): a
  `constant` that reaches either is stuck, and a closed call of it runs.
  Whether a call reduces is read off signatures.
- Everything else reduces as erased code does.
- A `match` on a proof of a `ghost` type of one constructor takes its branch
  whether the proof reduces or not (rule 5 of [Rules](theory.md#rules)), so a
  loop turns as its test says, never as its fuel unfolds.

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
- Davies and Pfenning, *A Modal Analysis of Staged Computation*, JACM 2001,
  and Kovács, *Staged Compilation with Two-Level Type Theory*, ICFP 2022.
  [Constants and keys](#constants-and-keys).
