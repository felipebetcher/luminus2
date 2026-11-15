# Unit 29: views and unfolding on demand

Plan of unit 29 while it runs. Branch `unit/29-v40wv8`.

## Where it starts

Each row's program, checked on `main` at `fe96285` with `library/` as `std`:

| Row | Program | Today |
|-----|---------|-------|
| a6.6 | `a6/p2/views.lus` | accepted, but by the names `natural` and `integer` in `decided.rs` |
| a7.13 | a `Wrapping` with its own view | no program: no view can be declared |
| a6.7 | `a6/p2/unfold_closed.lus` | LUS9004 at the attribute |
| a7.12 | `a7/m2/unfold_closed.lus` | LUS9004 at the attribute |
| a1.16 | `a1/p2/attribute_unfold_closed.lus` | LUS9004 at the attribute |
| a3.15 | `a3/p2/not_not_word.lus` | LUS3002: `Equal(a, b)` of `u8` from the `.No` of `a != b` |
| a4.46 | `a4/m2/aligned.lus` | LUS9002 twice: the search passes its budget on the low bits |
| #965 | `word_equation_as_numbers.lus` | accepted |
| #965 | `view_range_first_spelling.lus` | LUS3001: `pattern(x)` met first, no range stated |
| #965 | `constant_operation_number.lus` | LUS3001: `natural(s) == natural(13330)` read with `natural(13330)` not computed |

## What it stands on

- The table of instances, a slot by (trait, former of the first argument):
  `luminus_elaborator/src/operators.rs` (`slot_of`, `Elaboration::instance`).
- The kernel's instance of a judgment at a former, stated and checked:
  `Known::Instance`, `Stating::Instance`, `Check::instance_at`
  (`luminus_kernel/src/rules/known.rs`); the elaborator states it in
  `definition.rs` where an instance is declared.
- The one reader of numbers (`reading.rs`, `Reading`) and the decider of
  arithmetic (`luminus_elaborator/src/decided.rs`).
- The row of `Equal` at a fixed integer (`equality.rs`, `row_of_numbers`).
- The number of a literal word, `Known::View { NaturalOf | IntegerOf |
  BitsOf }`, a step of the machine (`numbers.rs`, `operate`).
- The machine's opening of a definition (`evaluate.rs`, `unfold`) and
  conversion's step of a side (`convert.rs`, `opened`, `compared_step`).
- The attribute's entry (`attributes.rs`), today LUS9004.
- The search (`luminus_decide`: `simplex`, `search`, `bounded`).

## Design

### 1. A view is an instance of the trait `View`

```
#[role(View)]
public View = ghost type (T: Type, N: Type) {
    public (
        number: function (x: T) -> N,
        injective: function (a: T, b: T, same: number(a) == number(b)) -> a == b,
        Range: function (n: N) -> proposition Type,
        in_range: function (x: T) -> Range(number(x)),
    ),
};
```

A type has a view where the table of instances holds one at its former.
`N` is read as a number system where it is the `Natural` or the
`Integer` at its weak head; any other `N` is no view to the arithmetic.
This is Rocq's `zify` `InjTyp` (the injection, its range predicate and the
proof of it) with injectivity made a field, since `lia` gets it from a
second declaration (`BinRel` on `@eq`) and every view needs it. The
operations through the view (`zify`'s `BinOp`) are not part of it: a
function on `T` whose result names its number already is read so
(`equation.rs`), and a lemma states the rest.

The fixed integers have one instance, of their sign's number:
`view_of_fixed_integer(sign, width) -> View(FixedInteger(sign, width),
number_system(sign))`, `natural` and its bound for `.Unsigned`, `integer`
and its two bounds for `.Signed`. With the sign not known nothing is read,
as today. `integer` of an unsigned word is no atom: `integer_natural`
becomes a rule of computation, `integer(.Unsigned, w, x)` computes to
`.NonNegative(natural(x))`, so its range is that of `natural`.

**Kernel.** `View` is a judgment the kernel reads by instance
(`Judgment::View`), so its instance is stated and checked as unit 25's
are. The row of `Equal` at a value of a declared former (no
constructors) with a view is `Equal(N, number(a), number(b))`, read off
the instance the block states it read (`row_of_numbers` made general).
A `type` keeps its row by constructors: with injectivity the two say the
same, and a row that depended on the table would change with where the
instance stands. theory.md's row is changed to say so. What stays of
`Known::View` is the number of a literal (`natural`, `integer`,
`bits_of`, a step of the machine), renamed `Known::NumberOf`.

**Elaborator** (`views.rs`, new): `view_of(check, type) ->
Option<ViewOf { instance, system }>`, the instance at the former of a
type, applied, and its number system. Every place that reads a word as
a number asks it: the arithmetic, decided equality, and the operators
where a word meets a number (`operators.rs` writes `natural(count)`
today by role).

**Decided arithmetic** (`decided.rs`): the names go.
- `of_fixed_values` becomes `through_views`: of each hypothesis `a == b`,
  `a != b` and `Not(a != b)` at a type with a view, a call of a lemma of
  the prelude over the view: the numbers equal (congruence), differ
  (through `injective`), or not differing, `Not(number(a) !=
  number(b))`, which the reading takes as the equation, so no decision
  of `N` is needed.
- `built_in` becomes `ranges`: of each atom read, at its weak head, that
  is `number(x)` of the view of the type of `x`, `in_range(x)`, each
  field of it where it is a tuple. The weak head is what makes
  `pattern(x)` met first have its range.
- A goal `a == b` at a `type` with a view is the goal `number(a) ==
  number(b)`, proved and given to `injective`.
- The roles of the eleven lemmas these named go.

**Decided equality.** An equation or a difference of a type with a view
is read through the view (`proofs.md`, Two procedures). Unit 28 (#1001)
builds the exchange; it calls `views::view_of` and the lemmas above
where a class holds values of a type with a view.

### 2. `#[unfolds_only_when_closed]`

A definition stated so (`Stated::only_when_closed`, set from the
attribute before its body is walked) is never opened by the machine. A
rule that compares opens it one step where its arguments are closed
(`Check::is_closed`: no variable, no unknown), and keeps that step; and
against a value of another head whatever its arguments, a step not kept
(`convert.rs`, `held_step`). A number is no such value: two numbers are
one linear form or not, and a held call on open arguments is an atom
there, so `double(n)` does not convert with `n + n` (a7.12), while
`to_bytes(item)` converts with `fit(size(T), serialize(...))`, which the
lemmas of `bytes.lus` need. theory.md says so.

Cost per opening: the walk of the arguments to the first that is not
closed.

The library writes it on `bitwise` and `to_bytes`.

### 3. The low bits of an address (`luminus_decide`)

`Aligned(u64, at)` is `remainder(address, 8) == 0`; the goal's
remainder by 2 gives `8q - 2p = 1`, whose relaxation always has a point
and whose branch and bound walks a range of 2^61. The search finds, by
eliminating the equalities of the problem (Pugh's omega equality step;
Griggio, *A Practical Approach to SMT(LA(Z))*, 2012), a whole form whose
coefficients share a divisor that does not divide its constant, and
splits on it: one `Split`, which the certificate already has.
Cost: O(e^2 n) word operations for e equalities over n unknowns, once a
branch whose values are not whole.

### 4. `fits_expected` by shape

The role `View` is written with `==` in its expected type. Binder names
are not compared: the source places entries by the declaration it
reads, never by the role's text. Marks and whether an entry is written
are.

## What others call

- `View` and `views::view_of`: units 28 (the exchange), 43 (measures
  read a word's number, `measure.rs`).
- `Judgment::View`, read by `Check::instance_at`.
- The `Stated` bit and `Check::closed` (whether a value mentions no
  variable): any rule that asks whether a call may open.

## Research

- **A view.** Rocq's `zify`: `InjTyp` holds the injection, a range
  predicate and its proof (`inj`, `pred`, `cstr`), looked up by the head of
  the source type; injectivity is a separate `BinRel (@eq S)`; operations
  (`BinOp`) are optional; an unknown head is an opaque atom, and `cstr` of
  each leaf is asserted once. Lean's `grind` (`ToInt`, cutsat) is the
  closest: `toInt`, `toInt_inj` and `toInt_mem` are mandatory, operations
  optional, the class found once per type and memoized, and two bounds
  asserted per atom. Lean's `omega` adds `isLt` for each `BitVec.toNat` or
  `Fin.val` atom it meets. cvc5's int-blasting (Zohar et al., VMCAI 2022)
  adds `0 <= x < 2^w` per variable and maps `+ - *` modulo `2^w`; integer
  reasoning wins over bit-blasting as widths grow. What a view must give is
  the function, injectivity and the range; operations only add
  completeness. Taken: `ToInt`'s three mandatory fields, with the range a
  predicate as `zify`'s, so a range that is not an interval can be stated.
  Cost per atom: one lookup of the view of its argument's type, one
  conversion, one hypothesis.
- **Unfolding.** Lean's `@[irreducible]` and Rocq's `Opaque` and `Strategy`
  steer only the elaborator or the order of unfolding; their kernels unfold
  anyway. Agda's `opaque` is a set per block, checked at each lookup of a
  definition. Lean's `Nat.reduceBin` computes only where neither side has
  a free variable, an O(1) bit on a term. No system has the declared form;
  here the kernel honours it, the guard is a walk of the arguments, since
  a value holds no such bit, and lazy delta (open against another head)
  keeps lemmas about the definition provable.
