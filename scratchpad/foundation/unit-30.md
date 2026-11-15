# Unit 30: literals at keys and where nothing runs

Branch `unit/30-m773ae`. Rules: `language/values.md` (Literals, Operators,
Constants and keys), `language/proofs.md` (Decided holes).

## Rows

| Row | Program | On `main` |
|---|---|---|
| a3.3, a3.47 | `a3/p2/literal_keyed_width.lus` | LUS9004 at each literal |
| a3.4 | `a3/p2/literal_contradiction.lus` | LUS2015: the fit is checked, not decided |
| a3.6 | `a3/p2/float_keyed_precision.lus` | LUS9004 |
| a4.43 | `a4/m2/floats.lus` | passes the minute |
| a3.5 | `a3/p2/literal_comparison_nothing_runs.lus` | LUS2002 |
| a3.12 | `a3/p2/meet_open_binder.lus` | LUS2001 where the first argument is not the wider |
| #965 | `library/programs/grouped_leaves.lus` | LUS2001, LUS3001 |
| #965 | `library/programs/float_result_is_literal.lus` | LUS3001 at 15 |
| unit 10 | `a4/m2/arrays.lus:4`, `[0; n]` with `n` a key | LUS9004 |

## One rule for a number literal

A literal is typed by the type expected of it. Its fit is a hole, and
computation is the decider that answers first:

- At the `Natural`, and at an integer type of a closed sign and width
  that it fits, it is one `Number` node, as now. Nothing is asked.
- At an integer type whose sign or width is open (a key, or any
  variable), or closed and the literal does not fit, it is the call
  `convert(sign, width, x = n).to` of `fixed_integers.lus`, with `n` the
  literal at its word (`u64`, or `i64` below zero). The two holes
  `convert` owes, `range_low(sign, width) <= n` and
  `n < range_high(sign, width)`, are decided at the end of the
  statement by the one driver: computation, decided arithmetic, a
  contradiction in scope, and cases on the key last. A hole that fails
  is LUS2015 at the literal, with the case where it fails.
- In each copy the keys are closed, and `equation.rs` computes the call
  to the literal of the closed type: one immediate. So does a call that
  the checker computes, `small(width = .Bits8)`.

Tried by hand on `main`: `convert` at `width` open passes
`small`, `fits` and `signed_small`, refuses `too_big` and `negative_any`,
and `natural(y) == 1` reads through it.

What it adds: `#[role(convert)]` on `convert` (no new external, so
nothing in `model/`: `convert` has its lemma). In `literals.rs`, the
`Numeric::Fixed` arm and the arm that does not fit write the call and
its holes; the hole's failure is said as LUS2015 (the purpose of the
hole, as the holes of an operator are said by what owes them).

### Weighed

- Go is the closest: a constant converted to a type parameter is checked
  at the definition against every type of the type set (spec,
  Representability). Ours is that with a proposition: a hypothesis or a
  contradiction can settle a case, where Go has only the type set.
- Zig and C++ check per instance, lazily: an error depends on the calls
  the program makes, and a generic never called is never checked. The
  rule here says the definition is checked once.
- Rust has no literal at a type that depends on a const parameter; the
  overflow of const arithmetic is a post-monomorphization error, which a
  `where` clause does not prevent.
- Haskell's `fromInteger`, Lean's `OfNat` and Idris's `fromInteger` wrap
  at a fixed type, and check nothing under a variable. Agda's `fromNat`
  carries `Constraint n`, solved by instance search, stuck on a
  variable. Ours is Agda's shape, with the constraint the hole that
  `convert` already states, and the case split Agda lacks.
- A new kernel form, a number with a proof of its fit, would need a
  statement of the fit that the kernel trusts: a role it checks against
  its own `number_fits` at each sign and width. `convert` is that
  statement already, an external with its lemma in `model/`.
- A `match` on the key with a literal in each branch duplicates the
  number per case, and `natural` of it is stuck on the key, so every
  hole that reads the literal splits again. The call stays one number.

Cost per literal: at a closed type that it fits, one node, as now. At
an open type, one call, its word and two holes; a hole costs what its
decider costs, and cases cost the values of the keys it splits (at most
eight: `Sign` by `Width`).

## A float at a keyed precision

The bits of a float differ by precision, so the value is one literal
for each value of the key. `floats.lus` gets a definition with a role,
`float_literal(precision, single, double)`, a `match` on the precision
that gives `from_bits` of the bits for each; a float at `Float(p)` with
`p` open is its call at the bits Rust reads at `f32` and at `f64`. In
each copy it unfolds to the literal. A rounding through `to_precision`
would round twice, so it is not used. Its row in `model/`: none, it is
a definition.

## Where nothing runs

- A comparison of two operands with no type waits, as a literal does,
  and is decided when the definition ends: the literals first (a
  `Natural`), then the instance the table fills. `operators.rs`.
- Arguments that meet in one binder whose type is open meet by the rule
  of numbers: the binder is solved from all of them, and each is checked
  at the meet, a word read by its view. One function computes the meet,
  for operands and for arguments (`operators.rs` or `unify.rs`, wherever
  the meet of operands is today).
- A block with no statement inside an expression only groups: the
  leaves of an operator inside it are leaves of the proposition.

## Defects to find at their cause

- `float_result_is_literal.lus`: `to_integer` of the float `negation`
  gives is not computed, where each alone is.
- `a4/m2/floats.lus`: `to_precision` of a literal passes the minute.
- `[0; n]` with `n` a key: `Form::Array` repeated holds a closed count.
  The count becomes the length the type states, any term; read as a
  constructor only where it is closed, so it computes in each copy.

## From unit 21, weighed

An order passed through a wrapper as a key: `LoadOrder(order)` is false
at `.Release`, so cases on the key cannot prove it, and the wrapper's
own binder is right, as a `where` clause is in Rust. Cases settle it
only where it holds at every value of the key, and then no binder is
needed. A program in `tests/constants/` shows both.

## What others call

- `convert` plays a role (`Role::Convert`); `float_literal` plays one.
- No shape that another unit calls changes. Unit 43 (loops over words):
  a literal at `u64` that fits is still one node, so nothing changes for
  it; a literal at a keyed width in a loop is a call with holes.
