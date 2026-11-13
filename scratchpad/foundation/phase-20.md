# Phase 20: two shapes of phase 19, `Part` and `Rational`

The plan, for the coordinator to read before anything is built.

## Where things stand

`luminus check --root std=library library`: 143 errors, 40 s.
`rationals.lus` has none. `memory.lus` has 26, of which 12 are about
`Part`: `<` and `<=` at `Part` (697 to 765, LUS2001), a literal `1`
where a `Part` is asked (785, 820, 1195), and `+` and `*` at `Part`
(1977, 1978). The ratio lemmas (342, 410) stand. The kernel's reading
knows no rational sort: D1 built it in `luminus_decide`, the problem
and the certificate, and nothing reads a term into it.

## A. A mention is its reading and its member

**The shape.** A value of a mention, `RigidNode` and `Head::Definition`,
holds three fields that are set apart from each other: the member
(`global`, a source and a member), the instance it is written in
(`at`) and the site it is written at (`site`). The block is said twice,
by `global.source` and by what `(at, site)` reads, and nothing ties
the two. Both defects of phase 19 were a value that paired one with
another's:

- `b323d7a`: `one_value` built `Unit`'s constructor as `RigidNode {
  global: constructor, ..former }` where `former` was the mention of
  `Equal`. Twenty places build a mention this way, `Global { source:
  former.global.source, member }` beside `..former`.
- `71869c7`: quote wrote a mention's site by joining the mention's
  `site` with the path of its `at`, and took the wrong path where a
  mention on the way had no site.

Only `instance_under` catches either, as `Malformed`, and only where
the same `(at, site)` is met with two blocks.

**The structure.** A mention holds its reading and its member, and
nothing else: `Mention { reading: Instance, member: Member }`. The
reading is the instance of the block the member is in, the one
`instance_of(global, at, site)` gives today. Its node already says
which block it is (`InstanceNode::source`) and which mention it stands
under (`under`). So the block is said once, and the member's `Global`
is derived from the reading where it is read. No field is public. A
mention is made in three ways only:

- from a term, `State::mention(run, at, target, site)`: the member by
  the target, the reading by the instance under `(at, site)`;
- for a name the rules know, read where an instance reads (today's
  `known_value`);
- from another mention of the same block: `constructors(mention)`, and
  the former of a constructor, give mentions that keep the reading.

A bare member of another block never meets a reading, so a constructor
of `Unit` cannot be paired with the reading of `Equal`.

Quote writes the site of a mention from its reading alone, by one
function of an instance: no site for the block in work, the site of
the mention the reading stands under when that mention is in the block
in work, the path of the reading above and that site otherwise, and no
site where a mention on the way has none. There is no site on the
mention to join with the wrong path.

**What it changes.** `instance_of` goes from conversion (`convert.rs`
508), levels (`level.rs` 501), evaluation and computation: they read
the reading. `region.mentions` is keyed by `(reading, member)`. The
reading is made when the mention is evaluated, where today it is made
when a rule first reads the member there. That is one lookup of
`instance_keys` per evaluated mention of another block, and an
instance node per distinct `(at, site)` evaluated. Conversion already
makes both readings of two mentions it compares. I measure the library
and `tests/` before and after. The change stays inside
`luminus_kernel`: no other crate builds a value. The elaborator reads
`under_mention` and `is_root`, which keep their meaning.

**Research.** Lean's `Expr.const name levels` and Rocq's `Const (c,
instance)` hold the instance inside the constant's node. Nothing can
pair a constant with another's levels. This is the same idea for a
lazy instance: the reading stands for the instance.

## B. An unknown carries the scope it was made in

**The shape.** `UnknownEntry` keeps where its unknown was made (`top`,
`home`). The stages that decide an unknown read the scope the walk
stands in (`run.scope`, `environment_now`). `in_own_scope` sends one
stage there, `settle`, since `df5ee58`. Others still read the current
scope:

- `settle_hypotheses`, and its four callers (`expression.rs` 1937,
  2077, 2675, 2710). At 2675 and 2710 the scope holds what was bound in
  front during the block's value: the result of a loop is there, as in
  `df5ee58`.
- `decided::Kept`, the hole that waits on a hypothesis. It records the
  scope where `wait_on` was reached and re-enters it at the unknown's
  depth. Reached from `settle_hypotheses`, that pairs the depth of one
  scope with the environment of another.

"Where a thing stood" is written four times as the same five fields
(`scope`, `environment`, `self_value`, `self_type`, `aliases`): in
`Surroundings`, in a kept `Walk`, in `measure::Call` and in
`decided::Kept`.

**The structure.**

- One type, `Standing`, for where a thing stood. `UnknownEntry` holds
  one in place of `top` and `home`. A kept walk and a fuel call hold
  one too. `Kept` holds none: a hole that waits is decided in the
  standing of its unknown, and keeps only the hypotheses it read.
- What reads the hypotheses or the locals of a scope to decide an
  unknown takes an `Own`: `hypothesis`, `hypotheses_in_scope`,
  `enter_hypotheses`, `decided_here`, `decided` and `decided_in`,
  `read_locals`, `wait_on` and `equality::decided`. Only
  `in_own_scope(check, unknown, |check, own| ..)` makes one, standing
  in the unknown's scope, and the `Own` names the unknown. So a stage
  cannot decide an unknown from another scope: it has no `Own` for it.
  `settle_hypotheses` and the `Decision` path of `drain` go through
  `in_own_scope` like `settle`.

**Cost.** Entering a scope is O(the binders between the two scopes),
and it is skipped where the unknown's scope is the scope in hand,
which is most of the time. Each switch cuts the index of hypotheses
(`Hypotheses.indexed`) to the prefix the scopes share. I keep the order
in which unknowns are settled, since a solution can serve the next
unknown, and measure the library and `tests/`.

**A test.** A hole inside a `loop` that is the value of a block, the
case of 2675 and 2710, written to fail before the change.

## C. `Part` and `Rational` read by rule (phase 18, D2 and D3)

The design is phase 18's (`phase-18.md`, Part D). What it needs now:

**The reading** (`reading.rs`, run by the elaborator to search and by
the kernel to check):

- A sort of the reading for `Part` and one for `Rational`. Their
  unknowns are of the rational sort of the problem. A fact may be
  strict there: `PartLess` and `RationalLess` give `t > 0`.
- A `Part` atom is an unknown stated above zero, and so is every
  product of parts. A fact over parts is multiplied by the least
  common multiple of its denominators, so its form stays whole.
- A closed `Part`, a term that computes to a spelling over closed
  numbers, is the fraction `part_top(p) / part_bottom(p)`, both
  computed. `part_sum`, `part_half` and `part_product` are
  interpreted: `p + q`, `p / 2`, `p * q`.
- Over `Rational`: `.Zero`, `.Positive(p)`, `.Negative(p)`,
  `rational_sum`, `rational_difference`, `rational_negation` and
  `rational_product`. A `Rational` atom is an unknown of either sign.
- Goals and hypotheses: `PartLess`, `PartLessOrEqual`, `RationalLess`,
  `RationalLessOrEqual`, and `Equal` at both types.

**How a function of `Part` is stated and checked.** The block states
`Part` as a known name, with its companions: `part_top`,
`part_bottom`, the order, and lemmas of the library. `stated_known`
checks the type of each lemma by conversion with the form the reading
relies on:

- `part_top_is_positive` and `part_bottom_is_positive`: a `Part` atom
  is above zero and its value is defined;
- `parts_of_equal_cross_products_are_equal`: a goal `Equal(p, q)` is
  proved by the equality of values;
- for each interpreted function, its identity in cross-multiplied form.
  None of the three exists yet. I add them to `memory.lus`, each proved
  from `part_fraction_keeps_ratio`;
- `PartLess` and `PartLessOrEqual` are checked by the shape of their
  definitions, cross products of tops and bottoms.

The lemmas are proved in the library and checked as any definition,
so nothing is taken on trust. The `Rational` functions are stated
`Interpreted` and checked as the `Integer` ones are, by the reading at
`.Zero`, `.Positive(p)` and `.Negative(p)` of each operand, over the
reading of `Part`.

**Taken from phase 22: the values of `Part` the reading cannot stand
without.** The library writes every goal over parts with `<`, `<=`, `+`,
`*` and literals (`values.md`, Literals, Parts; Operators; the table of
decisions). Without them no program reaches the reading. So this phase
builds:

- the literal of a `Part`, `1` and `m/n`, with LUS2039 at a zero;
- the row of parts in the table of orders, `PartLess`,
  `PartLessOrEqual`, `Equal`;
- `+` and `*` at `Part` through the instances of the library;
- the decisions `decide_part_less`, `decide_part_less_or_equal` and
  `decide_part_equal`.

Strings, floats and addresses stay with phase 22.

**Tests.** In `luminus_decide`: problems of the rational sort with
strict facts, already in D1, and a few more from the reading. In
`tests/arithmetic/`: goals over parts and rationals that hold, ones
that fail with LUS3001, literals, LUS2039. In the library: the 12
errors of `memory.lus` above.

## Moved out: `Valid` and bytes, to after phase 23

A hole of `Valid(T, bytes)` reads `layout(T)` and `rep(value)`, both
`external` with no rule until phase 22 gives layouts. It proves
`Filled` and `Full`, which phase 22 owes, and `Bounded` of each
address, which needs the addresses in hand of phase 22. It reads the
bytes of an array as `contents(numbers(values))`, which needs the
arrays of phase 23. `NoSize` went to phase 22 for the same reason. So
`Valid`, `Kept`, `Plain` and the bytes of a value (`proofs.md`,
`Valid`) become a phase of their own after 23. Nothing in the library
asks a hole of them before it reaches memory. `phases.md` changes with
the plan's commit.

## Order

A, then B, then C, each committed whole, with the suite and clippy
before each commit. A and B change no program the language accepts.
C adds programs: goals over parts and rationals, and the values of
`Part`.

## C2: the reading of fractions, the design as built

One mechanism for `Part` and `Rational`: a **fraction type** `F`, whose
value is `top(x) / bottom(x)`, `top` of the `Natural` or the `Integer`
and `bottom` of the `Natural`.

- `Known::Fraction { top, bottom, fraction }` on the former `F`
  (`part_top`, `part_bottom`, `part_fraction`). Checked: a `type` of no
  binder, `top: F -> N`, `bottom: F -> Natural`, `fraction: (N, Natural)
  -> F`.
- `Known::FractionLaw { law, of }` on each law, checked by reading its
  type with the reading itself against what the law says of `of`'s
  companions: `BottomPositive` (`0 < bottom(x)`), `TopPositive` (`0 <
  top(x)`, so every value is above zero), `KeepsRatio` (`0 < t, 0 < b ->
  top(fraction(t, b)) * b == t * bottom(fraction(t, b))`), `OneSpelling`
  (`top(a) * bottom(b) == top(b) * bottom(a) -> a == b`).
- `Known::FractionFunction { function, of }` on `part_sum`,
  `part_half`, `part_product` (and the rational ones): checked by the
  body, at variables, being `fraction(e1, e2)` with `e1`, `e2` read to
  the cross products the function's rule says.
- `Known::FractionOrder { strict, of }` on `PartLess`,
  `PartLessOrEqual`: the body read to the fact of the cross products.
- The laws are found where a hole reads them, as the member that reads
  the number of a fixed integer is: `Run::fraction_law(of, law)`, the
  elaborator stating it among what the block read (`Block::rules`), the
  kernel answering from those, checked to be stated that law of that
  former. A reading that has no law reads less.

The reading: an atom of `F` is an unknown of the rational sort, above
zero where `TopPositive` is read. A function of `F` is its rule over the
rational unknowns of its operands (sum, half as a new unknown `h` with
`2h = p`, product a monomial). A closed value is `t/b` from its computed
top and bottom, a new unknown `c` with `b·c = t`. An order is the strict
or weak fact of the difference; `Equal` at `F` two facts, and as a goal
only where `OneSpelling` is read. The negation of a goal over rationals
is strict where the fact was not, and weak where it was.

## What is built

Four commits, in the order of the plan. The library check: 143 errors and
889.5 G instructions before the phase; 154 errors and 897.1 G after.

- **A, a mention is its reading and its member** (`de5f7d4`). A rigid and
  the head of a definition hold a `Mention` with no public field, made
  from a term, by a rule at no site, or from a mention of the same block
  and a member its declarations name. Quote writes a site from the
  reading alone (`written_site`). A `Global` pairs a member with its
  block only where a target is resolved or a declaration names it, which
  `structure.rs` lists. Measured against the baseline binary on the same
  load: 0.1% fewer instructions, 1.3% more time; the same 143 errors.
  The reading is made when a mention is evaluated; what cost was
  `constructor_mention` building the whole list of constructors to pick
  one, now read in place.
- **B, an unknown carries the scope it was made in** (`5476891`). Each
  unknown holds a `Standing`; what decides an unknown from a scope takes
  an `Own`, made only by `in_own_scope`. A kept walk and a fuel call
  stand where their unknown was made, and a waiting hole keeps only its
  hypotheses. Three programs the kernel refused (LUS7001, Recursion) now
  stand: a hole inside a `loop` that is the value of a block
  (`tests/arithmetic/in_a_loop.lus`), the case `df5ee58` fixed for a
  statement. 0.1% more instructions.
- **C1, the values of a part** (`e41c8aa`). `Known::Part`; every module of
  the root `std` may state known names. `+`, `*`, the orders, their
  decisions and the instances of `Order`, `Addition`, `Multiplication`
  at a part are members of the module of `Part` (`library_member_in`);
  `1` and `m/n` are `part_fraction(m, n)`, LUS2039 at a zero. The twelve
  errors about parts in `memory.lus` are gone, and 57 definitions that
  waited on them are checked, whose own errors are of later phases:
  155 errors.
- **C2, the reading of fractions** (`0064234`), as designed above. The
  library: four definitions of `memory.lus` pass their holes over parts
  and stop at later steps of Cells and paths: 154 errors.

Then the four items the coordinator gave back, in four commits:

- **A record of no field taken apart is used** (`707f8db`). Opening a
  record used nothing of it, each field carrying the use through its
  name; a record of no field has none, so `.() = device` left `device`
  unused (LUS4001, `device.lus`). Opening one now uses it whole. That
  showed the kernel refusing what the elaborator accepted: a parameter
  of a constructor was given at the binder of the constructor's type,
  where a value must exist, so an erased `at: Pointer(T)` as the
  parameter of `Device(at)` was ErasedUsed. A value of a constructor
  holds no parameter of its former, so the rule of a call that builds
  gives each parameter where nothing runs (`typing.rs`, `fill`).
  `device.lus` checks clean: 146 errors.
- **`rational_negation` and `rational_difference` by rule** (`e599fd8`).
  A negation is checked at each constructor of its type (the top negated,
  the bottom kept), which needs no law; a difference by its body, the
  stated sum at the stated negation.
- **The facts of products over rationals** (`bde0313`). They were
  multiplied but pushed as facts at least zero; a product of two strict
  facts is strict. A closed value's top and bottom are computed to
  numbers before they are read, and a whole ratio is its number, so the
  literal `1` of a part is `1`. `p * q < p` from `q < 1` holds.
- **`m/n` waits** (`7b16bc6`): where nothing runs and nothing gives its
  type, as a number does, a part where anything ties it to one and the
  quotient of two `Natural` otherwise.

The library at the end: 146 errors, 897.4 G instructions.

Then two more, from the coordinator's answer:

- **A part divided is LUS2058** (`f65f23c`): `m/n` is one literal where it
  stands as a whole operand, and the operators group as usual around it,
  so `p * 1/2` is `(p * 1) / 2`; the error says to write `p * { 1/2 }`
  (parentheses do not group in Luminus; a block does). `values.md` says
  so. The coordinator then asked to hold this, since the user is weighing
  another way to write a part; it was already committed and stays as it
  is until that answer.
- **Rational coefficients** (`b48aa4c`): a closed value of a fraction type
  is the constant `t/b`, the half `x · 1/2`, and a form is made whole by
  the least common multiple of its denominators. `p * q < p` from `q <
  1/2` holds. The library: the same 146 errors, 903.6 G instructions
  (0.7% more, rational arithmetic in every polynomial).

Then the user chose how a part is written (`6851809`), in place of the
`m/n` literal, its waiting rule and LUS2058, which are reverted: a number
takes the type expected of it, so `3` is a part where one is expected and
`-3` a rational; `/` at `Part` is the exact quotient (`part_quotient`),
total, and at `Rational` the exact quotient that owes a divisor not zero
(`rational_divided`); `Natural / Natural` is never a part, which is
written `part(n) / part(m)` or `rational(a) / rational(b)`, and a
`Natural` where a part is expected is LUS2001 naming the conversion.
`Rational` is a number of the table (`Known::Rational`). A quotient of
parts is read by rule; `p * 1/2` is `(p * 1) / 2`, which is `p/2`. The
library: 146 errors, 903.3 G instructions.

Then the last two items of the coordinator:

- **`p * { 1/3 }`** (`7ef4219`): an operand with no type of its own (a
  literal, a block whose value is one, an operation over such) takes the
  type of its operation, as `p + 1/3` and `p < 1/3` do; the test has it
  back as written.
- **The inverse and the quotient of rationals, read by rule** (`ade0df8`):
  `part_inverse` and `rational_inverse` are stated `Inverse`, read as a
  new unknown `d` with `d · x = 1`, above zero for a part, and checked at
  each constructor for `Rational`; `rational_divided` is `Quotient` of a
  type with a sign, read as `q` with `q · y = x` where the call is given
  `y != .Zero`. Two quotients of the same polynomials are one unknown.
  The library: 146 errors, 1301.06 G instructions, against 1301.03 G at
  `b42002b` measured the same day (the 903 G above came from another
  build of the same commits, so the two are not compared).

A defect met on the way (`00add30`): `names_any_through` ranked a wait on
an unknown above a mention, so a goal that named a local and held an
unknown named none, and the decided term was closed over too few locals.
Its quote then met a local out of scope and unfolded definitions to
compute it away; on `part_fraction`, which recurses on what it divides,
that never ends. The first is fixed. The second was the structure of
quote's fallback on a local out of scope (`Shape::Neutral`, open the
call, quote again): no bound but the stack, and the whole value written
again at each level it backed out of. No program of the suite and
nothing in the library reaches it, but it is a rule (an unknown solved
to `Same(y)` with `y` out of its scope is `Natural`), as in smalltt and
Lean's `checkAssignment`. Each neutral is now opened once per quote,
one found not written escaping at once when met again, and the openings
one inside another stop at `Limits::unfoldings` (1024) with `Bound`
(LUS9002). `tests/elaboration/leaving_a_scope.lus`: thirty calls opened
in vain under `Same` (with twenty-four, 2.0 s before against 0.05 s now,
and 0.7 s with twenty), and a definition that recurses on what is in the scope, which
did not end before and now stops at the bound. The library: 146 errors,
1301.43 G instructions.

Defects met, and what in the structure let them be written:

- Positivity read a member of another block under `(at, no site)`,
  dropping the site of the mention (`positive.rs`); the list's `.Prepend`
  was read at the site of its type by pairing two fields. Both were the
  three loose fields of a mention, which A removes.
- The holes of B: the stages read the scope where the walk stood, not the
  unknown's.
- `.() = device`: the count let a use rest on the names of the fields
  alone, so a record with none lost it; and the elaborator and the
  kernel counted a constructor's parameters at two places.
