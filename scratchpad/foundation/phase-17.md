# Phase 17: decided arithmetic, first part

The plan, for the coordinator to read before anything is built.

## Where each part lives

- **The reading** is the kernel's, one text in `Check<R>`
  (`luminus_kernel/src/rules/reading.rs`, beside `arithmetic.rs`, whose
  linear form it grows from). It turns a goal and a list of hypotheses
  into a problem: unknowns of the integer sort, facts `t >= 0`,
  differences `t != 0` and guarded facts, over atoms told apart by
  conversion and numbered in the order they are met. The elaborator
  runs it to search and the kernel runs it again to check. Nothing is
  stored of a reading: the earlier compiler had the checker and the
  kernel read each in its own way, and they disagreed (LUS7001, "reads
  another problem"). Its fix was to store the readings in the term and
  compare them by conversion. Here the one reading is a rule, so it is
  derived where it is read.
- **The problem and the certificate** are data of `luminus_terms`
  (`arithmetic.rs`): the certificate is part of a term, and
  `luminus_decide` sees only terms and structures. Signed integers over
  `luminus_structures::natural`.
- **The search** is `luminus_decide`: problem in, certificate or
  counterexample out. It reads no term.
- **The check** of a certificate is the kernel's (`rules/certificate.rs`),
  big integers added and multiplied, no search: the trusted part.

## The `decided` term

A new form of `luminus_terms`: a goal, the hypotheses, the certificate,
as `language/proofs.md` gives it. It is closed: the goal is a function
type over the locals the goal and the hypotheses mention, in the order
of the scope, and their types, and the hypothesis terms stand under those
binders. The term stands applied to those locals. Its own binders come
after them, so a goal `function (h: P) -> G`, `Not(P)` among them, is the
same form with no lambda written. The elaborator abstracts the locals as
`local.rs` does for a member over the locals it mentions.

Its rule (`rules/decided.rs`): the goal is a type; under its binders
each hypothesis is typed; the hypotheses and the goal are read; the
certificate is checked against that problem. As a value it is a proof
that nothing opens, so two with one goal convert by the rule for
proofs, with nothing added to conversion. The kernel's walk checks it
where it stands, once.

## The certificate

It is the language of Coq's Micromega (`ZArithProof`) cut to what the
integer sort needs, with the old compiler's numbering of facts:

- a fact is named as a fact of the problem, the `x >= 0` of an unknown,
  or one derived earlier on the path, counted from the root of its
  branch;
- `Add`: a sum of facts with natural multipliers;
- `Divide`: a fact divided by the gcd of its coefficients, its constant
  rounded down (Chvátal–Gomory);
- `Split(t, k)`: two branches, `t <= k` and `t >= k + 1`;
- `Use(guarded, guards)`: the terms of a guarded fact, given a fact for
  each guard that is that guard;
- `Differ(difference)`: two branches, `t >= 1` and `t <= -1`;
- `End(fact)`: a fact with no unknown and a negative constant.

These steps are complete for linear integer arithmetic. Farkas
combinations with Chvátal–Gomory cuts alone are complete (Schrijver
1980); the splits keep proofs small. It is held as words of one node,
in preorder: a flat run with no nesting of steps, which the checker
reads in a loop with a stack of branches. The old certificate was a
chain of boxes, nested once per step.

## The search

**Decided: the simplex of Dutertre and de Moura (2006), as in Z3, Yices
and cvc5, with branch and bound and lazy case splits above it.** The
question was whether to use the omega test with splits instead.

The measure is a chain of n truncated differences, timed when its goal
is refuted and when it has a counterexample. The omega column is the
earlier compiler's omega (`lus_decide/src/omega.rs`), which solves each
branch again; the simplex column is the one built here, whose tableau is
shared by every branch and only takes its bounds back.

| n | omega, refuted | simplex, refuted | omega, counterexample | simplex, counterexample |
|---|---|---|---|---|
| 25 | 4.2 ms | 0.6–1.0 ms | 250 µs | 10–15 µs |
| 50 | 16 ms | 2.1–3.5 ms | 810 µs | 17–25 µs |
| 100 | 52 ms | 8.8–16 ms | 1.7 ms | 22–41 µs |
| 200 | 341 ms | 41–54 ms | 5.9 ms | 36–39 µs |
| 400 | | 264–279 ms | | 73–80 µs |

The simplex is about 6 to 8 times faster at refuting, and its
counterexample costs grow almost linearly. The certificate grows as n²
in words on both, since each branch that ends sums the links below it:
127,007 words at 200 and 494,007 at 400.

What the language reads through phase 18 points the same way:

- The rational sort (`Part`, `Rational`) is the simplex with no rounding.
  The earlier compiler needed Fourier and Motzkin beside its omega for
  it.
- The facts of products add many facts at once. Fourier–Motzkin
  multiplies pairs of them; the simplex adds a row each.
- The contents steps and the hypotheses the checker makes add splits.
  Each split costs a few pivots here; the omega test pays a whole new
  elimination for each.

Lean's `omega` keeps no state across splits and leaves out the dark and
grey shadows, so it is incomplete. Rocq's `lia` runs a simplex for each
sum, then cuts, then enumerates. It is incomplete too.

The certificate language does not depend on the choice. A conflict row
of the tableau is the Farkas sum. A bound read off `c + g·s >= 0` is
the fact divided by `g` (`Divide`). Branch and bound, the differences
and the guards are `Split`, `Differ` and `Use`.

**Completeness, as built.** Branch and bound alone may not end on a
problem that is unbounded with no whole point, such as `x = 2y, x = 2z +
1`. Such a problem has its lattice excluded only through equations, so
where the values are not whole the search first reduces the equations in
hand with integer row steps (the Hermite normal form). An integer
combination whose coefficients share a divisor that does not divide its
constant refutes the branch, as two sums, two divisions and an end.

This makes the search refute the examples that diverged. It does not
make it complete: no proof is written that every unbounded problem with
no whole point is reached this way. What is left reaches the budget,
LUS9002, which says nothing of the program.

The complete step is the omega test's elimination of an equation
(Pugh's mod-hat). It brings a new unknown, defined by an equation, which
the certificate has no step for yet: it is Rocq's `ExProof`. The kernel
checks it, since Euclidean division proves the unknown exists, and it is
the first item of phase 18.

The branches are a loop over a stack. The steps no end reads are cut.
The elaborator keeps only the hypotheses the certificate names. A budget
of pivots only refuses (LUS9002).

## What is read in this phase

**Goals.** `Equal`, `NaturalLessOrEqual` and `NaturalLess` at
`Natural`, and the same at `Integer` with its orders. `Empty`.
`Not(P)`. A function type to one of these, decided under its
parameters. A goal that computes to `Unit`. Any goal holds where a
hypothesis computes to `Empty`.

**Terms.**

- Literals, `.Zero`, `.Successor`, `natural_sum`, `half` and
  `truncated_difference`, the last two as guarded facts.
- `natural_minimum`, `natural_maximum` and `natural_difference`, read
  through their definitions.
- `.NonNegative`, `.Negative`, `signed_difference`, `integer_negation`,
  `integer_sum`, `integer_difference`, `integer_product`,
  `integer_minimum` and `integer_maximum`.
- An atom of type `Integer` is two unknowns `u - v`. `magnitude` is an
  atom.
- A product is multiplied out into monomials, each one unknown.
- A call that computes is its value. A stuck call is an atom.

**Hypotheses.**

- Every erased variable in scope, and the fields of records in scope,
  through the index `Hypotheses` already keeps.
- The hypotheses of the branches, which are variables of the scope.
- What a statement or an operator leaves, where it is bound as a
  variable.
- A function type to a fact is a guarded fact.

**The integer functions.** The kernel reads `integer_sum` and its
peers by their rule. So, as for `Computed` today, a block states which
member each one is, and `stated_computed` checks the equations that
define it on the constructors, by conversion. This adds variants of
`Computed` with no step in binary. `IntegerLessOrEqual` is stated the
same way. `NaturalLess` and `IntegerLess` are read through their
definitions.

## The elaborator

The stage "a decided goal" goes in `settle`, after `hypothesis`, as one
more answer at that stage, so it adds no pass. It applies to an unknown
of role `Binder` or `Hole` whose type, under the refinement it was made
under, holds no unknown and is a goal form.

1. The hypotheses come from `Hypotheses`.
2. The kernel reads the goal and the hypotheses into a problem.
3. `luminus_decide` searches it.
4. A kernel rule writes the `decided` node.

A failure is reported as one of:

- LUS3001, with the counterexample over the atoms as written;
- LUS3008, where a monomial is in play and nothing was decided (its
  facts of products are phase 18);
- LUS9002, at a budget.

A hole whose type waits on an unknown is asked again at the end of the
definition, where `settle` runs with `at_last`.

## What the phase owes, and where each goes

**Done here:**

- The stage and the binder an operator owes.
- The 46 statements of the library that this fragment covers. The
  measure is the LUS2002 count of
  `luminus check --root std=library library/prelude.lus library/fixed_integers.lus`,
  46 today. The report lists each one left and what it waits for.
- A decided proof of an equation where `equation_in_scope` looks.
- A name that converts with a type of another head is kept where every
  question looks (`head_of`).
- The field whose function has its whole signature, left to its default
  (LUS2001).
- What `!=` needs that this phase can give. `decide_not` takes an
  `Objective(P)`, which phase 21 decides, so `!=` deciding two numbers
  waits for phase 21.

**Moved to phase 18**, to be decided with the rest of the arithmetic
there:

- Quotients and remainders by a literal or by a term.
- The facts of products.
- The rational sort and `Part`.
- The hypotheses the checker makes.
- The built-in facts of `natural(x)` and `integer(x)`.
- `size` and `align`.
- The steps of the contents, with `Full` and `Filled`.
- `Lexicographic` goals.
- The decision of the fixed integers on literals (`equation.rs`).
- The inferred measure (LUS5005).

The first eight are sections of Decided arithmetic that this phase
does not read. The decision on literals, the measure and
`CalledThroughNotKnown` (below) are features that use a decided hole;
they do not build it.

`CalledThroughNotKnown`, that what a binder its type calls through
ends, is not arithmetic. I take it at the end of this phase if the rest
is done, and move it to phase 18 otherwise.

## Tests

- `tests/arithmetic/`: goals that hold, counterexamples (LUS3001), each
  goal form, guarded facts, differences, a function-type goal, and
  `absurd()`.
- Oracle operators: change a multiplier of the certificate, drop a
  hypothesis, change the goal. Each is refused, with a reason in
  `refusals.rs`.
- `structure.rs`: the new recursions and constants.
- The library: the count of LUS2002 above.
