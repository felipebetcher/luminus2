# Phase 18: decided arithmetic, second part

The plan, for the coordinator to read before anything is built.

## What the research found on the engine

`phases.md` asks for Pugh's mod-hat as a certificate step that brings
an unknown defined by an equation. Two things read in the sources
change that.

- **The certificate is complete already.** Sums with Chvátal–Gomory
  division refute every rational polyhedron with no whole point,
  bounded or not (Schrijver 1980), and `Split` takes any whole form.
  An unknown defined as a whole combination of others is a split or a
  division on that combination written in the old unknowns. Rocq's
  `ExProof` is not an elimination of an equation: `lia` emits it only
  to write an unknown of either sign as `z - t` (`ZMicromega.v`,
  `simplex.ml`, `eliminate_variable`). `lia` eliminates equations by
  integer combinations alone (`certificate.ml`, `reduction_equations`).
- **Eliminating equations does not make the search complete.** Three
  facts with no equation, every one already divided by its gcd, and
  unbounded along `(1, 1, 1)`, have no whole point:
  `-3x + 2y + z >= 1`, `y - z >= 0`, `2x - 3y + z >= -1`. Branch and
  bound on the unknowns never ends there: each split cuts a bounded
  slab, and the ray stays in some leaf. Mod-hat has nothing to act on.
  Lean's `omega` leaves out the dark and grey shadows and is
  incomplete. Z3 and cvc5 are incomplete on unbounded problems too.

**The complete search: Bromberger's reduction** ("A Reduction from
Unbounded Linear Mixed Arithmetic Problems into Bounded Problems",
IJCAR 2018, arXiv:1804.07703, read in full by the agent).

1. A direction `h` is bounded on the facts `Ax >= b` exactly when
   `Ax >= 0` implies `h·x = 0` (Lemma 19). The bounded facts are those
   in the span of the implicit equalities of the recession cone.
2. The facts of the unbounded directions are dropped. The bounded ones
   have a whole point exactly when the whole problem does (Corollary
   23). They are a subset of the facts, so their refutation is one of
   the problem.
3. The Hermite normal form of the bounded facts gives whole directions
   `y = V⁻¹x`, `V` unimodular. Branch and bound on those directions
   ends (Lemma 8, Corollary 9). A split on `y_j` is `Split` on the
   whole form `(V⁻¹x)_j`.
4. A whole point of the bounded part is taken back to one of the whole
   problem: fix the bounded `y`, and what is left is unbounded in every
   direction, so the unit cube test finds a whole point (Lemma 22).
   That point is the counterexample.

On the example, the cone is `t(1, 1, 1)`, the three facts are bounded,
`y - z` is fixed at 0 and `x - y` then has no whole value: a few
nodes, where branching on `x`, `y` and `z` never ends.

So the kernel gains nothing for completeness, and trusts nothing new.
The search changes where it splits: where the values are not whole,
on a fractional bounded direction, found from the facts in hand. The
present `lattice` step, the Hermite form of the equations in hand,
becomes the case of this where every bounded fact is tight. The cost
of finding the bounded directions is a simplex over the cone, run only
at a node whose values are not whole, which most goals never reach.
The tree has at most the product of the widths of the bounded
directions as leaves: finite, and exponential at worst, as the problem
is. `proofs.md` keeps its claim that the procedure is complete, and
then it is true.

## Parts

The phase owes thirteen items. As phase 16 was, it is cut into parts,
each committed whole, and this session builds part A.

**A. The engine and the readings of numbers.**

- The complete search, above. A test of `luminus_decide` on the
  example and on unbounded problems that do have a whole point (the
  counterexample is checked by `Problem::holds`).
- A `decided` term closed in every case. A local with a definition (a
  binding, a variable a branch defined) is written inside the closed
  function as a statement of a sequence, `function (a, m) { x: T = a +
  1; n: N = .Successor(m); decided }`, in the order of the scope, and
  what its value reads joins the locals the function is closed over.
  The kernel reads such a statement as a binding, as at the site, so
  both read one problem. The open form goes.
- Quotients and remainders, by a literal and by a term, as
  `proofs.md` gives them: one unknown `q` for each quotient and the
  remainder of the same operands, with its two facts, guarded by the
  sign of the divisor where it is a term (the divisor times `q` is then
  a product). `floored_quotient`, `modulo`, `integer_total_quotient`
  and `integer_total_remainder` are stated `Interpreted`, and checked
  by the reading at their constructors as the others are.
- `integer_minimum` and `integer_maximum` stated `Interpreted`, read
  as two guarded facts each.
- The facts of products: a new certificate step, `Multiply(f, g)`,
  derives the product of two facts in hand, each monomial of two
  unknowns or more an unknown of the product table, a new unknown
  where the table has none. The kernel checks it by multiplying two
  forms; it is sound because a product of naturals is one natural.
  The search adds the set `proofs.md` fixes, read off the problem,
  where the values break a product, then decides again. This is the
  `PsatzMulE` of Rocq's `nia` and the pairs of Lean's `nlinarith`,
  cut to the set `proofs.md` names.
- Library: `prelude.lus` 554 and 603, `memory.lus` 574 and 611 (a
  quotient), `rationals.lus` 862 (a product).

**B. What the checker states of fixed integers.**

- The built-in facts of `natural(x)` and `integer(x)`, and group 1 of
  the hypotheses the checker makes. Each is a made hypothesis with its
  proof, a call of a lemma of the library, which the block states
  among what it read (`Block::rules`), as the member that reads the
  number of a fixed integer is stated today: nothing is found by its
  name.
- A decision of the fixed integers on literals (`3 < 4` is `.Yes`), a
  checked form, and an equation read through `pattern` at a signed
  type (`equation.rs`).
- Library: `fixed_integers.lus` 807.

**C. `Lexicographic` goals and the inferred measure.**

- A `Lexicographic` goal decided as its two cases.
- The inferred measure (LUS5005, `values.md`, How it ends): the
  candidates, a fuel the checker writes, and calls that owe `m' < m`
  as decided holes. The call at `prelude.lus` 1703, whose `self` is
  read against the binders of a lambda, is a question of termination
  and goes here.
- Library: `prelude.lus` 1812.

**D. The rational sort and `Part`.** Unknowns of a second sort, of
either sign, and strict facts. The certificate's sum says whether it
is strict, and an end is a constant below zero, or zero and strict
(the check of Rocq's `check_inconsistent`). The sorts share no
unknown, so the problem keeps them apart. The open question is how a
function of `Part` is stated and checked: `Part` is a continued
fraction (`memory.lus`), so the reading at its constructors gives no
linear identity, as it does for the `Integer`. Part D starts with
that design, and `Part` lives in `std.memory`, which the compiler
reads only in part today.

## Moved out

- **`size` and `align`, the steps of the contents, `Full` and
  `Filled`, to phase 22.** Each reads a layout (`layout` is an
  `external` with no rule yet) or is asked by a read of memory, which
  phase 22 builds. Nothing in the library stops at them before
  `memory.lus`. Until then `size(T)` is an atom, as any stuck call is.
- **Group 2 of the hypotheses the checker makes, to phase 19.** It is
  the closure of Decided equality, which phase 19 builds.

## Defects met

**Conversion is not transitive through a number more than a value.**
Found where a closed `decided` term wrote a refined local as its value
(`prelude.lus` 557 is LUS2001 since part A reads quotients). With no hole
at all:

```
g = function (b: Natural) -> Natural { match b { .Zero { 0 } .Successor(d) { d } } };
p2 = function (w: Natural) -> Natural { match w { .Zero { 1 } .Successor(w1) { self(w1) + self(w1) } } };
e = function (v: Natural) -> Unit {
    r1: g(p2(v + 1)) == g(natural_sum(p2(v), p2(v))) = .Reflexivity;   // LUS2001
    .()
};
```

`g(p2(v + 1))` converts with `g(p2(.Successor(v)))`, and that with
`g(p2(v) + p2(v))`, but not with `g(natural_sum(p2(v), p2(v)))`. The two
stuck `match`es compared are of term #11 in two different `Block`
allocations (`compare_matches`, `same_term` false: `same_block` compares
`Arc` pointers), so they are compared as two terms and differ. The check
holds two allocations of one block, reached through two import slots of
the block in work. Not fixed in part A.
