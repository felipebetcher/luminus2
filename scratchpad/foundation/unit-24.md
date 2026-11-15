# Unit 24: cases and disjunction

Branch `unit/24-emig81`. Rows: a6.3 (`a6/p2/cases.lus`), a6.4
(`a6/p2/disjunction.lus`), a6.13 `solid_linear` (`a6/p2/filled.lus`), and
from unit 21 the laws of the order of views and `pending_pair`,
`released_pair` of `library/atomic.lus`, which `tests/std/atomic.lus`
leaves out today (or which check in `library/` once 51a lands).

## What exists, and what is wrong with it

- `deciders.rs` (unit 18): one driver; a decider answers
  `Proved | Fails | NotMine | Waits`. The contradiction is asked after a
  failure, and the driver writes each proof to the hole itself
  (`written`), so nothing can decide a goal under a branch: the branch's
  fields are not in the hole's scope.
- `equality.rs`: the only split that exists, inside the congruence
  closure, for a goal `Empty` only (`by_cases`, `split_variable`,
  `generalized`, `waited_on`). It splits a variable of a `type` with no
  index, or takes a value over by a variable (Lean's `split`), with
  `Limits::splits` as a budget. A second split for arithmetic or `Filled`
  beside it would be a second copy of one rule.
- `decided.rs`, `lexicographic`: each case of `Lexicographic` tried alone.
  `either` (a6.4) needs both together.
- Kernel: `Check::probe` / `unprobe` (which constructors fit, by the
  unification of `match`, indices included), `over_variable`,
  `ProofPart::Cases` (the `match` on a variable, motive read under the
  refinement), `ProofPart::Function` / `Apply`.

## The design

### 1. The driver gives a proof; it writes once

`run` splits in two: `proved(check, &Goal) -> Answer`, which asks the
decider of the head, then the contradiction, then cases, and returns a
`Proof` (parts, nothing written); and the writing at the top, once
(`written`, the occurs check, the wait). The contradiction returns its
`NoBranch` part instead of writing it. A goal in a branch is a `Goal`
whose hypotheses are given (`Goal::given`, which exists for a hole that
waited) and whose parameters are those of the goal it came from: the
same type, a part of the proof, never a hole of its own. This is the
structure a split needs: only the top of a proof has a hole.

### 2. Cases, one stage of the driver (`cases.rs`)

Where the decider of the head and the contradiction did not prove a
goal, and the goal or a hypothesis waits on a `match`:

- **Which `match`.** One walk over the goal and the hypotheses, each
  part at its weak head, each value once (memo by value, so a term two
  places share is read once, as the reading does), not under a binder:
  the scrutinee of each `match` a neutral waits on, innermost first.
  The first variable is split; else the first other value is taken over
  by a variable (`generalized`, moved from `equality.rs`) and that is
  split.
- **The split.** For each constructor of the former of its type, the
  probe: one that does not fit has no branch, so an indexed type splits
  by the unification of `match`. In each branch the whole question is
  asked again (`proved`): decider, contradiction, cases. The term is
  `ProofPart::Cases`.
- **What is split again.** A variable a split made (a field) is split
  again only at a former none of the splits it comes from had. So
  `power_of_two(x)` splits `x` once and not `x - 1` after it, and every
  search ends without the budget (proofs.md, Cases, gets the sentence).
  This is the rule of SMT datatype solvers, which split only terms of
  the problem, and the line between Lean's `cases` and `induction`. A
  deeper case is written by hand: a `match` in the source gives fields
  no split made.
- **Cut.** The decider is asked at every node before it splits (DPLL's
  check of a partial assignment): a split goes on only in a branch that
  fails. A branch that fails after its own splits fails the goal. A
  branch whose hypotheses contradict closes there.
- **The budget.** `Limits::splits` counts branches over the whole tree:
  passed, LUS9002 (a limit only refuses).

The closure loses its own split (`cases` parameter, `by_cases`,
`split_variable`, `waited_on`): `Empty` is a goal like any other.

### 3. Disjunction (`deciders.rs`, after one constructor)

A goal of a `type` of two constructors or more whose fields are each a
goal form (`answers`, or a goal of arithmetic). `Lexicographic` and `Or`
are such goals, so `decided::lexicographic` goes and `Lexicographic`
leaves the table.

- Each case alone first, in order: where the hypotheses prove its fields,
  the term is that constructor.
- Else the hypotheses with every case negated together: the term is
  `match` on the decision of the first case: `.Yes(p)` is that case,
  `.No(n)` the rest decided with `n` among the hypotheses, down to the
  last case, decided with every refutation before it. One refutation in
  the last case, so a disjunction of k cases costs k searches, not a
  product. Lean's `omega` does this: it negates the goal and refutes the
  conjunction of the negated cases.
- **The decision of a case** is the decision of its head by the table
  (`operators.rs`, `decision`), and of a record of goals the decisions
  of its fields in turn. A case with no decision is put last. This is
  the reading of `decide(P)` (unit 25), so it is written once as
  `operators::decision_of(check, P)` and `decide(P)` calls it.

## What I weighed

- **DPLL(T) / CDCL (Z3, cvc5).** Splits on literals, the theory asked of
  each partial assignment, conflicts learned as clauses with
  backjumping; datatypes split lazily, `is-C(t)` only for terms in the
  problem. The proof is a resolution DAG with a certificate per theory
  lemma (Alethe's `la_generic` with Farkas coefficients). Taken: lazy
  splitting with the decider at each node, splitting only the problem's
  terms. Not taken now: learning. A learned clause here is a lemma bound
  before the `match` and used in several branches; it pays where
  siblings repeat one conflict, and the refinement acts by computation,
  so which branch "used" the split is not read off a certificate. The
  measure below says whether it is needed.
- **Lean `omega`.** Refutes the negation of the goal; a disjunction in the
  goal becomes a conjunction of negations, so no split. Splits `∨` in
  hypotheses and the facts of `-`, `/`, `%` lazily, only where the
  problem without them is not refuted. Term: `Decidable.byCases` / `Or.elim`
  with a linear combination at each leaf. Taken for the disjunction.
- **Lean `split` / `cases`.** Generalizes the discriminant of a `match`
  and splits one level; recursion is the user's. Taken (`generalized`
  already does it) with the rule of what is split again.
- **Rocq `lia`.** The goal and hypotheses to CNF, one Positivstellensatz
  certificate per clause, checked by computation (`ZTautoChecker`). The
  same certificate shape as ours: a tree of cases with a `decided` leaf
  each, checked by lookups.

## Cost

Time: the walk, O(the distinct values of the goal and hypotheses read);
then one decider per node of the tree, nodes at most `splits`. Space: the
proof tree. The worst case is a product over independent stuck `match`es
all needed: ten of two constructors is 1024 leaves. I measure it with a
program of ten, and report it with what cuts it. The cut I expect to need
is per scrutinee: split each `match` alone and keep what holds in every
branch as a fact proved by cases (the bounds of an atom), then one search;
linear where the facts suffice, the product only where not.

## Shapes others call

- `deciders::proved(check, &Goal) -> Elab<Answer>`; a decider may ask a
  part of its goal under more hypotheses (`Goal::within`), as a part of
  the proof. Units 27, 30, 32: a decider that answers `Fails` gets cases
  and the contradiction for nothing.
- `operators::decision_of(check, P) -> Elab<Option<Value>>`: unit 25's
  `decide(P)`.
- `equality::closure(check, goal)`: no `cases` argument.

## Text

`language/proofs.md`, Decided holes, Cases: what is split again, and the
budget; Disjunction: the decision of a case and a case with none.
