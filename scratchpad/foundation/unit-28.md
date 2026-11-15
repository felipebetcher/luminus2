# Unit 28: shared equalities and inversion

Plan of unit 28 while it runs. Branch `unit/28-lowivm`.

## Where it starts

The rows' programs stand in `tests/`, failing as their rows say:

| Row | Program | Today |
|-----|---------|-------|
| a6.16 | `tests/equality/shared_with_arithmetic.lus` | LUS3001: `Equal(.Some(a), .Some(b + 1))` gives the arithmetic nothing |
| a6.16 | `tests/equality/shared_parts_in_constructor.lus` (#965) | LUS3002: two `Part` arguments are not asked of the arithmetic |
| a6.16 | `tests/equality/shared_through_call.lus` (#965) | LUS3001: `a == b` at `u64` does not reach `natural(a) == natural(b)` |
| a6.17 | `tests/equality/inversion.lus` | `own_function` passes by cases; `of_contents` and `to_contents` LUS3002 |
| a1.30 | `tests/elaboration/unify_inverts.lus` | LUS2002 on `code(?b)` against `.Successor(.Zero)` |
| a4.38 | `tests/memory/arrays.lus` (`listed`) | LUS2001 on a `List(u64)` where `Array(u64, 3)` is expected |
| a1.29 | `tests/elaboration/unify_pattern.lus` | LUS2002 on `?F(m)` against `.Successor(m)` |

What exists, and what I stand on:

- The closure, `luminus_decide/src/closure.rs`: Nieuwenhuis–Oliveras with
  a proof forest, constructors injective and disjoint, cycles, casts;
  `numbers_asked` names the pairs of number arguments that would make
  two calls one.
- Its reader and prover, `luminus_elaborator/src/equality.rs`. Today
  the closure asks the arithmetic about `numbers_asked` with the
  arithmetic alone (`closing`), and the arithmetic asks the closure once
  (`of_atoms`): an atom equal to an earlier atom or to a closed value, a
  call on closed arguments. That is one round each way, and only between
  atoms. So `a == b + 1` never reaches the arithmetic, since `b + 1` is no
  atom.
- The arithmetic, `decided.rs`, over the kernel's one reader
  (`luminus_kernel/src/rules/reading.rs`, `Reading`). It reads
  hypotheses as (proof, type) pairs, so an equation the closure gives it
  is a proof term, typed by the kernel.
- The driver and cases (`deciders.rs`, `cases.rs`): a decider that fails
  says what it read (`Failure::Refuted.read`), and cases split there first.
- The meeting of a part with its type (`expression.rs`, `checked`) and
  the list where an array is expected (`arrays.rs`).
- Unification (`unify.rs`): Miller's pattern rule for an unknown applied to
  nothing, read in another environment (`inverse`).

## Design

### 1. One reasoner: equalities shared until nothing is new

Nelson–Oppen with proofs. The two procedures stay two. One loop joins
them, in `equality.rs`, and both deciders call it: the decider of
`Equal` and `Empty`, and the arithmetic where it is not refuted alone.

- **Purification.** The closure already reads every term of a
  hypothesis as nodes. A node of a number type the arithmetic reads
  (`Natural`, `Integer`, `Part`, `Rational`) is a shared term. This holds
  whether the arithmetic reads it as an atom (`a`, `natural(a)`) or as a
  term over atoms (`b + 1`, `p + q`). No new name is made: the node is the
  name, and its value is the term the arithmetic reads.
- **Closure to arithmetic.** In each class, each shared term is stated
  equal to the first shared term of its class. Each statement is a hole
  the closure's explanation solves (`stated_equal`, as today). This
  replaces the "atoms only" rule of `of_atoms`.
- **Arithmetic to closure.** The pairs `numbers_asked` names: the number
  arguments of two calls that agree everywhere else. This is cvc5's care
  graph, so only pairs that can change the closure are asked. Each pair
  is decided with the hypotheses and the equations the closure stated
  in this loop, not with the arithmetic alone. An equation it proves is
  given to the closure with its `decided` term. `Part` positions count as
  numbers, which `Position::Compared { number }` misses today.
- **A call meets a constructor.** A call stuck on a `match` on an
  argument whose class holds a constructor, or a closed number, is equal
  to what the call computes to at that constructor. Its proof is the
  congruence written today by `on_closed`, which this generalises. That
  makes `to_contents` hold: `x == [a, b]` gives
  `contents(x) == [.Initialized(a), .Initialized(b)]`. Each (call, class)
  pair is asked once.
- **Fixpoint.** Each round merges at least one class or stops. So there
  are at most s rounds, s being the shared terms. A round costs one close
  of the closure plus one arithmetic search per pair asked. The budget of
  merges and that of pivots only refuse.
- **What it leaves.** Each equation exchanged is a proof term: an
  explanation of the closure, or a `decided` term whose certificate the
  kernel replays. The final proof names them. Nothing is searched again
  to check it.
- **Non-convexity.** The integers are not convex:
  `1 <= x <= 2, f(1) == a, f(2) == a` gives `f(x) == a` while implying
  neither `x == 1` nor `x == 2`.
  - A care pair the arithmetic neither proves equal nor apart goes in
    `Failure::Refuted` with what was read.
  - The stage of cases splits on it as `match decide(u == v)`. In `.Yes`
    the closure has the equation; in `.No` the arithmetic has the
    difference, and the loop runs again.
  - This is delayed theory combination (Bozzano et al. 2006). It is also
    the care-graph split of cvc5 (`combineTheories`) and what Z3's and
    `grind`'s model-based combination split on.
  - No model is taken. The model only orders the splits there, and here
    every branch must be proved.
  - Only care pairs matter for congruence, so this is complete for
    arithmetic with functions and constructors under the budget of the
    stage (`splits`). A program needing more branches is LUS9002.

Weighed against this (details from the research below):

- Shostak's method needs a solver and a canonizer per theory, and is not
  complete for arithmetic with uninterpreted functions without
  Nelson–Oppen around it.
- An e-graph with theory solvers attached (Z3, cvc5) is what this
  becomes, minus the model-based splits.
- Lean's `grind` joins its e-graph to cutsat and linarith. `omega` and
  `lia` do not combine: they treat `f(x)` as an atom, so `x == y` gives
  them nothing about `f(x) - f(y)`. Rocq's `congruence` does no
  arithmetic.

### 2. Inversion: a split whose other cases the closure refutes

- **The analysis.** A call stuck on a `match` on a value `s` is
  invertible when every case of `s` makes it compute to a value headed by
  a constructor, and no two cases give the same head. The kernel answers
  this. The cases come from the probe of `match` (`Check::probe`, which
  cases already use), and each case is computed to its weak head. This
  reads no syntax of the body. It covers a definition by `match` on one
  parameter, and more, since `s` may be any value.
- **One function for both users.** It returns, for a head, the case that
  gives it. Unification and the closure both call it.
- **In the closure.** Where an invertible call and a constructor of one
  of its heads meet in one class, the closure reports `s` as an
  inversion. The cases stage then splits on `s` first:
  - Each other case computes to another head, so disjointness refutes
    it at once. One branch lives, so the tree does not multiply.
  - Such a split is not subject to the rule that a field is split again
    only at another former. That rule exists to keep the tree finite; an
    inversion split consumes a constructor of the value it meets.
  - This is how `contents(x) == [.Initialized(a), .Initialized(b)]`
    gives `x == [a, b]`, three splits deep.
  - The proof is the `match`, written by cases as today.
  - Agda inverts in unification only. Lean's `grind` uses the equations
    of a definition by e-matching. Neither inverts in the proof of an
    equality, which is what the rule asks.
- **In unification.** `f(?s)` against a value headed by `C` solves `?s`
  to the constructor of the case that gives `C`, at new unknowns for its
  fields. Then the two are compared again, now that the call computes.
  This is Agda's injectivity analysis
  (`Agda.TypeChecking.Injectivity`), keyed by head.

### 3. `contents(items)` where a `List(Content(T))` is expected

- In `checked`, a `List(T)` found where a `List(Content(T))` or an
  erased `Array(T, n)` is expected is `contents(items)`, read by its role
  (`Role::Contents`, `memory.md` Arrays).
- The length an array owes steps by `contents_keep_length`, added to
  `contents.rs`, `length_step`.
- Unification inverts `contents(?x)` by part 2.

### 4. An unknown applied to distinct bound variables

- In `unify.rs`, `solved_with`: an unknown applied to a spine of
  distinct variables, none in its scope, against `t`, is solved to
  `function (y1, .., yn) { t }`, each variable named as its binder. This
  extends `inverse` from an environment to a spine: the same renaming,
  the same occurs check and the same pruning.
- Anything else waits, as today.
- Unit 16b builds open arguments as one pattern in the kernel's
  `given_last` and `fill`. I tell #1000 the shape before I write it.

### 5. What units 23, 24 and 27 left

- **The memo of decided equality** holds across the expansion of a
  record. Today a value read while a record expands is not kept, because
  it may read as a leaf there. The fix keys the memo by what the closure
  keys a term by (its value, whether it is read plain, and its type), plus
  the expansion's depth where the value read is a leaf of the record
  that reaches itself.
- **The closure reports what it read.** It puts its call nodes in
  `Failure::Refuted.read`, inversions first. Then cases walk no whole
  goal after the closure.
- **A cast that does not compute.** It becomes a node, the `cast` term
  read as its own head. Today `arguments_cast` gives up on it, so two
  calls of a variable of an indexed type are not proved equal.
- **An index of equations by their sides** (`casts.rs`,
  `equation_in_scope`). Each equation in scope is entered once by the
  weak head of each side, so a mismatch is a lookup.

## Mechanisms others call

| Mechanism | Where | Called by |
|-----------|-------|-----------|
| The loop of shared equalities | `equality.rs` | `decided.rs`, `equality.rs` |
| The inversion of a stuck call | kernel | `unify.rs`, `equality.rs`; later 29 (views), 30 |
| The pattern of an unknown applied to variables | `unify.rs` | 16b's open arguments |

## Where it stands

- Landed: the loop of shared equalities (a6.16 and both programs of
  #965).
- Built on the branch, all rows' programs passing: a call meets a
  constructor, the splits cases take first (inversions) and last (pairs
  of numbers neither equal nor apart), inversion in unification (a1.30),
  `contents(items)` (a4.38), an unknown applied to variables (a1.29), the
  closure's values in `read`, and the memo across an expansion.
- Left: the cast that does not compute as a node, and the index of
  equations by their sides (unit 27's two items).

## Library and model

- No new external.
- The library needs no change unless a program shows a lemma missing.
