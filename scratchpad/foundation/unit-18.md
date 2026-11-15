# Unit 18: deciders

Rows: a6.1 (`one_constructor`), a6.2 (`contradiction`), a2.8
(`match_contradiction`), a6.13 (`filled`, with `solid_linear` and
`solid_array` inside it); from #965 `decided_hole_hypothesis_of_branch`
and `objective_under_refinement`; from unit 11 the cut below an
attempt's mark; LUS2053 read off the same table of deciders.

## What stands on main and is used

- Elab `unify.rs`: `settle_statement`, `settle`, `finish`, `drain`,
  `Own` and `in_own_scope`, `Hypotheses` (`facts_of_head`,
  `hypotheses_in_scope`, `never_built_here`), `Waits::Decision`.
- Elab `decided.rs` (arithmetic, `Kept` hypotheses of a hole that waits,
  `danger`, `read_locals`), `judgment.rs`, `equality.rs` (`decided`,
  `contradicted`, `refuted_by_scope`), `contents.rs` (`full`, `filled`),
  `valid.rs` (`valid`, `kept`), `statements.rs` (`refuted_body`).
- Elab `roles.rs`: `Role`, `Elaboration::role`. Unit 17's registry.
- Elab `unknowns.rs` `Mark`, `elaboration.rs` `attempt`/`keep`/`give_up`
  (unit 11).
- Kernel `writer/proof.rs`: `ProofPart`, `ProofStep`, `solve_proof`;
  `writer/writes.rs`: `solve_decided`, `solve_to`; `shape.rs`: `unfold`.

## The interface (what units 19, 20, 24, 27, 28, 30, 32, 48 call)

A new module, elab `deciders.rs`, holds the interface, the table and the
driver. `decided.rs` keeps only the arithmetic.

```rust
/// A goal as a decider sees it: the result where the goal is a function
/// type, its binders opened as hypotheses.
pub(crate) struct Goal<'g> { .. }
impl Goal<'_> {
    pub(crate) fn type_(&self) -> Value<Unknown>;     // what to prove
    pub(crate) fn at(&self) -> At;
    pub(crate) fn hole(&self) -> Unknown;              // what it stands in
    pub(crate) fn hypotheses(&self, check) -> Elab<Vec<(Value, Value)>>;
    pub(crate) fn facts_of_head(&self, check, head) -> Elab<Vec<Fact>>;
    /// A part of the goal decided under the same hypotheses, quietly.
    pub(crate) fn sub(&self, check, type_: Value<Unknown>) -> Elab<Answer>;
}

pub(crate) enum Answer {
    Proved(Proof),     // the term; the driver writes it
    Fails(Failure),    // the goal does not hold; the driver reports it
    NotMine,           // no goal of this decider
    Waits(Unknown),    // reads this unknown, not solved yet
}
pub(crate) struct Proof { steps: Vec<ProofStep>, result: ProofPart }
pub(crate) enum Failure { Refuted { code: Code, message: Message }, Stopped(Budget) }

pub(crate) type Decider = fn(&mut Ck<'_>, &Goal<'_>) -> Elab<Answer>;
```

A decider solves no unknown, reports no error and registers no wait: it
answers. A new decider is a function and a row of the table
`fn decider(role: Role) -> Option<Decider>`.

**The head.** The driver reads the goal's head a step at a time
(`Check::unfold`): a call of a member whose role has a decider is that
decider's, else it unfolds one step and reads again; a function type is
opened; a former is read by its role. `Filled(x)`, `Solid(T)`, `Not(P)`,
`a <= b` each find their decider before they compute away. This is
Lean's dispatch by head constant under reducible unfolding.

**The driver does once, for every decider:**
- stands under the refinement the hole was made under, in its own scope;
- opens a function type: its binders new variables, hypotheses of the
  result; the proof is written under them (`solve_proof`'s parameters);
- writes the proof through one kernel writer: `ProofPart` gains
  `Decided` (the arithmetic's and the judgments' term, closed as
  `solve_decided` closes it, which goes) and `Cast`;
- a proof that holds the hole is decided again without the hypotheses
  that hold it, and one that may come to holds it waits (`danger`, now
  read off any proof, not the arithmetic's alone);
- the wait: `Waits(on)`, or a failure where a hypothesis or the goal
  holds an unknown not solved, keeps the hypotheses and waits on it, and
  is asked again when it is solved and when the definition ends;
- a contradiction in scope decides any goal its decider did not prove:
  asked after `Fails`, and after `NotMine` at the end of the definition;
- the failure is reported at the end of the definition, or at once when
  nothing it reads waits.

The order of the stages is `settle`'s: one value, the table of
instances, a hypothesis, the decider of the head, one constructor, the
contradiction, the default.

**The deciders.** Arithmetic (the relations' roles and `Equal` at a
number), decided equality (`Equal`), the contradiction (`Empty`, and
after any decider), the judgments (`Objective`, `Splits`,
`Capturable`), `Lexicographic`, `Full`, `Filled`, `Valid`, `Kept`. One
constructor: a hole of a `type` of one constructor is that constructor,
each field a `sub` goal, the equations of its indices decided by
`Equal` and the constructor cast along them. The three result enums go.

## The rows

- a6.1: one constructor, its index equation decided, cast.
- a6.2: the contradiction decider (`Empty`): a hypothesis that is
  `Empty` or never built, the arithmetic refuting the hypotheses, and
  the closure with the differences too (now refused there). Asked after
  every decider.
- a2.8: an empty body is a hole only the contradiction decides, LUS2012
  otherwise; it replaces `refuted_body`, which read only a value never
  built.
- a6.13: `Filled` and `Solid` get their decider by role; `Solid(T)` is a
  function type the driver opens.
- LUS2053 asks the table whether a binder's head has a decider.

## From unit 11: the cut below a mark

`Unknowns` keeps the floor of the innermost attempt: `mark` raises it to
the unsettled count, `keep` and `give_up` restore it, and the end of a
statement cuts to `max(since, floor)`. A statement that began outside an
attempt leaves what the attempt made to the end outside it, which looks
at it again. So no cut below a mark can be made, whoever calls it.

## Where it stands

Built in one step on `unit/18-9vu93r`: the driver, the floor of the
mark, a6.1, a6.2, a2.8, a6.13 but `solid_linear`, LUS2053, and
`decided_hole_hypothesis_of_branch` (`tests/arithmetic/hypothesis_of_branch.lus`). Programs:
`tests/propositions/contradiction.lus`, `tests/propositions/one_constructor.lus`,
`tests/matching/contradiction.lus`, `tests/memory/filled.lus`.

Left, each said to the coordinator:

- `solid_linear` needs proof by cases (unit 24): `Filled(value)` at a
  variable of a `type` of two constructors computes to `FilledRep` stuck
  on a `match` over `rep(value)`.
- `in_hand` as the audit wrote it is an erased function, where nothing
  is in hand: refused, LUS4005. In a function that runs, `held` of an
  array parameter is not found either: `in_hand` is false of it, as the
  parameter is read through its cell.
- `objective_under_refinement` needs `std.atomic` of `library/`. Read
  against `library/`, its LUS2008 (empty message) is a refusal of the
  rule of the call to `at_objective`, not of a decider.
