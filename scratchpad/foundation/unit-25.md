# Unit 25: instances and operators

The plan of unit 25 while it runs (`units.md`). Rows: a1.15, a5.21 to
a5.24, a3.10, a3.11, a3.13, a3.14.

## What exists, and what it stands on

- `attributes.rs`: `instance` is read for its place and arguments, then
  LUS9004. It becomes `Reading::Instance`.
- `roles.rs`: the instances of the numbers are roles (`OrderOfNatural`,
  `AdditionOfFixedInteger`, ...), each with its own variant.
- `operators.rs`: three tables keyed by `Domain` (`row`, `instance`,
  `decision`), a closed `Trait` enum of the eight traits of the prelude,
  and `from_table`, the stage of `unify.rs` that fills a binder of one of
  those traits at a number.
- `names.rs`: `Names` per module, `Program::home(block)` the module of a
  block, and `Program::rules(head)`: the rules on a head are read in the
  one module that may state them. The table follows the same pattern.
- `run.rs` / `admit.rs`: `Run::stated(Stating, block, member)`, answered
  by the elaborator from `Names::stated` and by the oracle from the
  block's `mentions`.

## The design

### The table: two lookups, coherent by the module graph

**Key.** An instance is a member whose type, after the binders of a
function type, is `T(X, ...)`, with `T` a declared former (the trait or
judgment) and `X` a type whose head is a declared former `F`. Its slot
is `(T, F)`, each a `Symbol` (the block's address and the member).

**Where it is held.** Each module's `Names` holds
`instances: HashMap<(Symbol, Symbol), Slot>`, filled as its blocks are
admitted, in the order of the blocks: an instance is in the table from
the statement after it, as a name is in scope. `Slot` is
`Declared(block, member)` or `Failed(statement)`. The lookup of
`(T, F)` reads the module in work, then `Program::home(T)` and
`Program::home(F)`: three hash lookups, whatever the run holds.

**Coherence.** The declaration must stand in the module of `T` or of
`F` (LUS1015 otherwise: the semantic half of the attribute's place).
Modules form no cycle, so only the one of the two that reaches the
other can name both, and each slot has at most one module that may
fill it. A second declaration of a slot in that module is LUS1007. So
the table is global with no global structure, and no run-wide check.

What was weighed:
- **Rust** (orphan rule, overlap check). The orphan rule is what we
  take. Rust needs an overlap check across impls because an impl may be
  at a type with variables (`impl<T> Show for Vec<T>` beside
  `impl Show for Vec<u8>`); a slot keyed by the former alone has no
  overlap to check: the whole former is one slot.
- **Haskell**: orphan instances are allowed with a warning, and coherence
  is lost when two orphans meet in one program. Refused here: the rule
  says one instance per slot is decided by the module graph.
- **Lean**: a discrimination tree over the instance's type, with
  priorities, backtracking and tabled resolution (Selsam et al., *Tabled
  Typeclass Resolution*, 2020). It pays for overlapping instances and
  for search; the rule here is one candidate per key, so the
  discrimination tree collapses to its first level, a hash of the head,
  and there is nothing to backtrack or table.

**The search ends.** One candidate per slot, so a lookup is O(1) and
resolution never backtracks. An instance that is a function, `function
(T: Type, objective: Objective(T)) -> Objective(F(T))`, is applied with
each binder left out: the result type fixes the binders it mentions by
unification, and each premise is a new hole that the end of the
statement fills again, one link further down the chain of its goal.

How the chain ends. One candidate per slot makes resolution
deterministic: the chain from a hole is one path of goals, and a goal
met again on it loops for certain. So a goal that repeats one of its
ancestors is refused as a cycle (LUS2001), and a chain that grows stops
at the budget of steps, which only refuses (`errors.md`, Limits;
`budget(n)` raises it): each link is a lookup and a comparison, which
spend steps. The kernel's walk of a judgment ends the premises of a
former the same way, at a bound that only refuses (`judgment.rs`).

Weighed:
- **Paterson's conditions** (GHC's rule without `UndecidableInstances`):
  each premise strictly smaller than the head. They refuse chains that
  end: `DecidableOrder(FixedInteger(s, w))` with a premise
  `Order(FixedInteger(s, w))` (same size, another trait, whose instance
  has no premise), `Shown(Tree(T))` with a premise `Shown(List(T))`, and
  a premise through a type function. Those are ordinary programs, and
  the first is the library's own shape, so the cut would refuse what the
  theory allows, which comes first (`README.md`).
- **A measure, as for a function that calls itself.** The chain is a
  recursion on types, but a measure on a type has no rule in the
  language, and it would refuse the same equal-size premises unless it
  were a size-change graph over every module's slots. The cost of that
  graph is paid by every declaration, for the rare chain that does not
  end.
- **Lean's tabled resolution** (Selsam et al. 2020) keeps a table of
  goals so that a cycle among *several* candidates terminates. With one
  candidate per slot there is nothing to table: a repeated goal is a
  certain loop, so it is refused, and a growing chain is stopped at the
  bound, as Lean stops at `synthInstance.maxHeartbeats` and Rust at
  `recursion_limit`.

So every program whose chain ends within the bound is accepted, and no
answer depends on the bound: at it the compiler says it stopped.

**Where the hole is filled.** The stage stays where `from_table` is in
`unify.rs`: after unification, before a hypothesis and a default. A head
still open waits, and the end of the definition asks again (a5.22).

**A failed instance.** Its slot is `Failed`. A hole that finds a failed
slot rests on that definition (`language/errors.md`, What a run
reports: listed as `not checked: M.NAME (mentions instance)`), and no
later stage takes it. Weighed: if a hypothesis in scope or the binder's
default then filled the hole, the program would run another instance
than the one it declared, a change of meaning. Holding the slot stops
that. A failed instance keeps its declared type, so its slot is known;
one whose type itself failed has no slot, and a hole that finds nothing
in a module holding such an instance rests on it too.

**Cost.** Time: a lookup is three hash lookups; filling a hole is one
application and one unification of its result type. Space: one entry
per instance in the module that declares it.

### For units 19, 20 and 26: the shape they call

- Elaborator: `Elaboration::instance(trait_: Symbol, former: Symbol) ->
  Slot` (`operators.rs`), with `Slot::{Declared(&Arc<Block>, Member),
  Failed(..), Absent}`.
- Kernel: `Run::stated(Stating::Instance(Judgment), former_block,
  former_member) -> Option<Term>`, a mention of the instance of the
  judgment at the former, stated by the block that read it, as every
  other `Stating`; the oracle answers from the block's `mentions`.
  `Judgment` moves to `luminus_terms` so a `Stating` can carry it (units
  19 and 20 add `Plain`, `OneValue`, `NoMask`, unit 26 `Fractional`).
  `Check::instance(judgment, former) -> Result<Option<Value>, Wrong>`
  types the mention and checks that its result is `J(F(...))`. An
  instance assumed by an `external` is answered the same way: its
  mention, opaque, whose type the walk reads for its premises. The
  kernel checks the type, not that it is *the* instance: any value of
  `Objective(F(...))` proves the property, and which one the table holds
  is a question of meaning, the elaborator's.

### Operators read the instance

- `Trait` and `instance` go: every former with a slot is of the table.
  The instances of the library are `#[instance]` and lose their roles.
- `row` goes: an operator at `T` looks up the instance of its trait at
  the head of `T` and writes the definition its field holds there: the
  field's value applied to the operands, read to the call of a member
  (`natural_sum(a, b)`), which the deciders and the printer read as
  today. Read once per instance and field and kept beside the slot.
- `decision` goes: a comparison that decides reads the decision field of
  the instance of `DecidableOrder` or `DecidableEquality`. The library's
  `DecidableOrder` gets a decision of `Less` and of `LessOrEqual` as
  fields, so `a < b` at `u8` stays one instruction.
- Where an operator stands: erased (class `ghost`, or nothing runs), or
  the field computes to an instruction (`Known::Instruction`). Otherwise
  LUS2016 with the fix `instance.field(a = a, b = b)` (a3.11, a5.24).
  No instance at the type: LUS2001; `==` at a type with no
  `DecidableEquality` where code runs: LUS2016 (a3.10).
- Floats and addresses stay as `values.md` says: what no instance says.
- `decide(P)`: reads the head of `P` and gives the decision field of the
  instance at the operands' type, `decide_not` of `Not(Q)`, unfolding a
  definition; a `decide` in scope is called as it is (a3.13, a3.14).
- The printer writes an operator where the call is the member an
  operator trait's field holds at that instance (`operator_of` reads the
  slot's fields, not the role list).

## Where it stands

Built, with every row's program in `tests/` (`traits/instances.lus`,
`traits/instance_errors.lus`, `traits/operators.lus`,
`traits/judgments.lus`, `operators/decide.lus`, `modules/instances/`):
the table, its stage asked first wherever a hole is decided, LUS1007 and
the orphan rule, the chain of premises, a failed instance's slot,
LUS2016 with its fix, `decide(P)` (`decide.rs`, shared with unit 24),
`Known::Instance` and `Check::instance_at`. The closed `Trait` table and
`instance` left `operators.rs`, and the 32 instance roles left
`roles.rs`.

Left: `row` and `decision` in `operators.rs`, which still name the
operation at a number by a role. The instance's field cannot stand for
them until the library's traits change:
- `order_of_fixed_integer` gives `Less` as the prelude's generic `Less`,
  which reads the instance itself: read as a field, it loops;
- `DecidableOrder` has no decision of `<` or `<=`, only `decide`, a
  `Comparison`, so `a < b` at `u8` would be two instructions and a
  `match`;
- `DecidableOrder` is a `free type` over a `free Type`, so the `Natural`,
  the `Integer` and `Part`, whose decisions are ghost, have none;
- each trait of arithmetic needs its `Gives` (decision 1.6) for an
  operator of the machine to give `(r, same)` from the field;
- the printer reads the operator of a call by its role (`operator_of`).
