# Unit 25b: defaults and the holes before them

Plan of unit 25b while it runs. Branch `unit/25b-9tiw5y`.

## Where it starts

The two cases of unit 25 are two causes, not one, and neither is the
order of the stages.

| Row | Program | Today |
|-----|---------|-------|
| default after an open field | `tests/elaboration/default_after_open_field.lus` | LUS2022 "the default of a binder left out does not stand at this call" at the `.(` of an `Order` whose `irreflexive` is `function (a, less) { pick_irreflexive(item, less) }`, and again where a law is `function (..) { _ }` |
| decided law under a default | `tests/traits/default_reads_decided_law.lus` | LUS7001 `FunctionUnexpected` at an `Order` instance whose `from_less_or_equal` and `to_less_or_equal` are `_` and whose `decide_less_or_equal` comes from the default |
| `orders.lus` positional | `library/orders.lus`, `list` | the named `a = a, less = less` entries |
| numbers on the defaults | `prelude.lus` (`Natural`, `Integer`), `memory.lus` (`Part`) | `decide_less`, `decide_less_or_equal`, `decide_equal` given by name |

### Cause of the first: a default is written before what it reads is

`unify.rs`, `settle`, stage 4 solves the binder to its default at once
(`solve_to`). The default is a value at the arguments of the call, so it
reads the earlier fields: `decide_less` reads `irreflexive`, whose body
holds `?a` (the `a` of `list_less_is_irreflexive`, or a `_` law).
`?a` is fixed only at the end of the definition: by the last step of
unification (two stuck calls of `ListLess`, compared by their arguments),
or by the decision of a hole that waits. Reading the default applies
`irreflexive` to `(b, cast(..))`, so `?a` is read in an environment where
`less` holds a cast, no variable: no pattern, and quote answers
`Escape::Waits(?a)`. The stage takes that for "does not stand".

### Cause of the second: a decided proof read back writes a lambda where the kernel infers

Not the default's order. `decide_less_or_equal`'s default calls
`to_less_or_equal(a, b, function (below) { .. })`. That law is a `_`,
decided as the closed function `{ f: (a, b, no_less) -> LE(a, b) =
function (..) { decided<LE(a, b) | no_less> }; f(a, b, no_less) }`. The
default's body is evaluated: `f` is applied, and the `decided` value's
closure holds `no_less` = the lambda. Quote writes a `decided` value back
by its parts (`quote.rs`, `HeadShape::Decided`), so the hypothesis is
written as the lambda. The kernel infers each hypothesis
(`decided.rs`), and a function is only checked: `FunctionUnexpected`.
A hypothesis of a `decided` term is the one place the kernel infers that
evaluation never consumes, so any substitution of a proof that is a
function or a tuple reaches it; the default is only the first program
that did.

## Design

### 1. A default is the equation of its binder with its default

At the end of the statement, stage 4 states the equation `binder =
default` as a comparison (`compare`, `unify.rs`), where it solved the
binder before. A comparison that meets an unknown it cannot write
already waits on it (`solved_with` turns `Escape::Waits(u)` into
`Conversion::Stuck(u)`; `Waits::Comparison` hangs on `u`), is taken up
when `u` is solved (`drain`), and is asked at last when the definition
ends (`ask_at_last`). So:

- **What a default waits on**: the unknown its value reads that quote
  cannot write in the binder's scope, one at a time, as any comparison.
- **Who wakes it**: the solution of that unknown, by whatever stage:
  the last step of unification, a hole decided at the end, a later
  statement.
- **A field after it meanwhile**: a step that reads the binder waits on
  the binder's unknown, as on any unknown, and wakes when the equation
  solves it. Nothing new.
- **Nothing done twice**: the equation is taken up where it stopped,
  once for each unknown it waited on.

The meaning stays the rule of `language/syntax.md`, Defaults: the default
is put in at the end of the statement, where nothing fixed the binder,
and a later statement does not change it; only its writing waits. A
later statement that fixes the binder otherwise now meets the equation
(LUS2001), which is the rule. The binder is marked given its default
(`Purpose::Binder { default: None, defaulted: true }` or one variant),
so the end of the definition does not ask the table or a decider for it
again. What waits still at the end is LUS2002 for the oldest unknown
left, which is the one the default read: the message names the cause.
"Does not stand at this call" has no case left, since a default is
checked against its binder's type at its declaration; its arm goes.

### 2. A `decided` term states the type of each hypothesis

`Form::Decided { goal, hypotheses, types, certificate }`: each
hypothesis with its type, as a branch states the type of each of its
hypotheses. The kernel checks each hypothesis at its stated type and
reads the stated types (`decided.rs`); the evidence is the same. Quote
writes a `decided` value back with each type evaluated in its closure,
so a hypothesis that a substitution made a function or a tuple is
checked, not inferred. The writer (`closed_decided`) writes the type of
each hypothesis, which it has (`type_of_waiting` of a local or a field).
Touches: `luminus_terms` (`builder.rs`, `store.rs`, `form.rs`,
`block.rs`, `share.rs`), the kernel (`decided.rs`, `typing.rs`,
`level.rs`, `writer/writes.rs`, `writer/quote.rs`), the printer, the
oracle's copy and mutants. Not a new mechanism: the shape of one term.

The other way weighed: quote writes a call of a proof function out of
scope unopened, with its type around the function. That changes every
call of a local function quote writes, to keep one form right; the
type stated changes only the form that is wrong.

### 3. A decision is the field of the instance

Met once the number instances read their decide fields from the
defaults: `decide(a < b)` at `Natural` was LUS7001 `Mismatch`, and
`match x < y { .Yes .. }` at `Integer` LUS2024. An operation is "the member
the field of the instance holds" (`operators.rs`, `held`), found by
`head_member`, which went through a `match` to its scrutinee: the
default `decide_less`, a `match` on `trichotomy(a, b)`, read as
`decide_order_of_natural`, of type `Comparison`. A value a `match` takes
apart calls no member, so `head_member` stops there. Where a field
calls no member of its own, the decision is the field of the instance
(`Decides::Field`): `decide.rs` applies the instance to its keys, takes
the field and applies it to the operands; an operator calls the field
of the instance with its binders left out (`Callee::Field`). The member
stays the reading where the field is a call of one, so the terms of
every other instance are written as before.

### 4. The library

`orders.lus`, `list`: `list_less_is_irreflexive(item, less)`,
`list_less_is_transitive(item, ab, bc)`, `list_trichotomy(item)`. The
`Order` instances of `Natural`, `Integer` and `Part` drop the three
decide fields, read from the trait's defaults. Their `decide_natural_*`
and `decide_integer_*` stay where a role or a caller reads them.

## How others do it

- **Lean 4** fills an `optParam` default at once, in `elabAppArgs`, as
  the default instantiated at the earlier arguments: a term that may hold
  metavariables, since a metavariable read under another local context
  is a delayed assignment, written later. An `autoParam` is a synthetic
  opaque metavariable whose tactic runs at the end
  (`synthesizeSyntheticMVars`); an instance is synthesized when its type
  allows, postponed otherwise, and a `default_instance` is tried only when
  nothing else makes progress. Ours keeps Lean's meaning (the default is
  given at the call's end) and replaces the delayed assignment by the
  comparison that waits, since a term of ours holds no unknown under a
  substitution that is no renaming. Cost per call: one comparison; a
  retry for each unknown it waited on.
- **Agda** has no default arguments. Implicit arguments are
  metavariables solved by unification; an instance argument is a
  `FindInstance` constraint postponed while its type is blocked on a
  metavariable and woken when that metavariable is solved; what is left
  is reported at the end of the declaration. The wake on the blocking
  metavariable is the list of `unknowns.rs`, which a default now joins.
- **Rust** never used a function's default type parameters for
  inference: `default_type_parameter_fallback` was removed unstabilized,
  because a default applied while other obligations were open fixed types
  that later code would have fixed otherwise. Its integer and diverging
  fallbacks run once, after `select_obligations_where_possible`, last.
  Ours keeps the default last among the stages of its statement, as
  Rust's fallback is last; what moves is only the writing.

## On `main`, what this stands on

- `luminus_elaborator/src/unify.rs`: `settle`, `compare`, `drain`,
  `ask_at_last`, `finish`.
- `luminus_elaborator/src/unknowns.rs`: `Purpose::Binder`,
  `Waits::Comparison`.
- `luminus_kernel/src/writer/quote.rs`: `Escape::Waits`, the arm of a
  `decided` head; `writer/writes.rs`: `closed_decided`.
- `luminus_kernel/src/rules/decided.rs`: the rule of a `decided` term.

What others call that changes shape: `TermBuilder::decided` and
`Form::Decided` take the types of the hypotheses; `Check::decided` checks
each hypothesis at its type; `DecidedPart` and `Proof::decided` carry the
type each hypothesis was read at, which both makers (`decided.rs`,
`judgment.rs`) already held. `operators::decision_by_head` and
`negated_equality` give a `Decides`, and `decide::Head::Decided` holds
one. `Check::unknown_read_here` and `Check::applied_to` are new in the
writer.
