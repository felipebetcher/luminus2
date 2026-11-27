# Wave 3: the rules that still take their driver as a closure

Wave 2 made the rule of a call and of a tuple a value
(`luminus_kernel/src/rules/call.rs`, whose top says the pattern). This
note lists what is left, in two groups that two sessions can convert at
once: each group owns its kernel files and the elaborator's drivers of
its rules, and neither edits the other's.

## What the pattern gives every rule

Read `call.rs` first. What a converted rule reuses as it is:

- An enum of steps, each a value whose method takes it and gives the
  next step; the last step is the part typed. The rule's state is one
  box that each step holds, so a step moves an address. Measured on the
  call: moved whole (500 bytes), the state cost 0.7% of the base's
  instructions in the test profile; boxed, nothing to see. A rare step
  (`Waits`) is boxed on its own so the others stay small.
- A step enters the position of the part it asks before it answers, and
  takes the part only once its type is the one asked.
- A comparison: `Check::has_type_or_waits` gives `Compared::Waits` with
  the pairs and the two types; the rule answers
  `Waiting<U, S>`, where `S` is its own state at that step and
  implements `GoesOn` (sealed: add the rule's state to
  `undecided::sealed`). The driver answers `Waiting::answered` with what
  came of the pairs; the one place a fit refuses is `fitted_after`.
  Nothing a rule does before the comparison may need undoing: compare,
  then take, then log.
- The elaborator's driver is one loop per rule in the module of its
  walk, as `call.rs` (`driven`) is for the call: its blocked arm is
  `unify::undecided(check, waiting.blocked(), Some(waiting.comparison()))`
  then `waiting.answered`. The kernel's is a loop in `typing.rs` next to
  `infer`.
- A notification the rule gives its driver in the middle (a binder
  opened, an error to write) becomes part of the step that follows: the
  step carries the variable, or the refusal is the method's error.

## Group A: binders, functions, sequences and join points

Kernel files: `typing.rs` (but `call`/`tuple`, which are `call.rs`),
`join.rs`, `oracle/admit.rs`, `typed.rs` (`checked`). Elaborator:
`functions.rs`, `signatures.rs`, `statements.rs`, `front.rs`,
`loops.rs` (join points and labels), `tuples.rs` (`tuple_type`),
`definition.rs`, and `expression.rs` (`checked`, `check_against`).

- `function_type`, `function_type_levels`, `tuple_type`: a telescope of
  binders, each a `BinderPart` and a `DefaultPart`, with `bound`
  telling the driver the variable of each. Needs what `call` did not: a
  binder the writer opens stays open across the driver's walk of the
  next binder, so the step that asks it says the binders it opened; the
  result is asked under all of them, and they close in the last step.
  The default of a binder is a second part of the same binder: one step
  for the binder, one for its default.
- `function`, `function_of` (and `function_over`): the binders a source
  writes or leaves to the type (`Binds::Written` / `Stated`: two answer
  methods on one step), `entered` telling the driver each, then the
  body under them. The body's comparison is `part_at`; the kind of the
  function is logged as it stands and does not wait.
- `sequence` with `read_type`, `bind_type`, `bind_value`,
  `open_statement`, `sequence_ends`: the driver already holds the
  state (`Sequence`) and a token per statement (`Binding`). What is left
  is the closure of `read_type` and `bind_type` (the declared type of a
  statement) and the comparisons of `bind_value` (`value_at`) and
  `sequence_ends` (`part_at`). The sequence must stay a loop over one
  frame: the per-statement value is the step, and the `Sequence` stays
  the driver's, as now; nothing nests per statement.
- `join_begins`, `label_begins`, `label_ends`: a body or an entry asked
  under the join point's binders; `label_begins` compares by
  `fits_kept`.
- `declared_type`, `body_of` (`oracle/admit.rs`): the rules of a
  declaration, driven by the elaborator (`definition.rs`).
- `Check::checked`: the one rule of a part found where a type is asked.
  It is a single step (compare, give the part at the type or
  `Mismatched`), called by nearly every driver through
  `expression::checked`. Its value form changes `expression::checked`
  alone, which then answers `Waits` itself; group B's drivers call that
  wrapper and need no change.

## Group B: `match`, casts, cells, decisions, and the walks apart

Kernel files: `matching.rs`, `equality.rs`, `cells.rs`, `decided.rs`,
`count.rs` (the brackets below), `typed.rs` (`walked_apart` only),
`writer/search.rs`. Elaborator: `rows.rs`, `cases.rs`, `casts.rs`,
`equality.rs`, `cells.rs`, `places.rs`, `pieces.rs`, `arrays.rs`,
`decide.rs`, `meetings.rs`, and the call sites of the brackets.

- `eliminate` and `take_statement`: five closures (`motive`,
  `hypothesis`, `branch`, `missing`, `respects`). Needs what `call` did
  not: a branch is walked under a refinement the rule puts in force for
  the extent of the branch and takes back after, so the step that asks
  a branch holds the refinement in force while the driver walks, and
  the next step ends it; the elaborator takes up work left under a
  branch under it (`architecture.md`, A match). `missing` makes the
  driver's error: it becomes the refusal of the step, with the
  constructor. `take_statement` compares by `fits_kept`, and the
  unification of indices asks conversion alone (no hand-on).
- `cast` and `ap`: four closures each, each part at a type the earlier
  parts fix. The family of a cast stands where nothing is counted three
  times (`luminus_elaborator/src/casts.rs` keeps it in a
  `OnceLock<Walked>` to cross the closures): with steps, the driver
  holds the `Typed` and gives it again (`Check::again`).
- `cells.rs`: `field_address`, `cut`, `mend`, `list`, `array`, `sized`,
  each part at a type the rule states, compared by `fits` and
  `part_at`.
- `decided`: one closure.
- The brackets of the count: `walked_apart` (`typed.rs`), `apart`,
  `aside`, `in_front`, `resume`, `computed`, `definition`,
  `definition_walked` (`count.rs`), `found_at` and `as_at`
  (`writer/search.rs`). They are no rules with premises: each lets the
  driver walk inside a position of the log. A bracket becomes a begin
  that gives a token and an end that takes it with the part. They are
  called in some twenty-five files of the elaborator, each a line; this
  group edits those lines and group A leaves them as they are.

## What goes once both groups land

- `Run::undecided` and `handed_on`, and `has_type`, `has_type_kept`,
  `fits_kept` with them: today they are reached from `fits` (admit,
  cells), `fits_kept` (`label_begins`, `take_statement`), `part_at` and
  `value_at` (`bind_value`, `sequence_ends`, the binders of a function
  type, the body of a function, join points, `ap`, cells, `eliminate`),
  `convert` (`rule_stands`, copies, the levels of `equality.rs` and
  `matching.rs`), `checked`, and the proposer's `give_fitted` and
  `applied` (`writer/applied.rs`). A question that solves nothing stays
  conversion alone.
- `Walked`, `Typed::walked` and `Typed::kept`, and the marker that makes
  `Typed` and `Subject` not `Send`: they exist so that a closure the
  rule calls cannot hold a part walked before its position. Once no
  rule calls a closure, `take` (`Misplaced`) is the guard, as it is for
  the call now.
- `Check::given_last` takes the elaborator's test of a fact as a
  closure (`searched`). It is a question asked before the rule, not a
  step, but it is a call up: it can take, for each binder, whether the
  driver searches its type, which the elaborator finds by the telescope
  it already walks.

## Weighed in wave 2, for the next waves to read

- The value moves between steps by value, so the rule's state is one
  box. Owned values with no borrow keep the order in the types (a part
  from one call cannot be given to another) and let a driver keep a
  rule that waits; a state the driver holds behind `&mut`, with thin
  tokens, would cost no box but lets a token meet the wrong state.
- The elaborator answers a blocked step at once: it solves from the
  pairs and keeps what waits as a comparison, as `Run::undecided` did.
  It never keeps the rule itself waiting. A rule that cannot start
  until a type is known (a lambda against an unknown type) waits before
  its first step, as `walk.rs` keeps a step today.
- A comparison kept to wait still holds the two types whole and is
  asked whole when woken (wave 1's open item); `Waiting` hands the
  pairs too, so that can change in the driver alone.
