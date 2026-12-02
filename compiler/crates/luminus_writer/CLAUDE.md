# The writer

The fifth layer of the rules (`compiler/architecture.md`, Who runs the
rules): what writes for whoever proposes. It keeps no state of its own:
it writes through the rules beneath and makes no `Typed` but by them,
so "the writer writes terms, the rules type them" holds by the boundary
of this crate.

It depends on `luminus_typing` (the layer beneath), `luminus_count`,
`luminus_conversion`, `luminus_work`, `luminus_values`,
`luminus_levels`, `luminus_terms` and `luminus_structures`. It knows
nothing of the end of a statement or of a block, or of admission:
those are `luminus_rules`'.

- `layer.rs` is the check at this layer (`Writing`), which holds the
  layer of typing and nothing of its own, and makes the layers of a
  check that asks of blocks that stood (`Writing::asking`).
- `for_rules.rs` is what this layer offers the layers above it and no
  one else (`WritingForRules`): a trait that `luminus_rules` does not re-export,
  so whoever drives the rules cannot name it. A public method of
  `Writing` is one a driver may call: a rule it runs, or a read that
  makes nothing. A method only the layers above call is private to
  this crate and offered through the trait.
- `writes.rs` is the solution of an unknown, a statement reserved in
  front and settled, and a binding whose value is decided late.
- `proof.rs` writes a proof a proposer found as the solution of a hole.
- `applied.rs` is the rule of a call run over values, the one way a
  proposer applies a member, a function value or a function a record
  holds to values, and gives a record, a tuple or a constructor, its
  fields one at a time (`RecordFields`).
- `rule_stands.rs` is whether a lemma states a rule (LUS2051), which
  the admission of its block asks once the block is frozen
  (`luminus_rules`, `admitted.rs`).
