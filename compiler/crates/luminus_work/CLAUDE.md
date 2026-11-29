# The work

The lowest layer of the rules (`compiler/architecture.md`, Who runs the
rules): the block in work and what every rule shares. It holds no rule
of typing, of conversion or of the count; the layers above, in
the other crates of the rules, hold this one beneath their own state
and reach it by dereference.

It depends on `luminus_terms`, `luminus_structures`, `luminus_levels`
and `luminus_values`, and knows nothing of what is above it: no
conversion, no count of uses, no `Typed`, no statement.

- `layer.rs` is the check at this layer (`Work`): the writer of the
  block in work, the machine of evaluation, the open entries, the
  attempts with their serials, the limits, what is in force (the rows and the rules of
  computation, made with the check) and the
  identity of the check, all private to this crate; its mark and
  rollback; and the traits every
  layer above implements, `Layer` (the layer of work beneath) and
  `Nesting` (a walk nested on the stack the check grows, a budget of
  steps aside), whose code is the upper layer's own, and those of the
  layers of the rules alone: the part of a checkpoint each holds
  (`CheckpointPart`) and what each gives back as its check ends
  (`Ends`), one name for each along the chain of layers.
- `for_rules.rs` is what this layer offers the layers above it and no
  one else (`WorkForRules`): a trait that `luminus_rules` does not re-export,
  so whoever drives the rules cannot name it. A public method of
  `Work` is one a driver may call: a rule it runs, or a read that
  makes nothing. A method only the layers above call is private to
  this crate and offered through the trait.
- `builder.rs` is the `Writer` of the block in work: the builder of its
  terms, where the writer stands, and the declarations it writes. Only
  this crate makes one (`Work::new`, `Work::over`), so a driver holds
  it only as a check lends it, by a shared reference. A
  declaration of a type a rule typed is written by `luminus_rules`
  (`Typing::write_declared` and the like), which hold the `Typed`.
- `entries.rs` is the table of the open entries: a row for each unknown
  with its type and its scope, the verdicts of the statements reserved
  in front, and its mark.
- `stated.rs` and `rules_in_force.rs` are the rows the library answers
  and the rules of computation in force, data the driver gives.
- `run.rs` is what a rule answers and refuses (`Wrong`, `Refusal`, the
  one alias of a rule's answer, `Rule`), the limits of a check and its
  tuning, and the spot the driver stands at.
- `certificate.rs` checks a certificate of decided arithmetic; it reads
  only `luminus_terms`.
