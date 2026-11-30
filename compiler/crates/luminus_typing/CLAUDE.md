# Typing

The fourth layer of the rules (`compiler/architecture.md`, Who runs the
rules): every rule of a form, each written once, and what crosses
between a rule and its driver. A rule of typing owns the order of its
steps and its checks, and is given each part by whoever drives it: the
driver of a finished term here (`forms.rs`, `infer` and `check`), or a
checker.

It depends on `luminus_count` (the layer beneath, where the rules log
what they know), `luminus_conversion`, `luminus_work`, `luminus_values`,
`luminus_levels`, `luminus_terms` and `luminus_structures`. It knows
nothing of the writer above it, of the end of a statement or of a
block, or of admission: those are `luminus_rules`'.

**The seal.** A part a rule typed is a `Typed`, a type a rule asks a
part at an `Expected`, and each rule that is a value has its steps.
Their fields and their makers (`Typing::typed`, `part_now`,
`given_back`, `expected`, `Expected::of`) are private to this crate,
and the trait a rule goes on by (`GoesOn`) is sealed: a crate above has
one only from a rule of this crate, and reads it through accessors
that make nothing (`Typed::term`, `type_`, `attempt`, `refined`,
`environment`).

- `layer.rs` is the check at this layer (`Typing`): what each binding
  holds and leans on (`memos.rs`), the bodies in work and the mentions
  termination logs (`termination.rs`), the comparisons owed
  (`owed.rs`), the levels of the fields of a constructor typed, the
  `type` whose class waits and the formers owed to the end of the
  block; the checkpoint of the whole check.
- `for_rules.rs` is what this layer offers the layers above it and no
  one else (`TypingForRules`): a trait that `luminus_rules` does not re-export,
  so whoever drives the rules cannot name it. A public method of
  `Typing` is one a driver may call: a rule it runs, or a read that
  makes nothing. A method only the layers above call is private to
  this crate and offered through the trait.
- `typed.rs`, `in_attempt.rs`, `waiting.rs`, `brackets.rs`: `Typed`
  and `Expected`, a step of a rule and a sequence open as the driver
  holds them, with the attempt they were made in (`InAttempt`), a step
  that waits on a comparison, and the brackets with `Driver`.
- The rules of each form: `forms.rs` (a sequence, a projection, a
  mention, and the driver of a finished term), `binders.rs`, `call.rs`,
  `parts.rs`, `matching.rs`, `join.rs`, `equality.rs` (`cast`, `ap`),
  `cells.rs`, `cell_views.rs`, `divided.rs`, `tags.rs`, `decided.rs`,
  `numbers.rs`, `proposition.rs`, `declarations.rs` (a declared type,
  the body of a definition, and a former at the type declared for it),
  `verdict.rs`, `keys.rs`, `known.rs`, `holds.rs`, `asked.rs`, and
  `main_type.rs`, the type of `main`: the
  binders its body is entered under, the access to each cell of static
  memory among them, and what it may leave at an exit
  (`left_in_main`), which the count lets only the body of `main` do.
- `entries.rs` and `writes.rs`: the open entries a rule makes and
  gives, a hole, a value written back as a part.
- `quote.rs` and `shape.rs`: a value written back as a term, and the
  reading of a value one level deep it uses.
- `search.rs`: what a search asks of a `match` before it is written.
