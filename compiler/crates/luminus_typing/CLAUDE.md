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
