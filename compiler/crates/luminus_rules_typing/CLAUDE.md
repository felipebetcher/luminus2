# Typing

The fourth layer of the rules (`compiler/architecture.md`, Who runs the
rules): every rule of a form, each written once, and what crosses
between a rule and its driver. A rule of typing owns the order of its
steps and its checks, and is given each part by whoever drives it: the
driver of a finished term here (`finished/walk.rs`, `infer` and
`check`), or a
checker.

It depends on `luminus_rules_use_count` (the layer beneath, where the rules log
what they know), `luminus_rules_layout`, `luminus_rules_conversion`, `luminus_rules_block_in_work`, `luminus_values`,
`luminus_universe_levels`, `luminus_terms` and `luminus_structures`. It knows
nothing of the writer above it, of the end of a statement or of a
block, or of admission: those are `luminus_rules`'.

Its code stands in four folders by concept, each read by those after
it: `kernel/` (what every rule reads and makes), `cells/` (the rules of
memory cells), `forms/` (every other rule of a form) and `finished/`
(the driver of a finished term). The layer is a part and a view
(`compiler/architecture.md`, Who runs the rules): what only the layers
above may call is a trait of its module, gathered under `rules_only`,
and the crate root re-exports each module other crates name by its old
path.

**The seal.** A part a rule typed is a `Typed`, a type a rule asks a
part at an `Expected`, and each rule that is a value has its steps.
The fields of `Typed`, `Made` and `Expected`, and so their struct
literals, are private to `kernel/typed.rs`. Their makers and those of
the steps (`Typing::typed`, `part_now`, `given_back`, `expected`) are
private to this crate,
and the trait a rule goes on by (`GoesOn`) is sealed: a crate above has
one only from a rule of this crate, and reads it through accessors
that make nothing (`Typed::term`, `type_`, `attempt`, `refined`,
`environment`).
