# The writer

The fifth layer of the rules (`compiler/architecture.md`, Who runs the
rules): what writes for whoever proposes. It keeps no state of its own:
it writes through the rules beneath and makes no `Typed` but by them,
so "the writer writes terms, the rules type them" holds by the boundary
of this crate.

It depends on `luminus_rules_typing` (the layer beneath), `luminus_rules_use_count`,
`luminus_rules_layout`, `luminus_rules_conversion`, `luminus_rules_block_in_work`,
`luminus_values`, `luminus_terms` and `luminus_structures`. It knows
nothing of the end of a statement or of a block, or of admission:
those are `luminus_rules`'.
