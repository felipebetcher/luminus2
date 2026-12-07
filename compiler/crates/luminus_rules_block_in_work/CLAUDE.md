# The work

The lowest layer of the rules (`compiler/architecture.md`, Who runs the
rules): the block in work and what every rule shares. It holds no rule
of typing, of conversion or of the count. Its parts are fields of the
check (`luminus_rules`, `Check`), side by side with the parts of the
crates above, which reach them through the views and `HoldsWork`.

It depends on `luminus_terms`, `luminus_structures`, `luminus_universe_levels`
and `luminus_values`, and knows nothing of what is above it: no
conversion, no count of uses, no `Typed`, no statement.
