# The work

The lowest layer of the rules (`compiler/architecture.md`, Who runs the
rules): the block in work and what every rule shares. It holds no rule
of typing, of conversion or of the count; the layers above, in
the other crates of the rules, hold this one beneath their own state
and reach it by dereference.

It depends on `luminus_terms`, `luminus_structures`, `luminus_levels`
and `luminus_values`, and knows nothing of what is above it: no
conversion, no count of uses, no `Typed`, no statement.
