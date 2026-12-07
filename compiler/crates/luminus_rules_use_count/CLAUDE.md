# The count

The third layer of the rules (`compiler/architecture.md`, Who runs the
rules): the count of uses as a log the rules write and one replay that
reads it, with the analyses the replay calls. A rule of typing does not
count: it writes what it knows as an event, and the replay judges the
log once a statement is finished and once the member is whole.

It depends on `luminus_rules_conversion` (the layer beneath, which it asks
the class and the kind of a type, and the refinement in force),
`luminus_rules_layout`, which it asks the layout of a type a copy reads,
`luminus_rules_block_in_work`, `luminus_values`, `luminus_universe_levels`, `luminus_terms` and
`luminus_structures`. It knows nothing of typing, of a `Typed`, of a
step, of a bracket or of a statement: what a rule takes of a part is
typing's, and the count holds only where the part stood
(`CountStood`).
