# Conversion

The second layer of the rules (`compiler/architecture.md`, Who runs the
rules): weak head, conversion with the pairs it leaves blocked, the
rules of computation in force, the steps a comparison opens, the
reading of numbers, and what conversion asks of a type. It is one
knot of mutual recursion: each of its parts calls weak head or
conversion back, and the measure of the call graph that cut the rules
into layers found no smaller layer in it.

It depends on `luminus_rules_block_in_work` (the layer beneath, the block in work),
`luminus_values`, `luminus_universe_levels`, `luminus_terms` and
`luminus_structures`. It knows nothing of the count of uses, of typing,
of a `Typed`, of a step or of a statement: those are the crates of the
rules above it. `layout` and `rep` it opens and does not compute: it
calls them through the two functions its part is made with
(`Externals`), and names nothing of `luminus_rules_layout`. What it keeps is
a part of the check (`luminus_rules`, `Check`), beside the parts of
work.
