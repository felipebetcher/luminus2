# The levels

Universe levels as data (`language/theory.md`, Universes): what can be
said of them with no value, no evaluator and no check. A level is a path
of sites from the block in work: the sites of the mentions on the way,
then the site of the sort. The rules ask about levels while they type
and convert (`luminus_rules`, `level.rs`), and keep what they ask here.

It depends on `luminus_terms` and `luminus_structures`, and
`luminus_values` and `luminus_rules` depend on it. It knows no value, no instance, no
evaluator, no rule and no check: the rules name each level by its path,
and say which block the first site of a path reads
(`Keeping::mentions`). That is all it is told of the block in work, so
it reads the block in work nowhere, written or being written. It reads
the blocks read through what they state (`luminus_terms`, `Levels`).
No field is public: what holds the facts is changed only by the
functions of `Keeping`.
