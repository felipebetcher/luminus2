# The values

Values and their evaluation: what can be said of a term without a rule
of typing (`language/theory.md`, Conversion and equality; Lean's and
Rocq's kernels hold the same apart from their typing). The rules type,
convert and write back; they hold one `State` of this crate for a check
and reach it only through its interface (`luminus_rules`, `Check`).

It depends on `luminus_terms`, `luminus_universe_levels` and
`luminus_structures`, and `luminus_rules` depends on it. It reads the
block in work through its `TermBuilder`, which the rules' writer lends
(`Writer` derefs to it), and frozen blocks alike: a closure names its
instance, and the instance its block. It knows no rule, no type, no
count of uses and no fact about levels. No field is public: the region
is read by handle (`Region[closure]`) and a node by its getters. The
rules change the region only through `Values` (`State::values`): the
values they make, the refinements they put in force and end, the
answers they keep, the few things they write of a local (its binding,
origin and binder), and the marks of a check. Every other change of
the region is the crate's own, and a node holds no fact of the rules:
what a binding holds that may not end, what it leans on and whether its
function's type calls through it are the rules' tables.
