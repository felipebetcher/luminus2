# The checker

The source into terms. It searches and proposes: it runs the rules with unknowns over the block it is writing, and that run is the
one check of the block. Each statement ends in the rules, given the
bodies it wrote (`Check::statement_ends`), and the block too: the rules
run every judgment it owes there (`Check::block_ends`), which takes the
check, the checker says what they refused, reading the check that
ended (`Judged`, `Reads`), and the rules freeze and admit it
(`Judged::admit`), which refuses it where the checker said an error
(`ErrorsSaid`), a statement failed or a lemma states no rule: nothing
walks it again. It reads the
writer of the block and writes through the rules alone. It holds no rule of the
language and writes no term: each part it hands a rule is a `Typed` a
rule answered, at an `Expected` a rule made, and the rule writes the
node (`compiler/architecture.md`, Who runs the rules). A value it
builds of values, a goal or a part of a proof, is made by the rule of a
call over values (`Check::applied`, `tuple_at`, `give_fitted`), and a
goal is an `Expected` (`Check::as_type`). Where a rule does
not serve it, the rule changes in `luminus_rules`. Every part is
walked as a part of its own (`Checker::walked`, in `infer` and
`check_against`), whose record the rule that takes it places, so a part
whose place a later rule decides, as the scrutinee of a `match` that
the rows take, a field of a tuple that makes its own type, an operand
that is a part of the next, is held until then. A part no rule takes
is given up (`Check::given_up`).

What is written about a module is in the `//!` header of its file: what
it is for, the rule it runs, its cost and what it does not read yet.
