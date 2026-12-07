# The rules

The rules of the language, each written once, and the blocks of a run
that stood. Whoever writes a block runs the rules over it as it writes
it (`luminus_checker`), and that run is the one check of the block:
a part a rule typed is a `Typed`, which only a rule makes, and a block
that stood is an `Admitted`, which only the admission of what its check
kept makes (`admitted.rs`). Nothing walks a block again. The rules
search nothing, choose nothing, solve no unknown and fill no hole: they
answer what they are asked, and say where they wait. Three kinds of
thing meet in a check, and each has one place:

- What the rules give of the terms, they derive where they type: the
  type of a term, the class of a type, the count of uses, and the facts
  about universe levels they ask, which nobody writes and which are
  therefore no statement that could be wrong.
- What was chosen or searched for, whoever proposes the block states,
  and the rules check it where it is stated: whether a definition is an
  action and how it ends (`ends.rs`), a name the rules know, the rules
  of computation in force where the block was written, and the ranks
  that show the facts about levels stand together (`luminus_universe_levels`,
  `LevelsKept::state`).
- Nothing is made by the rules and then checked by them: a check that
  passes by construction is no check.

Evaluating a term to compare it is part of checking.

It depends on the crates of the layers beneath (`luminus_rules_writer`,
`luminus_rules_typing`, `luminus_rules_use_count`, `luminus_rules_layout`,
`luminus_rules_conversion`, `luminus_rules_block_in_work`), on `luminus_terms`, `luminus_structures`,
`luminus_universe_levels`, which keeps the facts about levels the rules ask and
knows no value, and on `luminus_values`, which holds values and their
evaluation and knows no rule. A block freezes
only with no open entry (`Check::freeze`), so a block that stood holds
no unknown, by the type of its forms. `extern` is the only trust
boundary.

The rules know no module, no name and no visibility. It is given
blocks whose mentions are resolved. Whether a source may name a private
member or write a private constructor is checked by the checker,
where the source is read (`compiler/architecture.md`, Modules):
reduction carries private members of one module into the terms of
another, so no rule on mentions could stand here.
