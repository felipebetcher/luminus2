# The rules

What a feature is written against, and all it sees of the engine:

- `Value` and `ValueId`: every value the engine holds is a word it can be
  read back from; equal values give one word.
- `Question` (its answer, its law, its stage, how two answers join, what
  it assumes of itself) and `Fact` (what it holds, how a tell joins, when
  it is final). Each names the `Feature` that owns it.
- The verbs, as requests a rule awaits (`requests.rs`): `ask`,
  `require`, `at_least`, `final_value`, `hole`, `fill`, `symbol`,
  `under`, `attempt`, and `Tells`, the capability to tell one kind of
  fact.
- The listing (`listing.rs`): a language is a list of rules and facts
  built by type, so it is one type. The choice of a rule is
  `rules/DRules.v`'s `rule_of`: a pattern of the subject, a guard, and the
  law (`Override` or `Contribution`).

What is refused when a language is compiled, each with a `compile_fail`
doctest: a feature that gives a rule to another's question, names
another's kind, or tells another's fact; a contribution to a question
whose law overrides; a guard that does more than one read and a test;
two rules of one question for the same pattern (`SOUND`).
