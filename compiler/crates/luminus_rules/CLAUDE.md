# The rules

What a feature is written against, and all it sees of the engine:

- `Value` and `ValueId`: every value the engine holds is a word it can be
  read back from; equal values give one word.
- `Question` (its answer, its law, its stage, how two answers join, what
  it assumes of itself) and `Fact` (what it holds). Each names the
  `Feature` that owns it. `Join` is how a tell of a fact joins and when it
  is final, given the language's shared state: a fact's value may be a
  handle to what is interned there by its content.
- The verbs, as requests a rule awaits (`requests.rs`): `ask`,
  `require`, `at_least`, `final_value`, `hole`, `fill`, `symbol`,
  `under`, `attempt`, and `Tells`, the capability to tell one kind of
  fact.
- What a language's rules share, `W`: handed to each rule by `&` as a
  parameter `world`, and `Shareable` (`luminus_structures`), so it holds
  nothing that changes behind a shared reference but an `Arena`, which a
  rule pushes to and cannot count. So no rule changes what another reads:
  what one rule tells another goes through the engine, as an answer or a
  fact, where the memory records it, a trial undoes it, and no order of
  the steps changes it. A rule's own state is its own, and a trial copies
  it by rustc's clone of the coroutine. That clone is unsound for one
  shape: a local borrowed once (`v.push(x)`, `v.clone()`) stays in the
  saved state after it is moved out, and a copy at a later yield in its
  scope clones the value that moved, whose memory may be freed. So a
  rule moves no such local while a yield follows in its scope; it takes
  it (`std::mem::take`), which leaves a value to clone. A rule that names
  no `world` runs in any language. A rule's coroutine holds the
  reference, so the shared state is made first, then the language, then
  the machine.
- The listing (`listing.rs`): a language is a list of rules and facts
  built by type, so it is one type. `Listing` is what it holds;
  `Rules<'w, W>` runs it with `W` shared for `'w`. A listing starts
  from `Nothing` (nothing shared) or `NothingIn::<W>::new()`. The choice of a rule is
  `rules/DRules.v`'s `rule_of`: a pattern of the subject, a guard, and the
  law (`Override` or `Contribution`).

What is refused when a language is compiled, each with a `compile_fail`
doctest: a feature that gives a rule to another's question, names
another's kind, or tells another's fact; a contribution to a question
whose law overrides; a guard that does more than one read and a test;
two rules of one question for the same pattern (`SOUND`).
