# Claimed: what an end answers

Session: the engine's statements of what a run must answer
(`fix/engine-refused-action`).

The causes it fixes, found by statements of what a run must answer
(`necessary/Answers.v`, `search/checks_answers.ml`):
- an action's run that refuses is dropped (`back_to`, `ActionOf`): the
  block answers; `actions/refuses_after_block_answers`;
- a block its rule refuses gives Root its facts (`leave`): a block
  reading them answers; `blocks/refused_by_rule_gives_no_fact`;
- Root's facts keep where the block that gave them told them, so another
  block's error stands at its places (`leave`);
  `explanation/root_rests_on_other_block_fact`.
