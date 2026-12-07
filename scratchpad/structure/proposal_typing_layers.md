# Proposal `proposal_typing_layers.txt`, measured on eacc77d56

486 items change crate. Crates touched: `luminus_rules_typing`, `luminus_typing_base`.

## Dependencies between the crates touched

| From | To | Pairs | Items named |
|---|---|---|---|
| luminus_checker | luminus_rules_typing | 883 | 269 |
| luminus_checker | luminus_typing_base | 1506 | 37 |
| luminus_checker_unification | luminus_rules_typing | 503 | 197 |
| luminus_checker_unification | luminus_typing_base | 316 | 32 |
| luminus_checker_report | luminus_rules_typing | 32 | 18 |
| luminus_checker_report | luminus_typing_base | 8 | 3 |
| luminus_checker_search | luminus_rules_typing | 492 | 106 |
| luminus_checker_search | luminus_typing_base | 297 | 9 |
| luminus_checker_state | luminus_rules_typing | 50 | 39 |
| luminus_checker_state | luminus_typing_base | 153 | 51 |
| luminus_checker_tokens | luminus_rules_typing | 808 | 306 |
| luminus_checker_tokens | luminus_typing_base | 693 | 28 |
| luminus_rules | luminus_rules_typing | 207 | 168 |
| luminus_rules | luminus_typing_base | 472 | 48 |
| luminus_rules_typing | luminus_rules_conversion | 1894 | 291 |
| luminus_rules_typing | luminus_rules_use_count | 1535 | 245 |
| luminus_rules_typing | luminus_structures | 168 | 15 |
| luminus_rules_typing | luminus_terms | 3009 | 441 |
| luminus_rules_typing | luminus_typing_base | 2672 | 180 |
| luminus_rules_typing | luminus_values | 2738 | 299 |
| luminus_rules_typing | luminus_rules_block_in_work | 2786 | 175 |
| luminus_typing_base | luminus_rules_conversion | 378 | 93 |
| luminus_typing_base | luminus_rules_use_count | 243 | 33 |
| luminus_typing_base | luminus_structures | 46 | 15 |
| luminus_typing_base | luminus_terms | 327 | 74 |
| luminus_typing_base | luminus_rules_typing | 26 | 19 |
| luminus_typing_base | luminus_values | 438 | 94 |
| luminus_typing_base | luminus_rules_block_in_work | 464 | 85 |
| luminus_rules_writer | luminus_rules_typing | 259 | 107 |
| luminus_rules_writer | luminus_typing_base | 249 | 36 |

## Cycles between crates

- luminus_rules_typing, luminus_typing_base: the cheapest cut takes 26 pairs (exact):
  - luminus_typing_base -> luminus_rules_typing: 26 pairs, such as `luminus_rules_typing::holds::<impl layer::Typing<'s>>::walk_not_given` -> `luminus_rules_typing::entries::<impl layer::Typing<'s>>::entry_given_up`; `luminus_rules_typing::holds::<impl layer::Typing<'s>>::fields_never_called` -> `luminus_rules_typing::forms::<impl layer::Typing<'s>>::record_or_refuse`; `luminus_rules_typing::in_attempt::InAttempt::<forms::Sequence>::back` -> `luminus_rules_typing::forms::Sequence`; `luminus_rules_typing::in_attempt::InAttempt::<forms::Sequence>::back` -> `luminus_rules_typing::forms::SequenceMark`; `luminus_rules_typing::in_attempt::InAttempt::<forms::Sequence>::back` -> `luminus_rules_typing::forms::Sequence::back`

## The width of each new boundary

| From | To | Items | functions | methods | trait_methods | types | traits | fields | variants | constants | macros |
|---|---|---|---|---|---|---|---|---|---|---|---|
| luminus_checker | luminus_rules_typing | 269 | 1 | 120 | 1 | 62 | 2 | 43 | 40 | 0 | 0 |
| luminus_checker | luminus_typing_base | 37 | 0 | 12 | 3 | 14 | 0 | 6 | 2 | 0 | 0 |
| luminus_checker_unification | luminus_rules_typing | 197 | 0 | 72 | 1 | 32 | 3 | 45 | 44 | 0 | 0 |
| luminus_checker_unification | luminus_typing_base | 32 | 0 | 14 | 3 | 10 | 1 | 2 | 2 | 0 | 0 |
| luminus_checker_report | luminus_rules_typing | 18 | 0 | 7 | 0 | 5 | 0 | 4 | 2 | 0 | 0 |
| luminus_checker_report | luminus_typing_base | 3 | 0 | 0 | 2 | 1 | 0 | 0 | 0 | 0 | 0 |
| luminus_checker_search | luminus_rules_typing | 106 | 0 | 35 | 1 | 11 | 2 | 27 | 30 | 0 | 0 |
| luminus_checker_search | luminus_typing_base | 9 | 0 | 4 | 2 | 3 | 0 | 0 | 0 | 0 | 0 |
| luminus_checker_state | luminus_rules_typing | 39 | 0 | 16 | 0 | 8 | 1 | 7 | 7 | 0 | 0 |
| luminus_checker_state | luminus_typing_base | 51 | 2 | 8 | 3 | 11 | 0 | 21 | 6 | 0 | 0 |
| luminus_checker_tokens | luminus_rules_typing | 306 | 1 | 99 | 1 | 70 | 1 | 64 | 70 | 0 | 0 |
| luminus_checker_tokens | luminus_typing_base | 28 | 0 | 10 | 3 | 13 | 0 | 1 | 1 | 0 | 0 |
| luminus_rules | luminus_rules_typing | 168 | 4 | 9 | 26 | 123 | 6 | 0 | 0 | 0 | 0 |
| luminus_rules | luminus_typing_base | 48 | 3 | 6 | 3 | 23 | 1 | 12 | 0 | 0 | 0 |
| luminus_rules_typing | luminus_rules_conversion | 291 | 0 | 66 | 79 | 41 | 2 | 52 | 51 | 0 | 0 |
| luminus_rules_typing | luminus_rules_use_count | 245 | 0 | 25 | 116 | 30 | 2 | 44 | 28 | 0 | 0 |
| luminus_rules_typing | luminus_structures | 15 | 4 | 4 | 2 | 5 | 0 | 0 | 0 | 0 | 0 |
| luminus_rules_typing | luminus_terms | 441 | 0 | 94 | 9 | 64 | 3 | 147 | 118 | 6 | 0 |
| luminus_rules_typing | luminus_typing_base | 180 | 3 | 107 | 5 | 30 | 2 | 28 | 5 | 0 | 0 |
| luminus_rules_typing | luminus_values | 299 | 0 | 145 | 3 | 60 | 0 | 41 | 48 | 2 | 0 |
| luminus_rules_typing | luminus_rules_block_in_work | 175 | 2 | 28 | 21 | 22 | 2 | 28 | 71 | 1 | 0 |
| luminus_typing_base | luminus_rules_conversion | 93 | 0 | 36 | 20 | 19 | 3 | 7 | 8 | 0 | 0 |
| luminus_typing_base | luminus_rules_use_count | 33 | 0 | 6 | 19 | 5 | 1 | 0 | 1 | 1 | 0 |
| luminus_typing_base | luminus_structures | 15 | 0 | 9 | 1 | 5 | 0 | 0 | 0 | 0 | 0 |
| luminus_typing_base | luminus_terms | 74 | 0 | 15 | 7 | 23 | 2 | 11 | 16 | 0 | 0 |
| luminus_typing_base | luminus_rules_typing | 19 | 0 | 13 | 0 | 3 | 0 | 1 | 2 | 0 | 0 |
| luminus_typing_base | luminus_values | 94 | 0 | 45 | 1 | 29 | 0 | 2 | 16 | 1 | 0 |
| luminus_typing_base | luminus_rules_block_in_work | 85 | 0 | 11 | 23 | 15 | 5 | 12 | 19 | 0 | 0 |
| luminus_rules_writer | luminus_rules_typing | 107 | 7 | 24 | 40 | 15 | 3 | 9 | 9 | 0 | 0 |
| luminus_rules_writer | luminus_typing_base | 36 | 0 | 16 | 3 | 10 | 0 | 3 | 4 | 0 | 0 |

## What would have to become `pub` (120 items)

- `luminus_rules_typing::call::Callee` (enum, now `pub(crate)`), named from luminus_typing_base
- `luminus_rules_typing::entries::<impl layer::Typing<'s>>::give_part` (method, now `pub(crate)`), named from luminus_typing_base
- `luminus_rules_typing::entries::<impl layer::Typing<'s>>::shown` (method, now `pub(crate)`), named from luminus_typing_base
- `luminus_rules_typing::forms::<impl layer::Typing<'s>>::fit_or_waits` (method, now `pub(crate)`), named from luminus_typing_base
- `luminus_rules_typing::forms::<impl layer::Typing<'s>>::has_type_or_waits` (method, now `pub(crate)`), named from luminus_typing_base
- `luminus_rules_typing::forms::<impl layer::Typing<'s>>::inferring_term` (method, now `pub(crate)`), named from luminus_typing_base
- `luminus_rules_typing::forms::<impl layer::Typing<'s>>::is_sort` (method, now `pub(crate)`), named from luminus_typing_base
- `luminus_rules_typing::forms::<impl layer::Typing<'s>>::record_or_refuse` (method, now `pub(crate)`), named from luminus_typing_base
- `luminus_rules_typing::forms::Sequence::back` (method, now `pub(crate)`), named from luminus_typing_base
- `luminus_rules_typing::holds::<impl layer::Typing<'s>>::built_holds` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::holds::<impl layer::Typing<'s>>::call_holds` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::holds::<impl layer::Typing<'s>>::field_holds` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::holds::<impl layer::Typing<'s>>::given_called_through` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::holds::<impl layer::Typing<'s>>::holds_bound` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::holds::<impl layer::Typing<'s>>::local_holding` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::holds::<impl layer::Typing<'s>>::local_holds` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::holds::<impl layer::Typing<'s>>::mention_holds` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::holds::<impl layer::Typing<'s>>::pending_given` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::holds::<impl layer::Typing<'s>>::stated_holds` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::holds::<impl layer::Typing<'s>>::walk_not_given` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::in_attempt::InAttempt::<S>::made` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::in_attempt::InAttempt::<S>::open` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::in_attempt::InAttempt::<S>::read` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::in_attempt::InAttempt::<S>::taken` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::keys::<impl layer::Typing<'s>>::keys` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::layer::Typing::<'s>::checkpoint_open` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::layer::Typing::<'s>::checkpoints_given_up` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::layer::Typing::<'s>::declaration_refuses` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::layer::Typing::<'s>::field_levels_of` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::layer::Typing::<'s>::first_body` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::layer::Typing::<'s>::judging` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::layer::Typing::<'s>::judging_ended` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::layer::Typing::<'s>::lean_binding` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::layer::Typing::<'s>::new` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::layer::Typing::<'s>::own_written` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::layer::Typing::<'s>::rollback_keeping_levels` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::layer::Typing::<'s>::take_declaration_refused` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::layer::Typing::<'s>::take_first_body` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::layer::Typing::<'s>::take_formers_owed` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::layer::Typing::<'s>::take_leaned` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::layer::Typing::<'s>::walk_waits_for` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::layer::Typing::field_levels` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::layer::Typing::formers_owed` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::layer::Typing::judging` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::layer::Typing::reading_back` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::layer::Typing::recursion` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::layer::Typing::typing_memos` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::memos::TypingMemos::called` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::memos::TypingMemos::called_positions` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::owed::<impl layer::Typing<'s>>::owe` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::owed::<impl layer::Typing<'s>>::owe_told` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::owed::<impl layer::Typing<'s>>::owed_at_end` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::owed::<impl layer::Typing<'s>>::recheck_at_end` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::proposition::<impl layer::Typing<'s>>::match_reads` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::proposition::<impl layer::Typing<'s>>::motive_matters` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::proposition::<impl layer::Typing<'s>>::proposition_holds` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::body_begins` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::body_ends` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::called_in_cycle` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::callee_in_cycle` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::function_of_caller` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::join_body_begins` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::join_body_calls` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::join_called` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::jumps_to` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::label_entered` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::label_entry_begins` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::may_not_end` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::member_in_work` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::mention_in_cycle` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::parameter_of_caller` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::signature_of_caller` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::stand_back` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::stand_where` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::stood` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::take_asked` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::take_logged_of` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::take_mentions` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::<impl layer::Typing<'s>>::take_not_ending` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::AwaitedBody::serial` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::AwaitedSignature::serial` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::Recursion::branch_held` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::Recursion::held_owed` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::termination::Recursion::own_written` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::<impl layer::Typing<'s>>::asked_at` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::<impl layer::Typing<'s>>::existing` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::<impl layer::Typing<'s>>::expected` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::<impl layer::Typing<'s>>::given_back` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::<impl layer::Typing<'s>>::here` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::<impl layer::Typing<'s>>::here_inferred` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::<impl layer::Typing<'s>>::inferred` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::<impl layer::Typing<'s>>::part_now` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::<impl layer::Typing<'s>>::read_node` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::<impl layer::Typing<'s>>::stands_inside` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::<impl layer::Typing<'s>>::stated` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::<impl layer::Typing<'s>>::take` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::<impl layer::Typing<'s>>::take_frame` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::<impl layer::Typing<'s>>::take_passing` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::<impl layer::Typing<'s>>::take_place` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::<impl layer::Typing<'s>>::typed` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::<impl layer::Typing<'s>>::write_back` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::<impl layer::Typing<'s>>::write_constructor` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::<impl layer::Typing<'s>>::write_declared` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::<impl layer::Typing<'s>>::write_defined` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::<impl layer::Typing<'s>>::write_external` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::<impl layer::Typing<'s>>::write_former` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::Made::attempt` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::Made::depth` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::Made::environment` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::Made::frame` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::Made::logged` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::Made::refined` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::Typed::<C>::holding_taken` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::Typed::<C>::standing_for_walk` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::Typed::<C>::with_class` (method, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::Typed::made` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::Typed::term` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::Typed::type_` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::typed::Typed::value` (field, now `pub(crate)`), named from luminus_rules_typing
- `luminus_rules_typing::writes::<impl layer::Typing<'s>>::stated_value` (method, now `pub(crate)`), named from luminus_typing_base

## `pub` items another crate could not reach (1)

Their module is not `pub` up to the crate root: a `pub` module or a re-export is needed.

- `luminus_rules_typing::waiting::sealed::Sealed` (trait), named from luminus_rules_typing

## What the language refuses (79 impls)

- `impl@crates/luminus_rules_typing/src/binders.rs:1051:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/binders.rs:1122:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/binders.rs:257:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/binders.rs:312:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/binders.rs:482:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/binders.rs:575:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/binders.rs:884:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/binders.rs:951:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/brackets.rs:114:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/brackets.rs:40:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/brackets.rs:650:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/call.rs:1078:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/call.rs:1187:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/call.rs:429:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/call.rs:581:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/call.rs:609:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/cell_views.rs:48:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/cells.rs:122:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/cells.rs:2218:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/cells.rs:2763:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/cells.rs:759:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/decided.rs:73:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/declarations.rs:32:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/declarations.rs:693:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/declarations.rs:741:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/declarations.rs:785:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/declarations.rs:818:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/declarations.rs:863:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/divided.rs:279:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/divided.rs:81:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/entries.rs:141:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/equality.rs:288:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/forms.rs:239:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/forms.rs:3495:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/forms.rs:435:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/forms.rs:499:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/forms.rs:574:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/forms.rs:680:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/forms.rs:870:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/join.rs:207:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/join.rs:264:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/join.rs:315:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/join.rs:346:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/join.rs:416:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/join.rs:484:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/join.rs:555:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/join.rs:593:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/join.rs:678:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/known.rs:16:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/main_type.rs:80:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/matching.rs:1235:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/matching.rs:1464:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/matching.rs:1539:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/matching.rs:1896:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/matching.rs:1957:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/matching.rs:2242:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/matching.rs:2277:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/matching.rs:2323:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/matching.rs:2519:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/matching.rs:575:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/numbers.rs:23:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/parts.rs:170:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/parts.rs:236:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::in_attempt::InAttempt`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/parts.rs:270:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/quote.rs:2222:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/search.rs:164:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/search.rs:213:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/search.rs:33:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/shape.rs:2019:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/shape.rs:2027:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/shape.rs:673:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/tags.rs:45:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/typed.rs:296:0` in luminus_typing_base: impl of `core` for `luminus_rules_block_in_work::run::Refusal`: the trait would be in core and the type in luminus_rules_block_in_work
- `impl@crates/luminus_rules_typing/src/verdict.rs:34:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/writes.rs:155:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/writes.rs:278:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/writes.rs:33:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/writes.rs:410:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
- `impl@crates/luminus_rules_typing/src/writes.rs:451:0` in luminus_rules_typing: inherent impl of `luminus_rules_typing::layer::Typing`, whose type would be in luminus_typing_base
