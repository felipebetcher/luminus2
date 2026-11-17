# The catalogue written in the model

Each entry of the catalogue of what the real kernel and elaborator ask
of an engine (Board file `f_xy1mt8feku`) is checked against the model of
`scratchpad/proof/`: its smallest case is written as a program of the
model's verbs, and a theorem says what the program gives and leaves.
`./check.sh` builds every file in seconds; it copies the model's files it
imports into `build/` and builds them there. No theorem rests on an axiom
or on anything admitted (`Assumptions.v`).

A theorem says `run join rule s p r s1`. By `deterministic` (Model.v)
that is the only answer and the only state the program can end in.
Most are proved by computing: `computes` (Library.v) turns a run of the
evaluator of Bounds.v into a run of the model.

The catalogue checks that the criteria the model is built from leave out
nothing a real checker does. An entry has one of three outcomes:

1. **Written**: a program of the present verbs, with its theorem.
2. **Not sayable**: what the model lacks, and the least extension.
3. **Implementation**: about how a design is built, not what it does.

## Group 1: context that flows down a walk (`Context.v`)

| Entry | Outcome | Theorem |
|---|---|---|
| 1.1 position stamped on a part | 1 | `positions` |
| 1.2 modes that must not leak | 1 | `modes`, with `extent` (Model.v) and `record_is_minimal` (Reuse.v) |
| 1.3 innermost frame, one-shot token | 1 | `frames` |
| 1.4 run hooks with defaults | 1 | `languages` |
| 1.5 one rule text, two drivers | 1 | `languages` |
| 1.6 a capability one run lacks | 1 | `languages` |

## Group 2: remembering (`Remembering.v`)

| Entry | Outcome | Theorem |
|---|---|---|
| 2.1 memo valid while what it read is the same | 1 | `kept_while_read_same`, with `reuse_is_sound` |
| 2.2 memory switched off changes no answer | 1 | `reuse_is_sound` (Reuse.v): memory is not part of the state |
| 2.3 stuck until what it waits on changes | 1 | `stuck_until_told` |
| 2.4 kept only where its refinement is in force | 1 | `refinement_read` |
| 2.5 leaning on an outer cycle assumption | 1 | `cycles` |
| 2.6 forgotten when the position moves | 1 | `position_moves` |
| 2.7 made once per key, outliving an undo | 1 | `made_once` |
| 2.8 what a block read of others, by part | 1 | `reads_by_part` |
| 2.9 a walk's memo kept only where no guard was met | 1 | `modes`: a guard is a context in force |

## Group 3: improving in place (`Improving.v`)

| Entry | Outcome | Theorem |
|---|---|---|
| 3.1 a neutral opened by steps | 1 | `opened_by_steps` |
| 3.2 least so far, rising to final | 1 | `least_then_final` |
| 3.3 the strongest fact for a pair | 1 | `strongest_fact` |
| 3.4 a value defined at the end | 1 | `defined_at_the_end` |

## Group 4: taking back (`TakingBack.v`, `Refusals.v`)

| Entry | Outcome | Theorem |
|---|---|---|
| 4.1 an attempt over everything | 1 | `attempt_over_everything` |
| 4.2 what a failed attempt leaves | 1 | `what_a_failure_leaves`, `made_once`; steps: `counted_attempt` (Cost.v), `caught_bound_changes_an_answer` |
| 4.3 a probe keeps a small answer | 2 | `summary_rides_on_waits` (what is missing), `probe` (in the variant) |
| 4.4 a trial takes back answers, keeps cells | 1 | `trial` |
| 4.5 backtracking over N choices | 1 | `backtracking` |
| 4.6 a tentative fact, withdrawn | 1 | `tentative_fact` |

## Group 5: a refinement in a branch (`Refinement.v`)

| Entry | Outcome | Theorem |
|---|---|---|
| 5.1 defined for a branch; any branch re-entered | 1 | `branch_reentered`, `branch_sees_its_own` |
| 5.2 an outside unknown not solved by the branch | 1 | `outside_unknown` |
| 5.3 one write logged for undo and collector | 3 | how an implementation logs; undo is `undo_restores` |

## Group 6: waiting (`Waking.v`)

| Entry | Outcome | Theorem |
|---|---|---|
| 6.1 wait on an unknown, asked again when told | 1 | `wait_and_wake` |
| 6.2 a walk taken up where it stopped | 1 | `taken_up_later` |
| 6.3 the order of waking changes no answer | 1 | `order_of_waking`, `order_of_telling`; limit: `woken_once_depends_on_order` |
| 6.4 an attempt settles its own waits | 1 | `attempt_floor` |
| 6.5 ordered stages at a statement's end | 1 | `stages` |
| 6.6 a wait keeps its context | 1 | `kept_context` |
| 6.7 lean now, settle at the block's end | 1 | `lean_then_settle` |
| 6.8 a slot reserved now, filled later | 1 | `reserved_slot` |
| 6.9 obligations owed to a boundary | 1 | `owed_to_the_end` |

## Group 7: choosing among rules (`Choosing.v`)

| Entry | Outcome | Theorem |
|---|---|---|
| 7.1 an ordered chain where a rule may decline | 1 | `chain` |
| 7.2 vetoes: everything must permit | 1 | `vetoes` |
| 7.3 choice by more than the head kind | 1 | `chosen_by_data` |
| 7.4 rules the program states | 1 | `stated_rules` |
| 7.5 joins of answers | 1 | `joins` |

## Group 8: walks, logs, whole blocks (`Walks.v`)

| Entry | Outcome | Theorem |
|---|---|---|
| 8.1 a log replayed once, each part placed once | 1 | `replay_once` |
| 8.2 analyses joined at branch meets | 1 | `branches_disagree` |
| 8.3 the log in progress, as of a point on the path | 1 | `spent_on_the_path` |
| 8.4 a walk whose uses are told nowhere | 1 | `quiet_walk` |
| 8.5 a statement written in front | 1 | `in_front` |
| 8.6 whole-block passes in a fixed order | 1 | `passes_in_order` |
| 8.7 a work list of copies; growth refused | 1 | `copies` |
| 8.8 fixpoints over a whole block | 1 | `actions` |
| 8.9 mentions checked against a certificate | 1 | `mentions_checked` |
| 8.10 a sequence is a loop | 1 | `tail_puts_are_one_extent` |
| 8.11 recursion as deep as the term, bounded | 1 | `stopped_not_answered`, `budget_only_refuses`, `more_budget_same_answer` |
| 8.12 an evaluation machine with its stack in the heap | 3 | what is open is kept as data in the heap, not as frames of the thread |
| 8.13 a collection of what one run made | 3 | space no root reaches is given back; no answer depends on when |

## Group 9: search and evidence (`Evidence.v`)

| Entry | Outcome | Theorem |
|---|---|---|
| 9.1 a certificate checked by lookups | 1 | `certificate_checked` |
| 9.2 every part of the evidence read | 1 | `every_part_read` |
| 9.3 one reading for proposer and checker | 1 | `same_reading` |
| 9.4 a searcher's moves, then asked again | 1 | `tokens_split` |
| 9.5 two deciders exchange until a fixpoint | 1 | `deciders_exchange` |

## Groups 10 and 11: bounds, and sharing (`Limits.v`)

| Entry | Outcome | Theorem |
|---|---|---|
| 10.1 budgets that only refuse | 1 | `loop_stops`, `budget_only_refuses`, `more_budget_same_answer`, `caught_bound_changes_an_answer` |
| 10.2 a stopped answer is not kept | 1 | `stopped_not_answered` (Walks.v): a stop is no answer |
| 11.1 frozen blocks shared across threads | 3 | what is finished is immutable, so it is read with no lock |
| 11.2 equal by shape across modules | 1 | `one_block_per_shape` |

## Group 12: reporting (`Reporting.v`, `Refusals.v`)

| Entry | Outcome | Theorem |
|---|---|---|
| 12.1 a refusal is data | 2 | `refusal_is_data` (in the variant) |
| 12.2 each diagnostic once | 1 | `reported_once` |
| 12.3 what is blamed depends on the phase | 1 | `blame_by_phase` |

## Group 13: computing (`Computing.v`)

| Entry | Outcome | Theorem |
|---|---|---|
| 13.1 steps on closed numbers, that may decline | 1 | `shortcut_changes_nothing` (for every a and b) |
| 13.2 a generative call | 1 | `generative_call` |
| 13.3 a value written back in modes | 1 | `quoted_in_modes` |
| 13.4 pattern unification | 1 | `pattern_unification` |

## Group 14: what the test nets ask

| Entry | Outcome | Theorem |
|---|---|---|
| 14.1 rerun under tunings, compare reports | 1 | each tuning changes no answer: memory `reuse_is_sound`; order of waking `order_of_waking`, `order_of_telling`; smaller stacks and budgets `more_budget_same_answer`; computing off `shortcut_changes_nothing`. A collection at every turn is 8.13 |
| 14.2 the oracle: walk a mutant, then return | 2 | `oracle_try` (in the variant) |
| 14.3 no answer follows the order of a hash | 1 | `deterministic` (Model.v), `order_of_telling` |

## Count

| Outcome | Entries |
|---|---|
| 1, written | 67 |
| 2, not sayable in Model.v: a refusal carries no data | 3 (4.3, 12.1, 14.2) |
| 3, implementation | 4 (5.3, 8.12, 8.13, 11.1) |

## What writing the entries shows of the model

- **Waiting adds no part to the state.** What `Waiting.v` shows every
  design must keep for a waiting check is held as data: the set of
  checks kept on a fact is a fact, improved by union; a check is a
  question, whose id names its body and the scope it was made in. Waking
  is a program, a tell followed by asking those checks again
  (`Library.v`). An attempt keeps its own waits apart by a context in
  force, its floor.
- **A check is taken up where both scopes meet.** While a refinement is
  in force, nothing beneath it can see another (`branch_sees_its_own`).
  So a check made in one branch cannot be taken up inside another, as
  the prototype does by replacing the scope. It is taken up at the
  nearest scope both extend, with its own puts made again
  (`branch_reentered`, `kept_context`). That is one order of waking, and
  the order of waking changes no answer (6.3).
- **A refusal carries a reason.** In the model a failing result is
  `Wrong`, which carries nothing, or `Waits f`. A summary, a reason or a
  verdict that must leave an extent taken back can only ride on `Waits`,
  where it is taken for a wait. The variant `Wrong (why : nat)` is
  Model.v and Bounds.v with five substitutions (`check.sh`), and every
  proof of both goes through unchanged.
- **One join for every fact.** The model's join does not see which fact
  it joins, so each fact's law is carried in its value (`by_law`).
- **A cycle is answered by the asker.** A question asked while open is
  refused before its rule runs. So whoever asks reads the assumption in
  force first (`built`, Remembering.v).
- **What is not told yet is read only where it is final.** Some cases
  read a fact that is not told and go on with an answer. Each is a tell
  that may refuse, a fact read at an end, or a context in force (the
  cycle in work for 2.6). Two read a log a part walked late may still
  add to: 8.3 (spent on the path to here) and 9.4 (no token here). They
  need a seal per point of the path: once every part before the point
  is walked, what is told before it is final.
- **A sequence of statements is one extent.** Entering each put, running
  the body and giving back the scope once is the same run
  (`tail_puts_are_one_extent`), so an implementation may keep one mark
  for the whole sequence.
