# The catalogue written in the design

Each entry of the catalogue of what the real kernel and elaborator ask
of an engine (Board file `f_xy1mt8feku`) is checked against the design
of `scratchpad/proof/Design.v`. Its smallest case is written as a
program of the design's verbs, and a theorem says what the program gives
and leaves.

`./check.sh` builds every file in about seven seconds. It takes the
design's files as last committed, copies them into `build/`, and builds
them there. `Assumptions.v` prints what each theorem cited below rests on,
and each prints "Closed under the global context": no axiom, nothing
admitted.

A theorem says `run improve final rule declare s p o s1`: from state `s`,
program `p` ends with outcome `o` (an answer, a refusal with what it
carries, or a stop no rule sees) in state `s1`. Most are proved by
computing: `computes` (Library.v) turns a run of the evaluator of
DBounds.v that does not run out into a run of the design.

The catalogue checks that the criteria the design is built from leave out
nothing a real checker does. An entry has one of three outcomes:

1. **Written**: a program of the design's verbs, with its theorem.
2. **Not sayable**: what the design lacks, and the least extension.
3. **Implementation**: about how a design is built, not what it does.

## Count

| Outcome | Entries |
|---|---|
| 1, written | 69 |
| 2, not sayable in Design.v | 1 (6.4) |
| 3, implementation | 4 (5.3, 8.12, 8.13, 11.1) |

## Group 1: context that flows down a walk (`Context.v`)

| Entry | Outcome | Theorem |
|---|---|---|
| 1.1 position stamped on a part | 1 | `positions` |
| 1.2 modes that must not leak | 1 | `modes`, `extent` (DCore.v) |
| 1.3 innermost frame, one-shot token | 1 | `frames` |
| 1.4 run hooks with defaults | 1 | `languages` |
| 1.5 one rule text, two drivers | 1 | `languages` |
| 1.6 a capability one run lacks | 1 | `languages` |

## Group 2: remembering (`Remembering.v`)

| Entry | Outcome | Theorem |
|---|---|---|
| 2.1 memo valid while what it read is the same | 1 | `kept_while_read_same`, `reuse_is_sound` (DReuse.v) |
| 2.2 memory switched off changes no answer | 1 | `reuse_is_sound` (DReuse.v) |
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

## Group 4: taking back (`TakingBack.v`)

| Entry | Outcome | Theorem |
|---|---|---|
| 4.1 an attempt over everything | 1 | `attempt_over_everything` |
| 4.2 what a failed attempt leaves | 1 | `what_a_failure_leaves`, `made_once` |
| 4.3 a probe keeps a small answer | 1 | `probe` |
| 4.4 a trial takes back answers, keeps cells | 1 | `trial` |
| 4.5 backtracking over N choices | 1 | `backtracking` |
| 4.6 a tentative fact, withdrawn | 1 | `tentative_fact` |

## Group 5: a refinement in a branch (`Refinement.v`)

| Entry | Outcome | Theorem |
|---|---|---|
| 5.1 defined for a branch; any branch re-entered | 1 | `branch_reentered` |
| 5.2 an outside unknown not solved by the branch | 1 | `outside_unknown` |
| 5.3 one write logged for undo and collector | 3 | how an implementation logs; undo is `undo_restores` |

## Group 6: waiting (`Waking.v`)

| Entry | Outcome | Theorem |
|---|---|---|
| 6.1 wait on an unknown, asked again when told | 1 | `wait_and_wake` |
| 6.2 a walk taken up where it stopped | 1 | `taken_up_later` |
| 6.3 the order of waking changes no answer | 1 | `order_of_waking`, `every_order_ends_alike` (Wakes.v) |
| 6.4 an attempt settles only its own waits | 2 | `outside_check_decides_attempt` shows what differs |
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
| 8.11 recursion as deep as the term, bounded | 1 | `stopped_not_answered`, `budget_only_refuses` (DBounds.v) |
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
| 10.1 budgets that only refuse | 1 | `loop_stops`, `budget_only_refuses` (DBounds.v) |
| 10.2 a stopped answer is not kept | 1 | `stopped_not_answered` (Walks.v): a stop is no answer |
| 11.1 frozen blocks shared across threads | 3 | what is finished is immutable, so it is read with no lock |
| 11.2 equal by shape across modules | 1 | `one_block_per_shape` |

## Group 12: reporting (`Reporting.v`)

| Entry | Outcome | Theorem |
|---|---|---|
| 12.1 a refusal is data | 1 | `refusal_is_data` |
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
| 14.1 rerun under tunings, compare reports | 1 | memory `reuse_is_sound` (DReuse.v); order of waking `every_order_ends_alike`; budgets `budget_only_refuses`; computing off `shortcut_changes_nothing`; a collection at every turn is 8.13 |
| 14.2 the oracle: walk a mutant, then return | 1 | `oracle_try` (TakingBack.v) |
| 14.3 no answer follows the order of a hash | 1 | `every_order_ends_alike` (Wakes.v) |

## What writing the entries shows of the design

- **An attempt wakes the checks kept before it (6.4).** In Design.v a
  tell wakes every check kept on its fact. Inside an attempt, that
  includes checks kept before the attempt began, and their refusal
  refuses the tell, and with it the attempt
  (`outside_check_decides_attempt`). The real elaborator wakes inside an
  attempt only the checks kept inside it. It keeps the attempt, and takes
  the outside check up after it ends, where it is refused. The two
  differ in what they accept: a search in the design gives up a
  candidate that a comparison outside it refuses; the real elaborator
  keeps the candidate and reports the comparison. The least extension:
  a wake inside an attempt skips the checks kept before the attempt
  began, and the attempt, if kept, wakes them as it ends; if refused, the
  checks kept come back as they were, as now.
- **A set many rules add to reaches its sealer in answers.** Sealing is
  telling the final answer, so whoever seals must know it, and it cannot
  read a value before it is final. The uses of a variable, what is owed
  to a statement's end, what a branch used: each part's question answers
  what it logged, and the end rule joins what its parts gave
  (`owed_to_the_end`, `replay_once`, `branches_disagree`). A "seal
  whatever is there" would make the join depend on the order of tells.
- **Nothing reads what is not final.** Each case that read a fact not
  told was written another way. A tell that may refuse fills a fact
  where it is empty (1.2, 2.7, 6.8, 11.2, 13.2). A join refuses what
  contradicts (4.6, an interval). A context is in force (2.6, the cycle
  in work). A late cell is waited on (6.7). A fact is sealed per point
  of a path once every part before it is walked (7.4, 8.3).
- **Filling where empty costs a cell per extra ask.** A rule cannot read
  whether a fact told once is told, so a second ask makes a cell, is
  refused, and reads the first (`made_once`: two cells made for one
  thing). Cells are never given twice, so no answer changes.
- **The engine's own refusals all carry 0.** `refusal_is_data` shows a
  rule's data carried out. The engine refuses with 0 for a level past
  the scope, a tell or put refused, and a question that assumes nothing
  of itself, so a rule cannot tell those apart.
- **A sequence of statements is one extent.** Entering each put, running
  the body and giving back the scope once is the same run, for every
  outcome (`tail_puts_are_one_extent`), so an implementation may keep
  one mark for the whole sequence.
- **"Otherwise the first Stuck" depends on the order** (`joins`). So
  `Conversion::and` is a fold in its rule's own order, never the join of
  a fact told by several rules. "The least Stuck" is free of order and
  would serve as one.
