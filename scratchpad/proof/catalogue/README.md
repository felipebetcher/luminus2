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
