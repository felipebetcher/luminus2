# The least engine that meets the criteria

A Rocq model of the engine of `scratchpad/store/`, and proofs that its
design is the least that meets the criteria below. `./check.sh` builds
it in a few seconds, with Rocq 9.2 in the opam switch `luminus-model` and
only its standard library. `Assumptions.v` prints what each theorem rests
on. Every one is closed under the global context: no axiom, nothing
admitted.

## Criteria, and what each part of the design rests on

A *system* is any type of state with any way of running rules it cannot
look inside (`Designs.v`). Each row is a part of the design. The status
says how far it is forced:
- **over every design**: every system that meets the criterion has it;
- **relative**: forced relative to the grain of an operation and the
  capabilities rules are written against (see "How far least holds");
- **cost only**: written from the rest, and kept because it costs less;
- **not forced**: no criterion needs it.

| Part | Criterion | Status | Theorem |
|---|---|---|---|
| facts, cells, scope, contexts in force, questions open | every case can be written | over every design (the model keeps no more) | `state_is_forced`, `readings_separate` |
| each look and each edit | every case can be written | relative | `needed_*`, `each_look_sees`, `each_edit_is_made` |
| the changes a run may make | no invalid state | relative | `net_effects_exact`, `puts_exact`, `outside_operations_break_guarantees` |
| per answer, what it read and what it found | an answer given again is the one computed, and every answer that can be is | over every design | `record_is_forced`, `reuse_is_sound`, `record_is_minimal` |
| what a try wrote, until it ends | a failed try leaves nothing | over every design (lower bound) | `undo_restores`, `restoring_writes_every_change` |
| scope and contexts given back at the end of an extent | what is put holds for an extent | relative | `extent`, `puts_exact` |
| each waiting check, its fact, that it has not run | wait in place of doing again | over every design | `waiting_is_in_place`, `keeps_the_check`, `keeps_what_it_waits_on`, `keeps_that_it_waits` |
| a check runs again as the fact it read improves; checks on such facts are monotone | order of telling changes nothing | relative | `woken_once_depends_on_order`, `monotone_check_order_free`, `check_not_monotone_depends_on_order` |
| a join with one law (a then b = b then a) | facts improve; order changes nothing | over every design | `order_free_iff`, `told_twice_iff` |
| `assumed`, and finding again until nothing changes | a question that asks itself has an answer | relative | `cycle_answer_is_least` |
| law `Every`: every rule that names the subject, joined | a feature is an extension (several features add to one question) | relative | `every_is_order_free`, `one_refuses_contributions` |
| law `One`: the most precise rule | a narrower rule decides (override), in no order | relative | `one_is_order_free`, `every_cannot_override` |
| one precision for each pattern that names a subject | `One` is never ambiguous | relative | `one_never_ambiguous` |
| `answered`: a check of every answer, by the question | an extension cannot break what a question promises | relative | `answered_holds`, `answered_is_forced` |
| `otherwise` | none | **not forced**: a rule that names anything (`One`), or the join's unit (`Every`) | `otherwise_is_a_rule` |
| handing back each part (`BY_PARTS`, `part`) | a part cannot be forgotten | relative | `every_part_is_handed` |
| per part, the question asked and the puts before it | a rider reads what typing asked, with no second copy | over every design | `question_is_forced`, `puts_are_forced` |
| per part, the answer, the entry and the scope | none | cost only (derived; a whole scope is wrong under reuse) | `answer_is_derived`, `scope_is_derived`, `absolute_scope_is_wrong` |
| what was told while an answer was found | a rider reads what was told | over every design | `told_is_forced` |
| a bound no rule receives | a limit only refuses | relative | `budget_only_refuses`, `more_budget_same_answer`, `every_answer_has_a_budget`, `caught_bound_changes_an_answer` |
| constant work per step; a check reads each item once | cost | relative (constants measured, not proved) | `work_is_linear`, `check_reads_every_item` |
| `Depth` | cost | cost only | `depth_by_types` |
| `Attempt` | cost | cost only | `attempt_is_an_unnamed_question` |
| `Under` | cost | cost only | `puts_exact` |
| a question's name | answers kept beyond one run | not forced within one run (see below) | none: the model has no run boundary |
| nothing about one feature | nothing is about one feature | no part: a feature is new questions and rules | `every_operation_is_a_program` |

### The findings among these rows

- **`otherwise` is not forced.** Under `One` it is a rule that names
  anything. Under `Every` it is the join's unit. Either way, the
  question's author can write it as a rule.
- **A question's name is not forced within one run.** The kind of the
  question tells two rules apart there. It is forced only if answers
  are kept beyond a run (on disk, or for another build). Keep it if that
  is a criterion; otherwise it is not forced by any.
- **What a part hands back today is more than is forced.** It carries an
  entry, a whole scope and the rule's scope. The least is the question
  and the puts. The rest is derived; the whole scope is wrong where the
  answer is reused in another scope. The engine keeps the scopes for
  `Under`'s fast path, which is cost only.
- **`parts` and `FactsTold` read one record.** That record holds, per
  part, the question and the puts, and holds what was told.
  `FactsTold` is a question; `parts` is a method, because a scope is
  not `Send`. If what is handed back is the question and the puts, both
  can be readings of the record.
- **Rules see three outcomes, and a bound is not one of them.** A rule
  may branch on a refusal and on a wait (the wait is recorded as a read
  that found nothing). A bound must pass through `attempt` and `?`
  unseen (`caught_bound_changes_an_answer`). In Rust that means
  splitting `Got` into a refusal a rule can match and a stop it cannot.

## How far "least" holds

- **Over every design.** The state, the record per answer, what waiting
  keeps, the join's law, and what a rider must be given. These are
  minimal-realization arguments (Myhill and Nerode): two histories that
  some later step tells apart must leave any system in two states.
- **Relative.** The operations, the laws and the declarations are least
  relative to two things:
  - the grain of an operation: one edit or one look; an edit for an
    extent is one bracket;
  - the capabilities and behaviours rules must have: override and
    contribution for the laws, extension for `answered`.

  At a coarser grain one operation could do everything. Against another
  set of capabilities, the design would be another language.
- **That two laws are enough.** This is relative to the two behaviours
  the rules need: override and contribution. A third order-free law,
  such as "the most precise rules, joined", is needed by no criterion.

What is assumed:
- a rule is a deterministic tree of interactions, and the system sees
  only those interactions;
- facts join by a law that does not depend on order;
- the constants of cost are measured in the Rust prototype.

## Not proved

- **Waiting with cascades.** Conjecture: where every check is monotone
  and runs again as what it read improves, the store at the end is the
  least store that holds every fact told and every check's answers. That
  store depends on no order. What blocks it: a model of running again
  in a fair order, and that it ends.
- **The count of rounds in a cycle.** There is an upper bound by the
  height of the answers. No lower bound for a black-box rule is proved.
- **The name beyond one run.** The model has no run boundary. The reason
  for the name is an argument only.

## Gaps found in the prototype, all closed or settled with #1035

| Gap | What the record or engine left out | Commit | Theorem |
|---|---|---|---|
| 1 | a failed frame's scope reads | `e6dc5203` | `failed_reads_dropped_is_unsound` |
| 2 | a variable found not known | `e6dc5203` | `unknown_unrecorded_is_unsound` |
| 3 | the scope of a handed part, given back whole | `dddf962c` | `absolute_scope_is_wrong`, `puts_exact` |
| 4 | a level past the depth | `50405fb6` | `depth_unrecorded_is_unsound` |
| 5 | a tell its join refused | `cd2d7105` | `refused_tell_is_a_read` |
| 6 | refining a variable already known | `cd2d7105` | `puts_exact` |
| 7 | reading an answer still being found in a cycle | `50405fb6` | argument only |
| 8 | a check woken once on a fact that improves | `55052c1a` | `woken_once_depends_on_order` |
| 9 | a bound caught by an attempt | agreed (split `Got`), not built | `caught_bound_changes_an_answer` |

## The model and the Rust code

| Rust (`engine.rs`, `derived.rs`) | Model |
|---|---|
| `Cx::ask` of a question a rule answers | `Ask (Ruled q)` |
| `Cx::ask` of a fact, `Filled` | `Ask (Fact f)` |
| `Depth`, `TypeAt`, `ValueOf`, `InForce`, `NewCell` | `Depth`, `TypeAt`, `ValueAt`, `InForce`, `NewCell` |
| the step of a refined variable (`taken`), `Unfold` | `KnownAt` |
| `Cx::tell` of a fact | `Tell` |
| `Cx::tell` of a question a rule answers (a check) | `check_on` in `Waiting.v` |
| `Cx::scope` with `Bind`, `Define`, `Refine`, `Context` | `Put` |
| `Under` | a replay of `Bind`, `Define` and `Refine` |
| `Cx::attempt` | `Attempt` |
| `Record` (scope, depth, mask, empties, contexts) | the record of `within` (`Reuse.v`) |
| `Frame`, `fail`, `close_into_parent` | `settle`, `undo` |
| `Law::Every`, `Question::join` | `order_free_iff` |
| `Question::assumed`, `How::Leaned` | `cycle_answer_is_least` |
