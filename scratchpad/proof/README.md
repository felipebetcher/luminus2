# The least engine that meets the criteria

`Design.v` is the design of the engine of `scratchpad/store/`: one store,
question -> answer, and rules the engine runs without looking inside.
The other files prove what it does, and that it is the least design that
meets the criteria below. `./check.sh` builds them all in under a minute,
with Rocq 9.2 in the opam switch `luminus-model` and only its standard
library. `Assumptions.v` prints what each theorem rests on. Every theorem
is closed under the global context: no axiom, nothing admitted.

`Model.v` is not the design. It is kept because `rules/` imports it.

## The design in numbers

| What | Count | Of which kept for cost |
|---|---|---|
| verbs (`prog`, besides `Ret`) | 5: `Ask`, `Tell`, `Check`, `Put`, `Attempt` | `Attempt` |
| questions (`question`) | 9 | `Depth` |
| of which readings | 7: `AtLeast`, `Final`, `Depth`, `TypeAt`, `ValueAt`, `KnownAt`, `InForce` | `Depth` |
| of which not readings | 2: `Ruled` (a rule answers it), `NewCell` (makes a cell) | |
| puts (`put`) | 4: `Bind`, `Define`, `Refine`, `Context` | none: each is needed (`each_put_is_the_one`) |
| what a question declares (`declared`) | 4: `law_of`, `join_of`, `passes`, `assumed` | |
| what a fact declares | 2: its join (`improve`) and its final answers (`final`) | |
| outcomes | a result (`Ok`, `Refused` with data) or a stop (`Waits`, `Bounded`), which no rule sees | |
| the engine's reasons for refusing | 6 | |
| parts of the state (`state`) | 6: facts, cells, scope, contexts in force, questions open, checks kept | |
| what a kept check holds (`pending`) | 5: its question, the answer told, the fact it waits on, its scope, its contexts | |
| what a read records (`read`) | 7 kinds | `ReadDepth` |
| the key (`key`) | 3: kind, canonical form, types of the variables used | |
| the record of an answer (`kept`) | 2: its reads; for each question it asked, the key and what it gave | |

What an attempt sets aside is not a part either. Its body runs with the
checks kept before it set aside, and the attempt holds them, as a bracket
holds the scope it gives back.

## Each part, and how far it is forced

The status says how far a part is forced:
- **over every design**: every system that meets the criterion has it;
- **relative**: forced relative to the grain of an operation and the
  capabilities rules are written against (see "How far least holds");
- **cost only**: written from the rest, and kept because it costs less;
- **not forced**: no criterion needs it.

Theorems marked "abstract" are proved over a small model of their own,
not over `Design.v`. They state what any system must do, so they hold of
the design too.

| Part | Criterion | Status | Theorem (file) |
|---|---|---|---|
| the verbs, readings and puts serve every behaviour of a rule | every case can be written | relative | `every_behaviour_is_a_program` (DHeadline), `every_keeping_change_is_made` (DNet) |
| a run changes the store only by improving facts and making cells | no invalid state | relative | `runs_keep` (DNet), `grows` (DCore) |
| the six parts of the state | every case can be written | over every design | `state_is_forced`, `readings_separate_store` (DForced) |
| the readings decide everything | coverage | over every design | `readings_decide` (DCoverage) |
| each reading, the tell and `NewCell` | every case can be written | relative | `needed_look`, `needed_tell`, `needed_new_cell` (DNeeded) |
| `AtLeast` beside `Final` | a fact that improves is read before it is final | relative | `at_least_is_needed`, `at_least_sees_it`, `only_final_gives_values` (DExact) |
| each put | what is put holds for an extent | relative | `each_put_is_the_one` (DNeeded), `puts_exact` (DPuts), `extent` (DCore) |
| a failed try is taken back | a failed try leaves nothing | over every design (lower bound) | `undo_restores` (DCore), `restoring_writes_every_change` (Lower) |
| a fact's join has the one law "a then b = b then a" | order of telling changes nothing | over every design (abstract) | `order_free_iff`, `told_twice_iff` (Joins) |
| a fact is read only as "at least v" or by its final answer; a wait no rule sees | checks are monotone by construction | relative (abstract) | `need_is_monotone`, `seeing_absence_breaks_it`, `at_least_is_monotone`, `now_breaks_it` (Monotone) |
| "is the fact told yet?" is no reading | the same | not a part: a "no" is not final; `Ruled`, answered once, does a thing once | `seeing_absence_breaks_it` (Monotone) |
| each kept check: its question, its fact, that it has not run | wait in place of doing again | over every design (abstract) | `waiting_is_forced`, `waiting_is_in_place` (Waiting) |
| a check runs again as the fact it read improves | order of telling changes nothing | relative (abstract) | `woken_once_depends_on_order`, `monotone_check_order_free` (Waiting) |
| waking in any order, also where attempts hold checks back | order of waking changes nothing | relative (checks monotone; abstract) | `every_order_ends_alike`, `held_back_ends_alike`, `the_end_is_least` (Wakes) |
| that waking ends | a run ends | assumption on each fact's join | `every_order_ends` (Wakes) |
| refusals met in waking join by union | the refusal reported is the same in every order | relative | `worse` in Design.v, with `every_order_ends_alike` |
| an attempt sets aside the checks kept before it, and settles before it is kept | an attempt answers for its own work: no refusal of its checks reaches another block | relative | `run_attempt_unsettled` in Design.v; `verdict_on_return_depends_on_order` (conduct/); `attempt_is_an_unnamed_question` (DAttempt) where no check is kept |
| `assumed`, and rounds until nothing changes | a question that asks itself has an answer | over every design (abstract) | `cycle_answer_is_least`, `cycle_rounds_are_forced` (Joins) |
| law `One`: the most precise rule | a narrower rule decides, in no order | relative (abstract) | `one_is_order_free`, `one_never_ambiguous`, `every_cannot_override` (Laws) |
| law `Every`: a veto as a check; contributions checked with the unit, then asked and joined | features add to one question | relative (abstract) | `every_is_order_free`, `one_refuses_contributions` (Laws); rules/Listing.v `outcomes_order_free` |
| `passes`: a check of every answer, by the question | an extension cannot break what a question promises | relative (abstract) | `answered_holds`, `answered_is_forced` (Declares) |
| `otherwise` | none | **not forced**: a rule that names anything, or the join's unit | `otherwise_is_a_rule` (Declares) |
| per part handed back: its question and its puts | a rider reads what typing asked, with no second copy | over every design (abstract) | `every_part_is_handed`, `question_is_forced`, `puts_are_forced` (Parts) |
| per part: its answer, its entry, its scope | none | not kept: derived, and a whole scope is wrong under reuse | `answer_is_derived`, `scope_is_derived`, `absolute_scope_is_wrong` (Parts) |
| what was told while an answer was found | a rider reads what was told | over every design (abstract) | `told_is_forced` (Parts) |
| a bound no rule receives | a limit only refuses | relative | `budget_only_refuses`, `caught_bound_changes_an_answer` (DBounds) |
| the record: what each read found, by value | an answer given again is the one computed, and every answer that can be is | over every design (abstract) | `record_is_forced` (Records), `handle_is_not_a_read` (Persist), `reuse_is_sound` (DReuse) |
| the record: for each question asked, its key and what it gave (answer, tells, cells) | early cutoff | over every design (abstract) | `cutoff_is_forced`, `absorbing_implies_cutoff`, `cutoff_reuses_more`, `chain_space` (Cutoff); `answer_and_change_suffice`, `answer_alone_is_not_enough` (DEffects) |
| the key: kind, canonical form, types of the variables used | the same shape is found wherever it stands, in any run | over every design (abstract) | `key_is_forced`, `run_numbering_is_excluded` (Persist); `found_wherever_it_stands`, `translated_back`, `positions_miss_it` (Canonical) |
| which records are kept | cost | a policy: changes no answer | `keeping_is_a_policy` (Persist) |
| a tell writes one entry; taking back costs what was written | cost | relative | `tell_writes_one`, `undo_takes_back_what_was_written` (DWork) |
| a check reads each item once; the key reads each variable used; cutoff finds each inner answer once | cost | over every design (lower bound) | `check_reads_every_item` (Lower); `key_reads_every_used_variable`, `cutoff_finds_every_inner_answer` (DCost) |
| `Depth` | cost | cost only: a chain of `TypeAt` | `depth_by_types` (DDerived) |
| `Attempt` | cost | cost only: an unnamed question, with no entry and no record | `attempt_is_an_unnamed_question` (DAttempt) |
| nothing about one feature | nothing is about one feature | no part: a feature is new questions and rules | `every_behaviour_is_a_program` (DHeadline) |

What is out, and why:
- overwriting or forgetting what was told, forgetting a cell, leaving in
  force what was put: no run does it (`runs_keep`);
- choosing at random, or going on from what is not final: a rule is a
  deterministic function of what it was given, and it is given only what
  is final.

`DSimulate.v` holds the one simulation the coverage, needed-reading,
reuse and attempt proofs are instances of (`simulate`). `DCore.v` holds
what a run does to the state (`extent`, `grows`, `undo_restores`,
`told_stays_told`).

## What is assumed, and who makes it true

| Assumption | Who makes it true | Where it is used |
|---|---|---|
| A rule is a deterministic function of what it was given; the engine sees only its interactions | the engine, by construction | every theorem over rules |
| A rule depends on what its guard sees only through the values (`rule_ext`) | the engine: it computes the guard and hands the rule its values | `simulate` and what rests on it |
| Each fact's join is a semilattice | a feature's author, for each fact it declares | `order_free_iff`, `every_order_ends_alike`, `held_back_ends_alike` |
| A join holds what it holds, and two answers each at least the other are one | the same | `readings_separate_store` |
| Each fact improves finitely often in a run | a feature's author; where it fails, the budget stops the run | `every_order_ends` |
| `join_of b unit = Some b` for a question under `Every` with contributions | the question's author | the check with the unit before contributions are asked |
| A rule's continuation depends only on what is final | the engine: no rule sees a wait or a bound, and a fact is read only by `AtLeast` or `Final`. A language that searches leaves the way it took as its question's answer (rules/Trying.v) | `need_is_monotone`, `at_least_is_monotone`, waking in any order |
| The constants of cost | measured in the Rust prototype, not proved | the cost rows |

**What "order-free" guarantees.** For a run whose woken checks run in any
order, attempts holding some back included, these are the same in every
order: the store at the end, whether a tell is refused, and the data of
the refusal (the union of what the refusals met carry).

## What the prototype must change to be `Design.v`

1. `otherwise` goes: the question's author writes it as a rule that names
   anything.
2. A part hands back its question and its puts, not an entry and a whole
   scope.
3. `parts` and `FactsTold` become two readings of one record.
4. `Got` is split: a stop (a wait or a bound) passes through `?` and
   `attempt`, and no rule can match on it.
5. The record of an answer keeps, for each question it asked, its key and
   what it gave (answer, tells, cells), not that question's reads.
6. Reads are kept by what they found, never by a run's handle (entry
   number, scope address, table number).
7. A question's key is its kind (a name), its canonical form, and the
   types of the variables it uses, numbered in order of use. The answer
   is translated back.
8. A rule that needs an absent fact stops, and is run again when it is
   told. Postponing is the engine's: the rule tells a computed question,
   kept until what it waits on is told. The places that match on a wait
   today (`argument`, an `attempt` with a fallback after a wait) become
   such tells.
9. A fact that improves is read only as "at least v", waiting until it
   is, or by its final answer. Its value now is not a reading, and
   neither is "told yet?".
10. Where waking meets several refusals, the tell is refused with the
    union of their data, not the first one met.
11. A refusal carries data: what the question declares, or one of the
    engine's six reasons. Rules branch on it.
12. One kind of fact: each fact has its own join and its final answers.
    Sealing is telling a final answer. A cell is a fact whose every
    answer is final. A set that many rules add to travels up in answers.
13. A guard, read while a rule is chosen, sees only final facts.
14. Under `Every`, a veto runs as a check. Contributions are first checked
    with the join's unit as the answer told, so each wait is kept, then
    asked and joined: a refusal over a wait over the joined answers.
15. An attempt sets aside the checks kept before it, so a tell inside it
    wakes only its own. It settles: where a check it kept still waits, it
    stops with that wait (`settled` in the prototype does this). A kept
    attempt wakes the checks set aside as it ends, and a refusal there is
    the attempt's.
16. Whoever searches leaves the way it took as the answer of its
    question. The kernel follows that answer and checks it, and does not
    search among ways (rules/Trying.v).

## How far "least" holds

- **Over every design.** The state, the record per answer, the key, what
  waiting keeps, the join's law, and what a rider must be given. These
  are minimal-realization arguments (Myhill and Nerode): two histories
  that some later step tells apart must leave any system in two states.
- **Relative.** The verbs, readings, puts, laws and declarations are
  least relative to two things:
  - the grain of an operation: one edit or one look; an edit for an
    extent is one bracket;
  - the capabilities rules must have: override and contribution for the
    laws, extension for `passes`.

  At a coarser grain one operation could do everything. Against another
  set of capabilities, the design would be another language.
- **Two laws.** Relative to the two behaviours rules need, override and
  contribution. A third order-free law, such as "the most precise rules,
  joined", is needed by no criterion.

## Not proved

- **The canonical key as a function of terms.** `key_is_forced` is about
  any key and any notion of "same shape". It does not build the
  canonical form of Luminus terms; that is work on how a term is held.
- **The abstract theorems are not restated over `Design.v`.** Waking,
  joins, laws, records, the key and parts are proved over small models of
  their own. Each states what any system must do; the link to `Design.v`
  is the reading of the rows above, not a theorem.
- **Every effect with checks kept.** `every_behaviour_is_a_program` and
  `every_keeping_change_is_made` hold on a store with no check kept; with
  checks kept, a tell also wakes them, which the waking rows describe.

## The design and the Rust code

| Rust (`engine.rs`, `derived.rs`) | Design.v |
|---|---|
| `Cx::ask` of a question a rule answers | `Ask (Ruled q)` |
| `Cx::ask` of a fact | `Ask (AtLeast f v)`, `Ask (Final f)` |
| `Depth`, `TypeAt`, `ValueOf`, `InForce`, `NewCell` | `Depth`, `TypeAt`, `ValueAt`, `InForce`, `NewCell` |
| the step of a refined variable (`taken`), `Unfold` | `KnownAt` |
| `Cx::tell` of a fact | `Tell` |
| `Cx::tell` of a question a rule answers (a check) | `Check` |
| `Cx::scope` with `Bind`, `Define`, `Refine`, `Context` | `Put` |
| `Under` | a replay of `Bind`, `Define` and `Refine` (`puts_exact`) |
| `Cx::attempt` | `Attempt` |
| `Record` | `kept`, with `read` and `key` |
| `Frame`, `fail`, `close_into_parent` | `closed`, `undo` |
| `Law::Every`, `Question::join` | `law_of`, `join_of` |
| `Question::assumed`, `How::Leaned` | `assumed`, `rounds` |
