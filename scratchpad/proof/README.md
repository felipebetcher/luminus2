# The least engine that meets the criteria

The engine is two files. `Design.v` gives its surface: one store,
question -> answer, and rules the engine runs without looking inside,
with the verbs, questions, puts and declarations a rule's author writes
against, and a relational semantics of running them. `Machine.v` is the
engine as it runs, and the reference an implementation follows: where
its verdict differs from `Design.v`'s relations, its header says where
and why, and it is the design. The other files prove what the design
does, and that it is the least design that meets the criteria below,
with Rocq 9.2 in the opam switch `luminus-model` and only its standard
library. `Assumptions.v` prints what each theorem rests on.

The theorems of this directory are over `Design.v`'s relations; which
of them hold of the machine as they stand, which are restated for it,
and which go, is "The root's theorems over the machine" below. The
order theorems over the machine are in `rules/` ("The machine" below).
Files in the directories below that are not about the machine stand on
the design as it was at `aae3a179` until they are ported.

`Model.v` is not the design. It is kept because `rules/` imports it.

## The design in three sentences

- Work propagates without choosing: a rule reads only what is final or
  what only grows, a read that cannot answer yet waits, and a tell stands
  only on a fact made inside the innermost frame.
- A choice is made only where nothing else can move, in an order the
  text fixes: the least stage, then the earliest place.
- A block's facts leave when its try is kept, and do not change after.

## The design in numbers

| What | Count |
|---|---|
| verbs (`prog`, besides `Ret`) | 5: `Ask`, `Tell`, `Check`, `Put`, `Attempt`; `Tell` and `Check` give their rule no result |
| questions (`question`) | 9 |
| of which readings | 7: `AtLeast`, `Final`, `Depth`, `TypeAt`, `ValueAt`, `KnownAt`, `InForce`; the four of the scope read the rule's own view |
| of which not readings | 2: `Ruled q uses` (a rule answers it, on the view of the variables it names), `NewCell kind` (makes a hole or a name) |
| puts (`put`) | 4: `Bind`, `Define`, `Refine`, `Context` |
| what a question declares (`declared`) | 5: `law_of`, `join_of`, `passes`, `assumed`, `stage` |
| what a fact declares | 2: its join (`improve`) and its final answers (`final`) |
| what the terms give the engine | 1: the cells a value mentions (`cells_of`) |
| kinds of fact | 2: `Owned` by a block, or `Made`, a hole's filling; a name tells nothing |
| outcomes | a result (`Ok`, `Refused` with data) or a stop (`Waits`, `Bounded`, `Conflict` with what was refused, the value and the place), which no rule sees; an attempt sees a conflict as one fixed refusal |
| the engine's reasons for refusing | 6 |
| parts of the state (`state`) | 7: facts, the place, scope, contexts in force, questions open, checks kept, the mark where the innermost frame began |
| what a kept check holds (`pending`) | 8: its question, the variables it names, the answer told, the fact it waits on (none where it is ready to be chosen), its scope, its contexts, the questions open, its place |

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
| a cell is named by the questions open where it was made and its place among the innermost rule's cells; a kept check runs again in the questions open when it was kept | the same store in every order of waking and on every thread, with no renaming; two askers share no hole | over every design | `identity_is_what_made_it`, `woken_cells_are_named_by_their_maker`, `top_level_cells_alias`, `counting_is_not_schedule_free` (conduct/); `threads_name_cells_alike` (catalogue/); `cell_name`, `maker`, `at_open` in Design.v |
| hole and name are one kind of cell; what may be filled is a fact told when the cell is made | a refusal is not overturned; no endless wait | over every design | `one_cell_cannot`, `told_at_making_can` (terms/Own.v) |
| what a run throws away has settled: a refused attempt or question, and a round run again, keep no check that still waits; otherwise the outcome is that wait | no refusal is taken over a check given `Ok 0` while it waited | over every design | `run_attempt_unsettled`, `asked_ruled_unsettled`, `rounds_unsettled` in Design.v; `attempt_settles_its_own` (catalogue/) |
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
| an attempt sets aside the checks kept before it, and settles before it is kept | an attempt answers for its own work: no refusal of its checks reaches another block | relative | `run_attempt_unsettled` in Design.v; `attempt_settles_its_own` (catalogue/) |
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
| a question asked again is answered once, by its record: what it read as it was, what it told untold or already told that value | a made-once thing is made once, and `run` keeps no memory | proved over the design for a rule that asks questions whose rules meet the same conditions: no check kept, no hole made, no read of what the run tells, and a guard that reads nothing the run tells; argued for checks kept and settled within the run, and for holes | `answered_once`, `answered_once_asking` (DOnce); `memory_asks_again` (DReuse) |
| a check reads each item once; the key reads each variable used; cutoff finds each inner answer once | cost | over every design (lower bound) | `check_reads_every_item` (Lower); `key_reads_every_used_variable`, `cutoff_finds_every_inner_answer` (DCost) |
| `Depth` | every case can be written | relative: a question does not know where it stands, so no chain of questions can count its asker's variables, and a program is a finite tree | argued (the chain that counted by absolute levels is gone with them) |
| `Attempt` | a language that searches can back out of a conflict | relative: the one place a conflict is seen; a question passes it through | `run_attempt_conflict` in Design.v; the case of two alternatives over a block's hole (#1038, catalogue) |
| nothing about one feature | nothing is about one feature | no part: a feature is new questions and rules | `every_behaviour_is_a_program` (DHeadline) |

What is out, and why:
- overwriting or forgetting what was told, forgetting a cell, leaving in
  force what was put: no run does it (`runs_keep`);
- choosing at random, or going on from what is not final: a rule is a
  deterministic function of what it was given, and it is given only what
  is final.

### Rows proved in the other parts of the proof

These are proved in `conduct/`, `disk/`, `terms/` and `rules/`, over
`Design.v`; each README there has its full table.

| Part | Criterion | Status | Theorem (directory) |
|---|---|---|---|
| the order of blocks a conductor runs | the order changes nothing | not a part: a policy over cost | `every_conductor_ends_alike`, `ordered_never_waits`, `done_iff_grounded`, `stuck_has_stuck_need` (conduct) |
| any number of threads, joining between blocks | the same store as one thread | relative (cells by occurrence) | `sound_stores_end_alike` (conduct) |
| a final fact | what is finished does not change | over every design (`final_is_kept`) | `final_is_frozen` (conduct) |
| for each look, the answers whose record holds it, kept across runs | a change of one line redoes almost nothing, at a cost that follows the change | cost only in meaning, but held: derived when read, it costs the whole program | `judging_reads_every_entry`, `index_finds_exactly_the_redone`, `redone_cannot_be_reused` (conduct) |
| a record on disk: the question's key, each look by value with what it found, each inner question's key and answer, the answer in canonical numbers | an answer given again is the one computed, across runs | over every design | `each_look_is_needed`, `judged_through_names` (disk) |
| a record names inner questions by key, never by a pointer to their records | evicting changes no verdict; judging costs no more than running | over every design | `evicting_an_inner_record_changes_no_verdict`, `judging_costs_no_more_than_running` (disk) |
| two processes on one store | a merge in either order gives the rule's answer | relative (each record final when written, whole, with the version in its looks) | `answer_is_decided_by_looks`, `merged_in_either_order`, `unsound_record_breaks_the_order` (disk) |
| a kind says its outline, its parts each with the number of variables it stands under, and the part a use computes on | evaluation, read-back, comparison, rewriting and scope derived with nothing more written | relative (the engine sees a kind only through `map`) | `slots_are_forced`, `used_is_forced`, `used_must_be_exact` (terms) |
| what the engine derives is right for every kind | read-back of what a term comes to gives the term; comparison part by part is sound and complete | over every signature | `quote_eval_identity`, `quote_closure`, `alike_quote`, `quote_alike` (terms) |
| a mention of a cell carries a term for each variable of its scope | a call reaches a hole made under its binder | over every design | `contextual_commutes`, `call_reaches_a_hole_through_its_mention` (terms) |
| a kept answer's open cells are parameters: a template, their count and their types | an answer found again is the answer there; two askers share no hole | relative to opacity | `kept_is_the_template`, `taken_again_is_answered_again`, `askers_share_no_hole`, `taking_again_is_reading_through` (terms) |
| a step is taken only where asked, never where a value is made | a limit only refuses; cost follows what is read | over every design | `made_eagerly_never_answers`, `asked_answers`, `made_eagerly_pays_the_unread_part` (terms) |
| an index in a term, a level in a value; a canonical term and a value with closures | equal by shape, and a step costs what it reads | over every design | `terms_stay_where_moved`, `canonical_pays_the_body`, `closures_are_not_canonical` (terms) |
| the canonical key as a function of terms: cells, names and variables numbered by first appearance | answers kept across runs, by shape | over every design | `canonical_renamed`, `canonical_translated_back`, `data_hides_it` (terms), with `found_wherever_it_stands` (Canonical) |
| a veto is decided when it runs, never kept | a restriction only refuses; a relaxation only admits | relative; proved over the design before settling (845efcf1). With settling the claim is about the verdict once every check has settled, not yet proved | `restriction_only_refuses_design`, `common_answers_agree` (rules) |

### Proved for a model of a part

These theorems are proved over a small model of one part, not over
`Design.v`. Each says what any system with that part must do. That
`Design.v` is such a model is argued, not proved; the argument is the
last column.

| Family | Files | The model | Why `Design.v` is one |
|---|---|---|---|
| waking in any order | Wakes.v | a store that joins, checks as monotone functions from the store to what they tell, steps in any order | a fact's `improve` is the join; a kept check run by `checked` tells what its question's rule tells; it is monotone because it reads facts only by `AtLeast` and `Final` (Monotone.v) and what a run throws away settles. Attempts holding checks back are `held_back` steps |
| what waiting keeps | Waiting.v | facts that join, checks as black boxes on one fact | **waiting in place is proved over the design**: a check kept until its fact is told ends where telling first and checking after ends (`waiting_is_in_place`, DWaiting.v). That any system must keep the check, its fact and that it has not run stays argued: a `pending` holds each |
| monotone by construction | Monotone.v | readings `Need`, `See`, `AtLeast`, `Now` over facts | `Final` is `Need` of a sealed fact, `AtLeast` is `AtLeast`; the design has no `See` and no `Now` (`only_final_gives_values`, `at_least_is_needed` are over the design) |
| joins and cycles | Joins.v | a join on answers; rounds from an assumption | `tell_fact` joins by `improve` into what is known; `rounds_found` and `rounds_again` are the iteration of `cycle_answer_is_least`, with `join_of` and `assumed` |
| laws and declarations | Laws.v, Declares.v | rules as patterns over two kinds, listed in any order | `rule` in `Design.v` is the dispatch; rules/DRules.v writes it from a listing over the design (`rule_of`) |
| records and cutoff | Records.v, Cutoff.v, Persist.v, Lower.v, DCost.v | a rule as a decision tree of looks | **proved over the design**: the record of the items read is sound (`reuse_is_sound`), and so is the record with cutoff, where each inner question is found again and nothing is asked of what its rule read (`cutoff_is_sound`, on `simulate_found`, DCutoff.v). That no record does with less: two states that differ in any item are told apart by a program (`readings_separate_store`, DForced.v). The lower bounds on what a check reads stay argued |
| the key | Canonical.v, Persist.v | a question that mentions variables, read through their order of use | **proved over the design.** A question names the variables it uses (`Ruled q uses`) and its rule runs on their view; its key is its kind and the whole binding of each variable of the view (`key_of_injective`); two asks that make one view give the same outcome wherever their variables stand (`found_wherever_it_stands`, DKey.v). Forming the view reads each used variable once, the lower bound of `key_reads_every_used_variable` |
| parts handed back | Parts.v | a rule answering part by part; a rider over it | a part's question and puts are an `Ask (Ruled q)` under `Put`s; the rider is another question's rule |

`DSimulate.v` holds the one simulation the coverage, needed-reading,
reuse and attempt proofs are instances of (`simulate`). `DCore.v` holds
what a run does to the state (`extent`, `grows`, `undo_restores`,
`told_stays_told`).

## What is assumed, and who makes it true

| Assumption | Who makes it true | Where it is used |
|---|---|---|
| A rule is a deterministic function of what it was given; the engine sees only its interactions | the engine, by construction | every theorem over rules |
| A rule depends on what its guard sees only through the values (`rule_ext`) | the engine: it computes the guard and hands the rule its values | `simulate` and what rests on it |
| Each fact's join is idempotent and commutative (`join_laws`) | the engine can check both on the values it meets | `order_free_iff`, `every_order_ends_alike`, `held_back_ends_alike` |
| Each fact's join is associative as a partial operation (`join_laws`); with the two above it is the least upper bound of an order, and refuses only where no bound exists (`improve_least`, `conflict_stays`, DCore.v) | a feature's author | `reading_later`, `tell_later` (DPersists.v) |
| Two answers each at least the other are one | a feature's author | `readings_separate_store` |
| Each fact improves finitely often in a run | a feature's author; where it fails, the budget stops the run | `every_order_ends` |
| `join_of b unit = Some b` for a question under `Every` with contributions | the question's author | the check with the unit before contributions are asked |
| A rule's continuation depends only on what is final | the engine: no rule sees a wait or a bound, and a fact is read only by `AtLeast` or `Final`. A language that searches leaves the way it took as its question's answer (rules/Trying.v) | `need_is_monotone`, `at_least_is_monotone`, waking in any order |
| A fact's join takes nothing above a final answer (`final_is_kept`) | the engine can check it when it joins a final answer | `final_is_frozen` |
| A fact more than one block tells has a join that never refuses (a union); a disagreement in it is a question asked of its final value | the language's build, from what each feature declares (#1036: external symbols, shapes and admitted blocks are such) | that a conflict an attempt catches is a function of what is final |
| Named facts are told by their owner, or are shared with a join that never refuses (`never_refuses`) | a build check, from what each feature declares (#1038, #1036) | `ends_alike` (conduct) and the order of blocks |
| A rule sees a cell's name only by identity | the engine: a cell has no order and no number a rule can read | `kept_is_the_template` (terms) |
| A fingerprint is exact on what it compares | the hash, with its probability, not by proof; within a run no print is needed | records judged across runs (`sound_iff_exact`, `no_print_is_exact`, disk) |
| A version of the rules changes whenever the rules do | the build | records that cross versions (`version_as_a_look`, disk) |
| A secret key is kept by whoever writes the store | the store's owner | only against a forger; a record is trusted for its answer (`a_wrong_answer_is_taken`, disk) |
| The constants of cost | measured in the Rust prototype, not proved | the cost rows |

**What "order-free" guarantees.** For a run whose woken checks run in any
order, attempts holding some back included, these are the same in every
order: the store at the end, with each cell under the same name, and
that the run is refused. Which tell is refused is not: of two tells that
conflict through a fact's join, the one told second is refused, and the
order of waking decides which that is (`blame_follows_the_order`,
boundary/). The blame is the same in every order where a tell says where
it was made beside what it tells (a fact keyed by the value, told once):
the refused tell then names both places (`blame_naming_both_is_order_free`).
That is a convention of the rules, and it suffices: a tell that may
disagree is attempted, and its attempt refuses with the place that
stands and its own, the same in every order (`attempted_tell_names_both`,
boundary/); the engine carries no teller's data.

## What the prototype must change to be `Design.v`

In the order to build them. Each group rests on the ones before it. Each
item names the theorem that asks for it.

### The engine: what it runs and what it keeps

1. **Outcomes.** A rule sees a result: an answer, or a refusal that
   carries data (what the question declares, or one of the engine's six
   reasons). A wait, a bound and a conflict are stops: they pass through
   `?` and every continuation, and no rule can match on them; an attempt
   lets a bound and a wait through and sees a conflict as a refusal.
   `Got` is split this way.
   `caught_bound_changes_an_answer`, `budget_only_refuses` (DBounds);
   `seeing_absence_breaks_it` (Monotone); `blame_follows_the_order`
   (boundary).
2. **A tell and a check give their rule no result.** A tell stands, or
   the run stops in conflict, with the union of the data met; the same
   for a check, which passes, is kept, or fails. The places that branch
   on a tell's refusal today become an attempt, or a reading of a final
   answer (#1038's audit: 2.7, 11.2, 13.2 and 6.8 rewrite so; 4.6 is a
   search).
   `run_tell_refused`, `run_check_refused` in Design.v.
3. **Fact keys are typed.** A fact is `Named n` (a feature's) or `Made n`
   (a cell, named with its block). A tell of a cell made under another
   block is a conflict, so a block's run changes no other block's cells.
   `blocks_keep_to_themselves` (DBlocks).
4. **Questions name their variables.** An ask names the asker's variables
   its question uses, in order of first use; the rule runs on exactly
   those (its view) and reads its scope by position in it. A question is
   its key: its kind and form and the whole binding of each variable of
   its view. Questions open, cycles and cells' paths go by the key; the
   asker's scope is given back when the question is answered.
   `found_wherever_it_stands`, `key_of_injective` (DKey).
5. **One kind of fact.** Each fact has its own join and its final
   answers. Sealing is telling a final answer; a cell is a fact whose
   every answer is final; the join takes nothing above a final answer.
   `order_free_iff`, `told_twice_iff` (Joins); `final_is_frozen`
   (conduct).
6. **Reading a fact.** Only "at least v", waiting until it is, or its
   final answer. Its value now is not a reading, and neither is "told
   yet?". A guard, read while a rule is chosen, sees only final facts.
   `at_least_is_needed`, `only_final_gives_values` (DExact);
   `at_least_is_monotone`, `now_breaks_it` (Monotone).
7. **Waiting in place.** A rule that needs an absent fact stops. A check
   that waits is kept with its question, the answer told, the fact it
   waits on, and the scope, contexts and questions open where it was
   told, and runs again there when the fact is told or improves.
   `waiting_is_forced`, `waiting_is_in_place`,
   `woken_once_depends_on_order` (Waiting); `woken_cells_are_named_by_their_maker`
   (conduct).
8. **Waking.** Woken checks run in any order; where several refuse, the
   tell is refused with the union of their data.
   `every_order_ends_alike` (Wakes); `worse` in Design.v.
9. **Attempts.** An attempt sets aside the checks kept before it, so a
   tell inside wakes only its own. It settles: where a check it kept
   still waits, it stops with that wait. A kept attempt wakes the checks
   set aside as it ends.
   An attempt is the one place a conflict of its body is seen: as a
   refusal, with the attempt taken back. A check kept outside it that
   refuses as it ends is a conflict of the work around it: the attempt
   is kept, and the attempt around it sees the conflict.
   `attempt_settles_its_own` (catalogue); `held_back_ends_alike`
   (Wakes); `run_attempt_conflict` in Design.v.
10. **What is thrown away settles.** A refused attempt, a refused question
   and a round run again keep no check that still waits; otherwise the
   outcome is that check's wait. An answered question may leave checks
   kept.
   `run_attempt_unsettled` in Design.v.
11. **Cells.** A rule makes a hole (`NewCell Hole`) or a name (`NewCell
   Name`). A name is named by the questions open above it and its step in
   the innermost rule: one per question, the same at every ask. A hole is
   named by its whole place, the steps of the rules above it: fresh at
   every ask. A step is a cell made or a question asked. `Cell` has no
   `Ord` and no number open to rules.
   `asked_twice_names_alike_holes_apart` (DKey);
   `identity_is_what_made_it`, `top_level_cells_alias` (conduct);
   `threads_name_cells_alike` (catalogue); `kept_is_the_template`
   (terms).
12. **The verdict.** A run reports `Answered` only where it keeps no check;
   otherwise `Undecided` with the facts its kept checks wait on.
   `settled_verdict` in Design.v; `done_iff_grounded`,
   `stuck_has_stuck_need` (conduct).

### What a rule's author writes

13. **`otherwise` goes.** The question's author writes it as a rule that
    names anything.
    `otherwise_is_a_rule` (Declares).
14. **Postponing is a tell.** The places that match on a wait today
    (`argument`, an `attempt` with a fallback after a wait) tell a
    computed question instead, kept until what it waits on is told.
    `waiting_is_in_place` (Waiting); `need_is_monotone` (Monotone).
15. **Refusals carry data.** Rules branch on what a refusal carries, never
    on a stop.
    `caught_bound_changes_an_answer` (DBounds).
16. **`Every`.** A veto runs as a check of a question its feature owns,
    decided when it runs, never kept. Contributions are first checked
    with the join's unit as the answer told, then asked and joined: a
    refusal over a wait over the joined answers.
    `every_is_order_free`, `one_refuses_contributions` (Laws);
    `outcomes_order_free` (rules/Listing.v);
    `restriction_only_refuses_design` (rules).
    In the prototype (#1035, at 55052c1a) no veto at `Valid` waits today,
    but by the order of `typing::admit`, not by the engine: `Valid` is a
    question like any other. Two places rest on convention:
    `levels::statements` takes a wait for "states nothing" (a rule seeing
    a wait, which item 1 removes), and `classes::class_by_head` would wait
    forever on a cell that is not a block. A veto may read finished
    records and facts of blocks already admitted, and refuses where
    something is missing.
17. **Whoever searches leaves the way it took** as the answer of its
    question. The kernel follows that answer and checks it.
    `followed_order_free` (rules/Trying.v).
18. **Terms.** A mention of a cell carries a term for each variable of its
    scope. Whether a cell may be filled (a hole) or never (a name) is a
    fact told when it is made. Sites, blocks and defined cells are names,
    not data. `Value` equality is not open to rules. A step is taken only
    where asked.
    `contextual_commutes`, `one_cell_cannot`, `told_at_making_can`,
    `made_eagerly_never_answers` (terms).

### What is checked when a language is built

19. **One precision per pattern** for each subject a `One` question
    dispatches on.
    `one_never_ambiguous` (Laws).
20. **A feature's rules name only its own kinds and tell only its own
    facts.**
    `extension_keeps_answers` (Laws); `untold_stays_untold` (catalogue).
21. **Each kind's `map` is derived** from one number of variables per
    part, in place of piece, under and list.
    `slots_are_forced`, `used_is_forced` (terms).
22. **A question under `Every` with contributions has a join whose unit
    changes nothing** (`join_of b unit = Some b`), and a veto's question
    is owned by its feature.
    the check with the unit in item 13; `restriction_only_refuses_design`
    (rules).

23. **A fact more than one block tells has a join that never refuses**
   (a union). A disagreement in it is a question asked of its final
   value, as LUS6006 is for external symbols (#1036). The join's laws:
   idempotent and commutative, checked by the engine on the values it
   meets; associative, promised by the author.
   `join_laws`, `conflict_stays` (DCore).

### What the engine keeps across answers

24. **The record of an answer** keeps what each read found, by value,
    never by a run's handle, and for each question it asked, that
    question's key and what it gave (answer, tells, cells). A part hands
    back its question and its puts; `parts` and `FactsTold` are two
    readings of that record. A kept answer's open cells are a template's
    parameters.
    `cutoff_is_forced`, `cutoff_reuses_more` (Cutoff);
    `handle_is_not_a_read` (Persist); `answer_and_change_suffice`
    (DEffects); `question_is_forced`, `puts_are_forced`,
    `absolute_scope_is_wrong`, `told_is_forced` (Parts);
    `askers_share_no_hole` (terms).
25. **The key** of a question is its kind (a name), its canonical form,
    and the types of the variables it uses, numbered in order of use,
    with the answer translated back.
    `key_is_forced` (Persist); `found_wherever_it_stands`,
    `positions_miss_it` (Canonical); `canonical_renamed` (terms).
26. **The index of readers.** For each look, the answers whose record
    holds it, kept across runs and written as the records are.
    `judging_reads_every_entry`, `index_finds_exactly_the_redone`
    (conduct).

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

## The machine: the design run in any order

`Machine.v` runs the design's surface (the verbs, questions, puts and
declarations of `Design.v`) with nothing run again: a task that cannot
go on is blocked where it stands, each attempt, trial, round and block
is a group with its own layer of the store, and a group takes a step of
its own only where nothing inside it can move. A choice is the least
stage, then the earliest place. Inside a round, what is told of a fact
made outside it stays the round's until the round is kept, and no read
sees it before, so no read sees less after a step than before. A body,
and a block's question, answer their group only from the group itself:
one a trial took waits until the trial is kept or gives it back.

The Rust engine also requires a computation (`require_that`): a body
whose refusal is a conflict. `Machine.v` has no such verb; it is a
required question whose rule is the body, with no key, no view of its
own and no memory, so the machine's requirement stands for it.

An action is a question's code the language reads as one (`role_of`):
a check of it posts it, and it runs once in the group it is posted in
and in each group inside, a group that lists it or one around it taking
no step for it; the equation the machine posts where two values meet at
a hole is posted the same way. The Rust engine posts an action by its
key, the action on its view, as `Machine.v` lists it by its key and the
answer its check requires; the search's language makes the answer part
of the action, so the two name the same posts. A code may also be read
as whether any of the holes it names is filled (`AnyFilled`), which the
Rust engine reads after a `Watch` of each hole. A hole's description
(`luminus_rules::hole`) is not in `Machine.v`: Design.v's surface, which
the catalogue builds against, has no value a hole is made with. It is
kept in the space that made the hole and goes with it, as the holes a
group made are, which is all that orders could tell apart. The memory's
posted actions are not in the proofs either: they are in
`rules/Memory.v`, which `rules/check.sh` does not reach today.

The Rust engine also opens an attempt in the order of the source
(`Order::Source`): of its tasks that can step, the one at the earliest
place steps. That is a choice of `pick`, which every order theorem
already covers. Such an attempt logs the conflict that fails it, as a
try's is logged. The log is no part of `alike`, and no step reads it, so
the theorems hold as they stand. The attempt's refusal stays
`taken_back`: a refusal that named the first conflict would follow the
order for an attempt of the engine's own order, and is a value its
waiter reads.


from: a set that many rules add to. A settled group with no item left
freezes such a fact, at what was told of it or else the value it starts
from (`held_whole`), where a task inside it waits to read it (`Final`)
and the fact is told on the group's line to its frame, and gives each
such reader that value. The proofs hold for any starting value; the
join's identity is the one that makes a fact nothing told read as one
told it, and the Rust engine checks that law on the values it meets. A write that then moves what the group sees of the
fact, a tell or a kept group's join, leaves the fault as the only step
(`enabled`, `faulted`): the run ends with Root alone, and the log names
the fact, the group that froze it and the group whose layer moved it.
Whether a run faults follows the order where a conflict can drop the
writer first: the search has a program that faults in one order and is
refused in another. So the theorem for freezing is quasi-confluence:
two runs that end without taking the fault end alike. It is proved by
tiling the steps of tasks and groups with the fault check left out
(`does`): two of them from a reached machine meet again within one step
each, and a run that never takes the fault is a run of them.

The Rust engine (`compiler/crates/luminus_machine`, `freezing.rs`)
freezes as Machine.v does, and differs where its structure makes a
condition hold by itself or a scan cost the size of a space:
- Only a block's fact can be read whole. The engine holds a hole final
  at any value it holds, so a `Final` read of a hole steps as soon as
  the hole is filled, and no freeze is left for it to wait on.
- Of several facts one space may freeze, it freezes the least by kind,
  then by the word of the form; Machine.v the greatest code. Any order
  the facts fix serves the proof. A form that interns itself has the
  word of its interning, which can follow the order of the run: two
  facts of one kind, with such forms, read whole in one space at once,
  may then be frozen in either order.
- The fault ends the run where it stands: `run` gives `Faulted`, and
  `Machine::fault` names the fact, the space that froze it and the space
  whose layer moved it, each by its place. Machine.v leaves Root alone
  and puts `FedBack` in the log. No step reads either.
- `moved_frozen` is not a scan of every frozen fact at every state. Each
  fact keeps the spaces that froze it, and the engine checks, after each
  step, the facts whose layer the step changed, and at a round kept,
  those told inside it. What a space sees of a fact changes only so: a
  layer it sees changes, or a round kept shows what it held back. As in
  Machine.v, a kept space whose later join conflicts moves nothing,
  since the check comes after the whole step.
- A task waiting to read a fact whole is listed, as it is counted, on
  each space that may freeze the fact for it: from its own space out to
  the fact's maker, those that are told it on their line to their frame,
  but rounds. A space reads its list, not every task inside it.
  `Machine::audit` holds the list to the scan at every quiet state.
- A run that read a fact whole is not kept by the memory: the value
  depended on the space having settled, which no record can check where
  it is taken. Machine.v's `replays` holds with freezing in, but a
  freeze is a group's step, not a step of the run's task.

`machine/quick.sh` checks it in about a minute and a half: every case
of the catalogue against `Design.v` (143 alike; 17 where `Design.v`
waits and the machine refuses the block and names what it waited on; 2
explained), every counterexample found so far in every order, about
4,000 systems of the search's families and a random search, each in
every order, comparing verdicts with `Design.v` and checking every
invariant below on each state, about a million, and on every machine
a set-aside trial gives back. Seven programs read a fact whole, each in
every order: a total after three writers, a write after the freeze that
changes nothing, two that move the total (both fault in every order),
one beside a conflict (faults in one order, refused in the other), a
trial that reads its frame's total with its own, and a total read before
a choice of its own space (refused as stuck). Local confluence is
checked on the pairs of steps that reach no moved frozen fact.
`rules/check.sh` builds the proofs against Machine.v, in about a minute
and a half.

The theorems of this table are of Machine.v as it was at `f141ee57`,
where a hole was a cell filled once. Since the holes became a store of
equations, `rules/check.sh` builds to `rules/Alike.v`, with `alike`
restated over the store: a layer's owned facts by their latest value,
its equations as a multiset. `rules/Respect.v` stops at
`layer_of_alike`, the first lemma that reads a layer whole. What the
store gives is proved in `rules/StoreOutcomes.v`, and its fuel is
enough for every unification (`unify_fuel_enough`). The search checks
on every state it reaches that alike machines step alike, that the
layers of every chain agree as a step ends, and local confluence, on
every program of the holes' store by hand and at random, with
attempts, trials and rounds nested (`search/README.md`, "The holes'
store"); nothing fails. `rules/README.md`, "The holes' store", says
what is left.

| What | Theorem (file) | Rests on |
|---|---|---|
| alike machines step alike, for every rule, the freeze and the fault in | `alike_step` (rules/Respect.v) | nothing: closed |
| two runs that end without taking the fault, end alike, for rules where no question assumes anything of itself (later stages, items and trials in) | `ends_alike_unrounded` (rules/Closing.v), from local confluence of `does` (rules/DiamondTasks.v, rules/DiamondGroups.v) and the tiling lemma (rules/Tiling.v); no run is asked to end | the invariants of a reached machine, admitted in rules/Invariants.v |
| two runs that end without taking the fault, end alike, for every rule | `ends_alike` (rules/Closing.v), the cases of a round kept as its rule answers in rules/DiamondRounds.v | the same invariants |
| such rules reach no round | `reached_unrounded` (rules/Unrounded.v) | nothing: closed |
| two tasks never make one hole, and none makes a hole made already: two runs of one question at once, on any threads, make and fill holes apart | `holes_made_once` (rules/HolesMadeOnce.v), from `places_fresh` | the invariants of a reached machine (`reached_full`) |
| the invariants of a reached machine | `reached_wf` and the others (rules/Preserved.v) | 7 step lemmas, admitted: a group cleared, kept or resumed, and a trial opened or given back; the freeze and the fault are proved (`gstep_freeze`, `step_fault`) |

## Not proved

- **The late write in every order or none.** It does not hold: a write
  that moves a frozen fact beside a conflict that drops the writer
  faults in one order and is refused in the other (search, "a write
  after the freeze beside a conflict"). It would hold where nothing can
  drop a writer, which no rule can promise.
- **The invariants of a reached machine, in seven steps.** rules/Preserved.v
  proves them but for clearing, keeping and resuming a group and for
  trials. The search checks every invariant on every state, but for the
  clauses about hole names (`places_fresh` clauses 3 and 4,
  `holes_apart`) and those about a task's continuation (`terminal_shape`,
  `waiters_shaped`), which compare cell codes and closures.
- **Which conflict a refused block's log names first** follows the
  order the machine runs in; the verdict does not.
- **That a run ends.**

- **A refused block does not say what conflicted.** A block's rule is its
  try, an attempt, and an attempt gives its continuation one fixed
  refusal for any conflict of its body. The subject, the value and the
  place the stop carried end there: the block's verdict says it was
  refused by a conflict and nothing else, and nothing is left in the
  store (#1038: a block that tells one fact 5 and then 6). The design
  owes a way for that data to leave that no rule can act on.

- **That `Design.v` is a model of each part proved over a small model.**
  See "Proved for a model of a part": records and the key are proved
  over the design; the others are argued.
- **Two asks of one key from one place, in `run`.** `run` answers a
  question again rather than taking it from the store, and a cell's path
  names the asks above it by key, not by occurrence; so two asks of one
  key from one rule make cells of one name, where every take should get
  fresh cells (terms/Kept.v). Naming an ask by its place among its
  asker's steps, as a cell is, closes it.
- **What cells a value mentions.** One function from a value to the cells
  it mentions, a parameter of the design like `improve` and `final`, at
  one price: the signature of every relation and theorem changes, and
  every peer ports once. It would buy three things: refusing at its first
  ask a rule that tells a name a value mentioning a hole of its own run
  (today it is refused at its second ask, which makes another hole);
  `answered_once` for rules that make holes, up to the names of the holes;
  and terms/Kept.v over the design. The real elaborator keeps the first
  by its order (a member's type is told whole, after its unknowns are
  settled, #1036), and every made-once case of catalogue/ tells a name
  only a value with no hole in it (#1038).
- **`answered_once` with checks.** For checks kept and settled within the
  run; holes wait on the cells-of-a-value parameter above.
- **Every effect with checks kept.** `every_behaviour_is_a_program` and
  `every_keeping_change_is_made` hold on a store with no check kept; with
  checks kept, a tell also wakes them, which the waking rows describe.
- **A kept answer taken again with fresh holes.** `asked_again`
  (DFresh.v) is proved, but it is empty for holes renamed by place. Its
  hypotheses ask the renaming of places to commute, at every place, with
  beginning a rule and with a step on; `[1]` is a step on from both `[]`
  and `[0]`, so the only such renaming is the identity
  (`moved_is_identity`, DFreshInstance.v). So a hole is renamed only
  through its block's key, and the theorem says nothing of the same
  question asked at two steps, or under two stacks of questions open.
  Closing it relates places only on the subtree the question's run
  reaches.
- **Restriction and relaxation over the settled verdict.** Proved over
  the design before settling (845efcf1), not over `settled_verdict`.

## The root's theorems over the machine

What each theorem printed by `Assumptions.v` becomes where `Machine.v`
runs the design. Nothing is ported yet. Kinds:
- **stands**: about the surface, the store, the joins, the records or a
  small model, with no run of `Design.v` in it;
- **restated**: about running, and true of the machine; the line gives
  it in the machine's terms;
- **goes**: about something the machine does not do; the line names
  what takes its place, if anything;
- **reuse**: a theorem of the memory, treated after the table.

| File | Theorem | Kind | Over the machine |
|---|---|---|---|
| Records, Cutoff, Persist, Lower, DCost, Canonical | `record_is_forced`, `absorbing_implies_cutoff`, `chain_space`, `cutoff_is_forced`, `cutoff_reuses_more`, `answer_read_is_maximal`, `handle_is_not_a_read`, `keeping_is_a_policy`, `key_is_forced`, `merged_reads_miss_reuse`, `check_reads_every_item`, `restoring_writes_every_change`, `cutoff_finds_every_inner_answer`, `key_reads_every_used_variable`, `positions_miss_it`, `translated_back` | stands (16) | records and keys over small models |
| Joins, Laws, Declares, Parts, Monotone | `cycle_answer_is_least`, `cycle_rounds_are_forced`, `order_free_iff`, `told_twice_iff`, the six of Laws.v, `answered_is_forced`, `otherwise_is_a_rule`, the five of Parts.v, the four of Monotone.v | stands (21) | joins, listings, parts, reads over small models |
| Waiting, Wakes | the seven of Waiting.v, the four of Wakes.v | stands (11) | models of waiting and waking; over the machine, `ends_alike_unrounded` (rules/Closing.v) |
| Design, DCore | `at_least_reads_up`, `fact_of_code_code`, `conflict_stays`, `improve_least` | stands (4) | the joins and the codes |
| DKey | `key_of_injective`, `path_of_code_code`, `asked_twice_names_alike_holes_apart` | stands (3) | the machine names cells by `cell_name` |
| DNeeded, DPuts | `each_put_is_the_one`, `puts_exact` | stands (2) | a put's edit; the machine's `entered_put` is `enter` written again, and should call it |
| DCore | `extent` | restated | a put's or a question's `Back` frame gives back the scope, contexts and questions open it held |
| DCore | `grows`, `told_stays_told` | restated | along a step that drops no group, what each group sees of a fact (`held`) only goes up its join |
| DCore | `undo_restores` | restated | a dropped group leaves every layer outside it as it was |
| DWork | `tell_writes_one`, `undo_takes_back_what_was_written` | restated | a tell adds at most one entry to one layer; a dropped group's layer goes whole |
| DPersists | `reading_later`, `tell_later` | restated | a read that answered answers alike from any machine whose groups see more (rules/DiamondTasks.v) |
| DCoverage | `readings_decide` | restated | machines `alike` take alike steps (`alike_step`, rules/Respect.v) |
| DExact | `at_least_is_needed`, `only_final_gives_values` | restated | without `AtLeast`, no task tells a fact absent from one not final: `Final` is blocked on both |
| DNeeded | `needed_look`, `needed_tell`, `needed_new_cell` | restated | a task that never makes a reading cannot tell apart machines that differ only in what it sees; without a tell no layer changes; a step that makes no name keeps the place |
| DKey | `found_wherever_it_stands` | restated | a question's task (`entered`) depends on its key, its view and the questions open, not on the asker's place |
| DBlocks | `blocks_keep_to_themselves` | restated | a task changes no layer outside its frame's chain, and a tell of another block's fact fails |
| DHeadline, DNet | `every_behaviour_is_a_program`, `runs_keep`, `every_keeping_change_is_made` | restated | over tasks: each change of the store a task makes is a tell it was allowed (`made_here`) |
| DForced | `readings_separate_store`, `state_is_forced` | restated | each part of a task and of a group is read by some step; to be proved, not only restated |
| DChoosing | `a_default_needs_its_stage`, `a_default_told_where_written_conflicts`, `the_stage_orders_what_the_text_does_not` | restated | the same programs on `run`: items are chosen by stage, then place |
| DEffects | `answer_alone_is_not_enough` | restated | the same program on `run` |
| DChoosing | `mark_is_read` | goes | no mark: a tell is judged by its frame's group (`made_here`) |
| DSimulate, DCutoff | `simulate`, `simulate_found` | goes | the induction over the seven relations; the machine's tool is the diamond (rules/Diamond.v) |
| DBounds | `budget_only_refuses`, `caught_bound_changes_an_answer` | goes | `run` is itself the evaluator with fuel, and no attempt catches a bound |
| DWaiting | `never_bounded`, `waiting_is_in_place` | goes | no bound stop; a blocked task is its continuation, so waiting is in place by construction |
| DKept | `every_part_of_a_kept_check_is_read` | goes | no check is kept and run again: a check is a task |
| DUnique | `kept_apart`, `start_apart`, `settled_apart` | goes | owed in its place: no two groups share a name (`gid`), groups being named by place |
| DFreshInstance | `moved_is_identity` | goes | with DFresh's place laws |
| DReuse | `reuse_is_sound`, `cutoff_is_sound`, `memory_asks_again` | reuse | below |
| DOnce | `answered_once`, `answered_once_asking` | reuse | below |
| DMemory | `asked_alike`, `answered_once_by_key`, `cutoff_by_key` | reuse | below |
| DFresh | `asked_again`, `renamed_runs_alike`, `taken_again` | reuse | below |
| DEffects, DKept | `answer_and_change_suffice`, `told_is_not_in_the_store` | reuse | below |

Counts: 107 printed; 57 stand, 25 are restated, 12 go, 13 are reuse.

**The memory over the machine.** The rule an implementation follows to
reuse an answer. Nothing checks it yet but the argument below; the
implementation's test against the machine (the same programs, with
reuse and without) is what will.

An answer is what a question's task returns to its `Back` frame. A
record of it holds:
- the key: the question's kind and view;
- each read the run made, with what it answered and the group whose
  chain it was read through;
- the contexts in force it read;
- each question it asked whose key was open, with the value assumed:
  the answer depends on those, and on nothing else of the stack;
- what it told, each tell with its fact and value; and the cells it
  made, named relative to the place the question was asked at.

When a record is made: once the question's run has finished whole, its
answer returned and every task it spawned ended (its checks passed, its
attempts closed, no item of it left to choose). Before that, the answer
is not the whole of what the question does: a check still running may
yet fail. A question that asks itself is recorded once its round is
kept.

Where a record is taken: where the same key is asked, in a group whose
chain contains the group each read was read through, with the same open
keys holding the same assumed values, and none of the record's groups
dropped. It is not taken where its key is itself open: there the
question answers from what it assumes.

Why it is sound:
- Every read the machine answers is a threshold read (`AtLeast`,
  `Final`, the scope, the contexts, the questions open), and what a
  group reads of a fact only goes up while the group stands, also inside
  a round, where a read leaves out the round's provisional tells. A
  group whose chain contains the reading group reads at least as much.
  So each recorded read answers alike where the record is taken, and the
  run, done again, would take the same steps: taking the record is doing
  it again.
- Taking it does its tells again, by the machine's tell, in the asking
  group, with its cells renamed to the new place; a conflict met there
  is met as it would be by running it.
- Dropping a group ends every record read through it.

## The design and the Rust code

| Rust (`engine.rs`, `derived.rs`) | Design.v |
|---|---|
| `Cx::ask` of a question a rule answers | `Ask (Ruled q)` |
| `Cx::ask` of a fact | `Ask (AtLeast f v)`, `Ask (Final f)` |
| `Depth`, `TypeAt`, `ValueOf`, `InForce`, `NewCell` | `Depth`, `TypeAt`, `ValueAt`, `InForce`, `NewCell`, on the rule's view |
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
