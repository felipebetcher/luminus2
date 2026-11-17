# The least engine that meets the criteria

A Rocq model of the engine of `scratchpad/store/`, and proofs that its
design is the least that meets the criteria below. `./check.sh` builds
it in a few seconds, with Rocq 9.2 in the opam switch `luminus-model` and
only its standard library. `Assumptions.v` prints what each theorem rests
on. Every one is closed under the global context: no axiom, nothing
admitted.

## It serves every case that can be written

`Headline.v`. A *behaviour* of a rule is any way of deciding, from what
it has been given so far, what to read next, and at the end what to tell,
how many cells to make and what to answer: any decision tree over the
readings, of any size, each choice any function of the answers before.

- `every_behaviour_is_a_program`: every behaviour is a program of the
  verbs that does, at every state, exactly what the behaviour does.
- `what_is_out` (`net_effects_exact`): a change of the state is made by
  some program exactly where it keeps the guarantees.

What is in: every behaviour, for any rule whatever. Trying, putting in
force for an extent and asking a question a rule answers are ways of
writing one; their outcome is again an answer and a change of this kind
(`extent`, `undo_restores`, `grows`).

What is out, and why:
- behaviours that overwrite or forget what was told, forget a cell, or
  leave in force what was put. Each breaks a guarantee
  (`outside_operations_break_guarantees`).
- behaviours that choose at random, or read an answer still being found.
  Both are out by the one assumption made of a rule: it is a
  deterministic function of what it was given. An answer still being
  found depends on the order the engine works in, not on the state.

The catalogue of what the kernel and elaborator ask (#1036, #1038) is
not "all cases". It is evidence that the list of criteria is complete.
The state is forced by the criteria, so a real need that no criterion
covers would be a new criterion, and perhaps a new part.

## What is assumed, and who makes it true

Every theorem holds of `Design.v` under these assumptions and no others.

| Assumption | Who makes it true | Where it is used |
|---|---|---|
| A rule is a deterministic function of what it was given; the engine sees only its interactions | the engine, by construction: a rule learns of the world only through the context | every theorem quantifying over rules |
| A rule depends on what its guard sees only through the values (`rule_ext`) | the engine, by construction: it computes the guard and hands the rule its values | `simulate` and what rests on it |
| Each fact's join is a semilattice: commutative, associative, idempotent | a feature's author, for each fact it declares | `order_of_telling`, `order_free_iff`, `every_order_ends_alike` |
| Each fact improves finitely often in a run (its join has no rising chain without end) | a feature's author; where it fails, the budget stops the run, and a limit only refuses | `every_order_ends` |
| A rule's continuation depends only on what is final | the engine, by construction: no rule sees a wait or a bound; a fact is read only by `AtLeast` or `Final`. The one exception is a language that searches, which must leave the way it took as the answer of its question | `need_is_monotone`, `at_least_is_monotone`, waking in any order |
| The constants of the cost model | measured in the Rust prototype, not proved | the cost rows |

**What "order-free" guarantees.** The guarantee that replaced
"deterministic": for a run whose woken checks run in any order, these are
the same in every order:
- the store at the end;
- whether a tell is refused.

Which refusal a refused tell reports is the same too: waking goes on past
a refusal, and the tell is refused with the least datum of the refusals
it met (`worse` in `Design.v`; item 11 below).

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
| waking in any order, checks waking checks: the store at the end is the least that every check leaves unchanged | the order of waking changes nothing | relative (checks monotone) | `every_order_ends_alike`, `the_end_is_least` |
| that waking ends | a run ends | assumption on each feature's join: each fact improves finitely often, and finitely many facts are told | `every_order_ends` |
| a wait that no rule sees: a check that needs an absent fact waits, and postponing is the engine's (telling a computed question) | the order of waking changes nothing, by construction | over every design (facts told once) | `need_is_monotone`, `seeing_absence_breaks_it`, `waiting_is_in_place` |
| a fact that improves is read as "at least v" (waiting until it is), or sealed and then read as a fact told once; never its value now | the same, for facts that improve | relative | `at_least_is_monotone`, `now_breaks_it` |
| for cutoff, an inner question's output: its answer, what it told and the cells it made | early cutoff where questions tell | over every design | `answer_and_change_suffice`, `answer_alone_is_not_enough` |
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
| `assumed`'s rounds: finding again from the assumption, once per answer | a question that asks itself, seen only by running its rule | over every design (no solver runs the rule fewer times) | `cycle_rounds_are_forced` |
| the key of a question across runs: its shape, with no run numbering, names, places of variables or module in it | answers are kept from one run to the next, by shape | over every design | `key_is_forced`, `run_numbering_is_excluded` |
| a question's name (or its structure): what identifies its kind across builds | answers are kept from one run to the next | over every design, given that criterion | `key_is_forced` (a build's own number for a kind is set aside) |
| a record keeps what each read found, by value | a record is judged in another run | over every design | `record_is_forced`, `handle_is_not_a_read` |
| the record of an answer: its own reads, and for each question it asked, that question and its answer; judged by finding that answer again | every answer that can be reused is (early cutoff); no more kept per answer than must be | over every design | `cutoff_is_forced`, `absorbing_implies_cutoff`, `cutoff_reuses_more`, `chain_space` |
| the key of a question: its kind (a name or its structure), its canonical form, and the types of the variables it uses in the order it uses them; no level, no handle | the same shape wherever it stands, in any run | over every design | `key_is_forced`, `found_wherever_it_stands`, `translated_back`, `positions_miss_it` |
| which records are kept | cost | a policy: forces nothing of meaning | `keeping_is_a_policy` |
| nothing about one feature | nothing is about one feature | no part: a feature is new questions and rules | `every_operation_is_a_program` |

### The findings among these rows

- **`otherwise` is not forced.** Under `One` it is a rule that names
  anything. Under `Every` it is the join's unit. Either way, the
  question's author can write it as a rule.
- **What the cache's requirements force that the engine does not have
  yet.** `Cutoff.v` and `Canonical.v` now put each of these into the
  model:
  - *A read of another question merges that question's reads into the
    asker's record.* In Rust this is `used`; in Reuse.v the record of
    `within` does the same. It is sound but not maximal: the asker is
    redone where the inner question's reads changed and its answer did
    not (`merged_reads_miss_reuse`). The forced record keeps the inner
    question and its answer, and judges it by finding that question's
    answer again (early cutoff). This costs reuse within one run too.
  - *Reads are named by a run's own handles.* The engine names them by
    an entry's number, the scope's address and a table's number. A
    record judged in another run must keep what each read found, by
    value or fingerprint, under a key with no run numbering
    (`handle_is_not_a_read`, `key_is_forced`).
  - *Reads of the scope are by position* (a level, a mask of levels).
    "The same shape wherever it is" sets positions aside, so the key and
    the reads must name the variables a question uses canonically,
    numbered in the order they appear, with the answer translated back
    (`key_is_forced`). A hole decided with other facts in scope is found
    again only so.
- **A question's name is forced, now that keeping answers across runs
  is a criterion.** A build's own number for a kind is set aside by
  "the same shape", so the key must identify the kind by something that
  holds across builds: a name, or the question's structure.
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

### The record and the key, settled

- **One record.** An answer keeps what it read itself, and for each
  question it asked, that question and its answer. It is judged by
  finding each answer again, once in a run. This record is forced over
  every design (`cutoff_is_forced`). It reuses everything the record that
  absorbs the inner reads reuses (`absorbing_implies_cutoff`), and
  strictly more (`cutoff_reuses_more`). It keeps one entry per thing
  looked at: along a chain of n questions, about 2n entries in all,
  where the absorbing records keep about n²/2 (`chain_space`).
- **What a check costs.** Each look is read once, and each inner answer
  is found again once in a run. No sound check reads fewer
  (`check_reads_every_item`). Where a rule's work is only its looks,
  judging the record costs what running the asker again costs with
  every inner answer found in memory. The gain is in what is kept, and
  in not running the rule's own computation, not in the count of looks.
- **One key, one mechanism for "a question does not know where it
  stands".**
  - The key is the question's kind, its canonical form and the types of
    the variables it uses, in order of use (`Canonical.v`).
  - A part handed back by its question and its puts (`Parts.v`) is the
    same mechanism seen from the asker. The puts are the types of the
    part's own variables; the asker's variables the part uses are read
    as types.
  - A whole scope is never kept (`absolute_scope_is_wrong`).
- **Where this holds in the full model.**
  - `cutoff_is_forced` is stated over any kinds of look, so it covers
    entries of the scope, facts found or found empty, facts that improve
    (a read of the fact's value), and contexts.
  - A question that tells facts: for cutoff, its output is its answer
    with what it told and the cells it made (`answer_and_change_suffice`).
    The answer alone is not enough (`answer_alone_is_not_enough`).
  - Inside a cycle, a question that reads the head's assumption saw, in
    the last round, the head's final answer. The last round starts from
    the answer and changes nothing (`cycle_answer_is_least`). So its
    record is its own reads with the head and that answer: the record
    with cutoff, the head being the inner question. Argued from that
    theorem; the engine today makes such answers new each time (gap 7),
    which is coarser and sound.
- **Nothing proven before changes statement.**
  - `reuse_is_sound` (`Reuse.v`) is, as stated, the soundness of the
    absorbing record. That record is sound and not maximal.
  - `record_is_forced` (`Designs.v`), with the inner answers as looks,
    is `cutoff_is_forced`.
  - `answer_read_is_maximal` (`Persist.v`) is one case of it.
  - The semantics of `Model.v` is unchanged, so the guarantees and
    exactness stand as they were.

## What the engine changes, once: the difference between the prototype and `Design.v`

1. `otherwise` goes: the question's author writes it as a rule that
   names anything.
2. A part hands back its question and its puts, not an entry and a
   whole scope.
3. `parts` and `FactsTold` become two readings of one record.
4. `Got` is split: a stop (a bound) passes through `?` and `attempt`,
   and no rule can match on it.
5. The record of an answer keeps, for each question it asked, the
   question and its answer, not that question's reads (early cutoff).
6. Reads are kept by what they found (value or fingerprint), never by a
   run's handle (entry number, scope address, table number).
7. A question's key is its kind (a name), its canonical form, and the
   types of the variables it uses, numbered in order of use; the answer
   is translated back.
8. A wait is seen by no rule, as a bound is not. A rule that needs an
   absent fact stops and is run again when it is told. Postponing is the
   engine's: the rule tells a computed question, which is kept until
   what it waits on is told. The places that match on a wait today
   (`argument`, an `attempt` followed by a fallback after a wait) become
   such tells.
9. A fact that improves is read only as "at least v", waiting until it
   is. A fact whose final answer is needed is sealed, and is then read
   as a fact told once. Its value now is not a reading.
10. A woken check that read a fact that improves runs again when it
    improves (done, `55052c1a`). With 8 and 9, every check is monotone
    by construction, and the order of waking changes nothing.
11. Where waking meets several refusals, the tell is refused with the
    least datum among them (`worse` in `Design.v`), not the first one met,
    so the refusal reported is the same in every order.
12. A refusal carries data: a refusal type the question declares beside
    its answer type, or the engine's reason. Rules branch on it.
13. One kind of fact: each fact has its own join and its final answers.
    Sealing a fact is telling it a final answer; refusing what comes
    after is a law of its join. A cell is a fact whose every answer is
    final.
14. A guard, read by the engine while it chooses a rule, sees only facts
    whose answer is final; a rule whose guard is absent falls through to
    the next by precision.
15. The rules of an `Every` question run as checks, none stopping the
    others, and combine with a refusal over a wait over the joined
    answers (rules/Listing.v).
16. Whoever searches leaves the way it took as the answer of its
    question; the kernel follows that answer and checks it, and does not
    search among ways (rules/Trying.v).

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

- **The canonical key as a function of terms.** `key_is_forced` is about
  any key and any notion of "same shape". It does not build the
  canonical form of Luminus terms (variables numbered in order of
  appearance, levels, slots); that is work on how a term is held.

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
