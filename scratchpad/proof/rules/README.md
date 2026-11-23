# The structure of rules and features

What sits on top of the engine: how a rule is chosen for a question, how
a feature adds rules, how one rule text serves the kernel and the
elaborator, and what a rule's form must be. Most files are over the
engine of `../Model.v`; `Reached.v`, `DRules.v`, `Guarded.v` and
`Trials.v` are over the final design, `../Design.v`. `./check.sh` builds every file in a directory of
its own, in about a minute and a half where it reaches the end (today it
stops at `Respect.v`: "The holes' store", below), with Rocq 9.2 in the opam switch
`luminus-model`, against `../Machine.v` (below, "Facts read whole").
`Axioms.v` prints what each theorem of the rules rests
on: every one is closed under the global context. The order theorems over
`../Machine.v` (Invariants, Independence, Alike, Respect, Preserved,
Tiling, Unrounded, Diamond, DiamondTasks, DiamondGroups, DiamondRounds,
Closing) rest on
what `../README.md` says under "The machine". `StoreOutcomes.v`, what
the holes' store gives, rests on nothing; its theorems take as a
hypothesis that terms have a finite size.

## The kinds of feature

A feature adds rules, never code to the engine. Judged by what its rules
do to the base's answers, it is one of these.

| Kind | What it keeps | Theorem | Condition | Who makes the condition true | In the prototype |
|---|---|---|---|---|---|
| Extension | no run of a program that does not use it changes | `extension` (Features.v), `extension_design` and `extension_design_back` (DRules.v) | *confined*: each rule answers a question the feature owns or names a kind it owns; the program and the base's rules ask and check only questions the feature names no rule for | the engine, when the language is built, from what each feature declares it owns | `generative`; the rules of `levels` for the universe, once the base asserts no universe |
| Guarded extension | no run of a program that does not use it changes | `guarded_extension`, `guard_no_passes`, `guard_not_final_waits` (Guarded.v) | each of its rules for a base question, under `One`, is guarded by a fact final where its test says no; where the fact is not final the question waits, never another answer | safety: nothing; liveness: the fact is told for every subject, which a guard holds by reading what the base already tells of every subject (a declaration's attributes) with its own test | `opacity`, `equations`, `records` |
| Restriction | no answer changes; it only refuses | of the settled verdict, `restriction_settles` (Settled.v); step by step, `restriction_only_refuses` (Restriction.v) | the base is strict (a refusal or a wait of what a rule asked ends the rule) and blind to the feature's facts; each veto answers the unit of its question's join, refuses or waits, and changes only facts the feature owns | blind: types (a rule generic over the language cannot name the feature's facts); strict: the language, a kernel that follows the way each comparison took; the veto's run: its author | `classes` (`count_block`); `levels` (`check_levels`) |
| Relaxation | no answer changes; it only admits | of the settled verdict, `relaxation_settles` (Settled.v); step by step, `relaxation_only_admits` (Relaxation.v) | the base is strict; the feature's rules are the base's except where the base refuses; the question it relaxes is one whose "no" is a refusal, never an answer the base goes another way on | its author, for its rules; the language, for strictness and for using the question only as a check | none today; cumulativity, eta, proof irrelevance, coercions would be |
| Both | no answer both languages give changes, only whether there is one | of the settled verdict, `both_settle` (Settled.v); step by step, `common_answers_agree` (Relaxation.v) | both strict; the two languages' rules differ only where one of them refuses | its author | none today |
| Alternatives | one is in a language | each is an extension of the base without the questions they share | two features that own one question are not both in a language | the engine, when the language is built | "one level for everything" and `levels` |

Relaxing a yes-or-no question whose "no" a base rule goes another way on
is none of these: it changes answers both ways
(`relaxing_a_no_changes_answers`). In the kernel, the way each comparison
took, left as the answer by whoever searched, is what keeps comparisons
on the safe side: the kernel follows and checks, and never goes another
way on a "no".

## What is proved

| Property | Theorem | Condition | What the prototype would change |
|---|---|---|---|
| A run depends on a language only through the rules it reaches | `runs_agree` (Runs.v); over the design, `runs_agree_design` (Reached.v) | the two languages choose the same rule at every choice the run makes; over the design, the two rule maps agree on every question the program and the rules of such questions ask or check | — |
| The choice of rule, over the design | `rule_of`, `dispatch_equal`, `more_precise_is_chosen` (DRules.v): a rule that checks what it answers is passed over by a narrower one, so what every answer passes is the question's | under `One` the rules that name a question are tried by rank; a guard reads a fact's final answer or asks a question of stage 0, and only a "no" by its test passes to the next rule; under `Every` all run as checks | a rule may be guarded and decline; a guard waits where its fact is not final |
| A feature is an extension | see the table above | confined | a plugin declares what it owns, checked when the language is built |
| Confinement is exact | `unconfined_changes_answers` (Features.v) | a rule that does none of the three changes an answer about a question its feature does not own, for some body | — |
| Under `One`, the listing's order changes nothing | `one_listing_free` (Listing.v); over the design, `one_never_ambiguous_design`, `one_listing_free_design` (DRules.v) | the build refuses two rules of `One` with one question, pattern and guard; precision decides, a guarded rule above an unguarded one | the key of `SOUND` gains the guard |
| The refused pairs are exactly those | `same_key_first_answers` | of two rules with one key, whichever is listed first answers | — |
| Under `Every` run in sequence, the order changes the answer | `every_depends_on_order`, `every_stop_depends_on_order` | for every join: a rule waiting on what an earlier one tells; one refusing while another waits | `Every` rules run as checks that wait in place, outcomes combined free of order |
| Outcomes found apart combine free of order | `outcomes_order_free` | a refusal over a wait over joined answers; a join commutative and associative | as above |
| One rule text, two readers | `two_readers` (Readers.v) | of the elaborator's own part: its own kinds write what the kernel confirms; a postponed argument read back from its value is confirmed; reading back then evaluating is the identity; a type expected, read back, is a type; an answer found with cells empty is the answer once they are filled | the hole of a postponed argument holds its term; holes and names are two types, a hole read only by waiting |
| Two of those cannot be dropped | `stable_is_needed`, `postponed_is_needed` | where either fails, a text is written by the elaborator and refused by the kernel | — |
| A handed part stands at its part | `by_term_suffices_for_distinct_parts`, `by_term_misplaces_repeated_parts`, `by_slot_is_exact` (Handing.v) | checked by term, exactly where the parts are distinct terms; checked by the part each ask was made for, always | `cx.part` records the part an ask was made for; `stands` compares parts |
| Trying in the kernel | `greedy_depends_on_order`, `shortcut_order_free`, `followed_order_free` (Trying.v) | a comparison tried one way and then another, in the order met, gives a verdict free of order where the first way tells nothing the other would not, or where the way is given | for levels, the way each comparison takes is the answer to the comparison question, written by whoever searched |
| A trial's refusal settles against what is outside its frame | `trial_refusal_waits_on_outside` (Trials.v) | a trial refused while a check it kept waits on another block's fact stops with that wait; taken back with it, the block would be admitted from one store and refused from one with that fact, by the order of blocks | — |
| Labeling in stages ends alike | `stages_end_alike` (Stages.v) | propagation is monotone checks run in any order to a fixpoint; labeling runs one item at a time at each fixpoint, a function of the store, items ordered by stage and place | kept work carries a stage; a frame labels only where nothing of a lower stage can run and nothing waits on another block |
| The form of a rule | `fields_are_forced`, `pattern_reaches_the_kind` (Form.v) | a field carried in the context makes a nested question a false cycle; a feature's kind at one position is confined only by a pattern that names that position | — |

## How far each holds

- "Only refuses", once the design chooses: with a restriction the
  settled verdict is a refusal or an answer the base also admits when
  given the same way; where no trial of a choice reaches a veto (the
  kernel searches nowhere) it is the base's own answer or a refusal.
- The settled verdict is what a user of the language sees: the store
  where every check has run (`../Wakes.v`), a refusal where it is the top.
  `restriction_settles`, `relaxation_settles` and `both_settle` are about
  it, over the model where a check is a monotone function of the store;
  they ask nothing of when a veto is decided. They hold of `../Design.v`
  once its checks are such functions, which is the persistence of a
  question, not yet proved over it.

- Which guard an author should write: one that reads a fact the base
  already tells of every subject, with the feature's own test. It is the
  base's run exactly, and live with no one's help. A guard on a fact the
  feature tells only where its answer is yes waits for ever where it is
  no. A guard that asks a question is live by construction, at the cost
  of a step.
- Confinement is exact relative to judging a feature by its rules'
  shapes alone (names, patterns, guards), without their bodies and
  without the other features.
- Over `../Model.v` the conditions on runs (`occurs`) are on what a run
  actually asks and tells, not on every branch its program has. Over
  `../Design.v` they are on the steps of the program and of the rules of
  every question it may reach (`only`).
- `two_readers` quantifies over every text the interface allows; each
  of its hypotheses is an obligation of one operation of the
  elaborator's own part. A value there is a value up to its read-back,
  which `../terms/` shows sound (`quote_eval_quote`, `alike_quote`); a
  text must not compare handles. `postponed_confirmed` is, for terms,
  the argument with its filled cells written in place
  (`quote_eval_identity`), in an identity environment, and in every
  environment once a mention carries its context (`contextual_commutes`).
- The positions a pattern names are forced relative to a feature
  bringing a kind at that position. A pattern of any depth is a test of
  depth one on the head and the same question of each part
  (`deep_is_shallow`, `../terms/Least.v`).
- That no second form of rule is needed rests on
  `every_operation_is_a_program` (Coverage.v).
- A veto may ask questions of the base and of its own and tell facts of
  its own, as long as what it asks of the base tells nothing new of the
  base: the condition is on its run, not its text.
- The extension is proved over both models; the restriction, the
  relaxation and "both" over `../Model.v`, and of the settled verdict
  over Wakes.v's model.
- A veto's question of the base that tells a fact of the base earlier
  than the base would cannot change an answer over `../Design.v`. There
  no rule sees that a fact is absent (`AtLeast` and `Final` wait), so a
  fact told early only answers sooner a read that would wait. A read that
  waits outside a check stops its run for good, so the base cannot tell
  the fact after it; inside a check, the check is kept and woken, and
  every order of telling and waking ends at the same store
  (`every_order_ends_alike`, Wakes.v; `stages_end_alike`, Stages.v).

## Proved over the machine

| Property | Theorem | Rests on |
|---|---|---|
| Two runs that end without taking the fault, end alike, for rules where no question assumes anything of itself (later stages, items and trials in) | `ends_alike_unrounded` (Closing.v) | the invariants of a reached machine (`reached_invariants`, `reached_layers_home`, `reached_layers_on_way`, `reached_shaped`, `reached_bodies`, `reached_tries`, `reached_reads_join`, `reached_gives_back_inside`, `reached_still_beside_trials`, `reached_rounds_throw`, `reached_only_blocks_under_root`, `reached_inner_makers_on_way`, `reached_owned_in_try`, `reached_root_cells_home`, Invariants.v): assumed, and checked by the search on every state and by `Machine::audit` at every step; a run is one given facts of blocks that have answered (`given_left`) |
| Two runs that end without taking the fault, end alike, for every rule, rounds in | `ends_alike` (Closing.v) | the same invariants; every case where a round is kept as its rule answers is proved (DiamondRounds.v), with the other step's task, attempt, round or group outside the round or inside it (`meet_leave_kept`, `meet_drop_kept`, `meet_absorb_kept`, `meet_simple_kept`, `meet_kept_kept`, `meet_kept_plan`) |
| A step of a question's run is a function of what it reads: a fact through its group, a context the run did not put, whether a question it asks is open, how a tell goes. Over two places the question is asked where those answer alike, it leaves the run alike: what a record of the memory must hold | `step_moves` (Memory.v) | nothing |
| A record taken where it holds is the run done again: from where the run's first task stands, the run's steps reach what taking the record leaves (its tells told in turn, its answer given), up to the order of the tasks; or the same conflict | `replays` (Memory.v) | nothing |
| Taken where each read answers as it did and no tell would wait, all checked before telling anything (what the Rust record checks), the record is the run done again: each tell only grows what the reads after it see | `takes` (Grows.v) | `reached_invariants` and `reached_reads_join` (Invariants.v): assumed, checked by the search and `Machine::audit` |
| Rules where no question assumes anything of itself reach no round | `reached_unrounded` (Unrounded.v) | nothing |
| What the holes' store gives, a clash, the head a hole leads to, entailment, the store of layers that agree, depends on the equations read as a set and only grows with them; what a read of entailment waits on, up to the classes of the store | `unify_order_free`, `unify_grows`, `hole_head_grows`, `hole_entails_grows`, `store_of_order_free`, `hole_waits_up_to_class` (StoreOutcomes.v) | terms of finite size; for the machine's store, the reads of what finished (`store_of_made`, `named_in`) |
| Machine.v's fuel finishes every unification and every walk, so no store, read, tell or script is cut short | `unify_steps`, `unify_fuel_enough`, `walk_fuel_enough`, `store_of_finishes` (StoreOutcomes.v) | a term is made after its parts: their codes are smaller |
| Two task steps from a reached machine meet again, two groups' steps, and a task's and a group's, a round started again among them | `diamond_tasks` (DiamondTasks.v), `diamond_groups`, `diamond_task_group` (DiamondGroups.v) | the invariants of a reached machine (Invariants.v), checked by the search; the cases where a round is kept as its rule answers, taken as given here and proved in DiamondRounds.v |

## Not proved

- The persistence of a question over `../Design.v` (`persistence`,
  `persistence_exact`), and that the checks a tell wakes end alike in
  every order (`waking_order_free`): stated, and admitted, in
  `Persistence.v`, which builds so that the statements can be read and
  searched for counterexamples; `Axioms.v` does not print them. For runs
  that keep no check, `Fragment.v` proves `lockstep` (two stores alike
  but for some facts run alike, or the second conflicts) and
  `nothing_woken`; its two persistence theorems are admitted. The route
  for every program is `ROUTE.md`.
- A guard that asks a question (`guard_question_total`) is total, but
  its ask is a step: the base's rule runs one step later, and the cells
  it makes have other names than without the feature. That the verdict is
  the same up to those names follows from runs alike up to a renaming of
  the holes they make, the theorem of kept answers taken with fresh holes
  (`../`), not yet proved.

## The model and the Rust code

| Rust (`../../store/engine.rs`) | Model |
|---|---|
| `Question::NAME`, `Subject` kinds | `name_of`, `shape_of` |
| `Node::PRECISION`, `NAMES` | `pattern_of`, `rank` |
| `Law::One`, the loop over precisions | `chain` of `by_precision`; over the design, `rule_of` |
| `Law::Every`, `Rules::every` | `every_chain`; over the design, `every` |
| `Listed`, `SOUND` | `accepted` |
| a plugin of `main.rs` | `feature`, `dfeature` |
| `Typing`, a rule over `Q: Typing` | `text` |
| `Typing for Type`, `Typing for Elaborate` | `ktype`, `etype` |
| `Pieced::stands` | `by_term` |

## The holes' store

The table above is of `../Machine.v` at `f141ee57`, where a hole was a
cell filled once. What follows is of the store of equations joined by
unification, at `81aad4ae`: the files built to `Alike.v`, and
`Respect.v` stopped at `layer_of_alike`.

`../Machine.v` now holds a store of bindings, one per hole in a layer,
and takes an equation of two values apart by a task that runs the
language's rule `equate`. No file here is restated for it. What reads
what it removed or changed: StoreOutcomes.v whole (`unify`, `store_of`,
`hole_needs`, `named` and their fuel are gone); Invariants.v's
`layers_agree` (now: a layer binds a hole once, and no view holds a
cycle as a step ends) and `refuted` (now of cycles); Respect.v's
`told_in_alike` (`told_in` is of owned facts only) and
`join_into_joins`, `join_into_alike` (`join_into` takes the group kept
and binds each hole its frame's view leaves unbound); `alike`
(Independence.v) and Alike.v, since two machines are alike only where
each group's store means the same, the equations its tasks still have
to take apart included; and `local_confluence` (Closing.v, through
Diamond.v's `meet`, one step each), which no longer holds: two steps
meet again within three steps each in the search, so the order
theorems go through joinability and the machine's termination
(Newman's lemma) in place of the diamond.

What stands:
- `alike` (Independence.v) compares a layer's owned facts by their
  latest value and its equations as a multiset. The search merges only
  machines that are the same but for the order of lists and of an owned
  fact's values, and checks the rest: two machines reached that are
  alike step to alike machines and end alike (`alike_steps`), the log
  left out as `alike` leaves it.
- The invariants of the holes, stated in Invariants.v and checked by the
  search on every state: `consistent` and `reads_join` are of owned
  facts; `equations_around`, each equation of a layer names only holes
  made around it (a tell waits until they are); `layers_agree`, the
  layers of every group's chain have a unifier as a step ends (a group
  whose script the store around refutes fails then, a round with the
  attempt around it).
- What the store gives (StoreOutcomes.v), for terms of finite size: a
  finished unification is right (`unify_correct`), so a clash, the head
  a hole leads to and entailment depend on the equations read as a set
  and only grow with them. The store of layers is the same in every
  order where the layers agree; where they disagree it follows their
  order, which `layers_agree` rules out where a read or a tell is made.
  What a read of entailment waits on is the same up to the classes of
  the store (`hole_waits_up_to_class`), not as a set
  (`waits_follow_order`).
- The fuel only refuses. A unification or walk cut short answers
  nothing (`store_of` and `named` give None, and their readers block or
  refuse), and the fuel Machine.v derives from what a unification reads
  is enough for every one, where a term is made after its parts
  (`unify_steps`, `unify_fuel_enough`, `walk_fuel_enough`,
  `store_of_finishes`). The search and the catalogue run with a
  constant in its place.

What is left:
- `Respect.v` over the restated `alike`: every read of the store from
  alike machines answers alike, by `unify_order_free`,
  `store_of_order_free` and `head_grows` with the derived fuel, given
  `layers_agree`. Stability reads what a read or a script waits on,
  which is the same only up to classes, so `alike_step` takes the
  invariants. The holes one store names are made on one chain
  (`equations_around`), and two groups of one chain have different
  depths, so two holes of one class with equal depths are made in one
  group, and `stable_in` reads the same of either. That is the argument,
  not yet a proof.
- The failures at the end of a step are bounded by the groups the
  machine holds, those set aside included (`all_groups`): each failure
  takes one away for good. Not yet proved.
- `equations_around` and `layers_agree` are stated, and checked by the
  search, but have no `reached_` theorem. `layers_agree` holds where a
  step has ended, not between a tell and the failures that end it, so
  a proof over the machine reads the store only of a machine a step
  ended in. Preserved.v proves its invariants through the steps of
  tasks and groups; a failure at the end of a step is no such step, so
  `step_ends` needs a lemma of its own.
- A block's fact read whole is told into the layer of a group inside
  the block's try (`takes_tell`), where the theorems read C1 as the try
  alone: `layers_home` and `layers_on_way` (`Invariants.v`) let such a
  fact stand in a layer whose frame is inside the try, and the diamonds
  and freezing are proved again with it. The search checks the
  invariants so restated.
- The case analyses by fact of `DiamondTasks.v`, `DiamondGroups.v` and
  `DiamondRounds.v` redone over the store, with the new cases: a tell
  of an equation; a script entailed or refuted, now of every group for
  its own layer, rounds included; the failure of refuted groups at the
  end of a step, the earliest in the text first; a round cleared only
  once its script is entailed; and a round kept, which joins its
  equations into its frame.

## Facts read whole

`../Machine.v` freezes a fact read whole at the last step of a settled
group and faults where a write moves it after. In the proofs:

- `Invariants.v`: `reaches` takes the fault and every step of a task or
  a group (`reaches_past`), so a reached machine keeps every invariant
  wherever a frozen fact moved; the fault leaves Root alone, a shape a
  run whose blocks have all left has too.
- `Respect.v`: the freeze and the fault are alike from alike machines
  (`freeze_alike`, `moved_frozen_alike`, `faulted_alike`), so
  `alike_step` holds for every step.
- `Diamond.v` and the three diamond files: the diamond is of `does`, the
  steps of tasks and groups with the fault check left out. The freeze is
  a group's plan (`pFreeze`): it keeps what groups apart from it read
  (`kept_freeze`), grows what tasks read (`grown_freeze`), and meets
  every other step (`simple_freeze_alike`, `freeze_ended_alike`,
  `freeze_leave_alike`, `ended_absorbs_freeze`, the `_freeze_alike`
  lemmas beside each other plan, `freeze_kept_alike` beside a round
  kept). What a freeze reads is kept where what its group reads is
  (`frame_freezing`), for a group that is no round and stable against
  its frame: each fact a task inside it waits to read whole is one it
  may wait on. A round never freezes.
- `Tiling.v`, `Closing.v`: the tiling is over `does`. A run that never
  takes the fault (`goes`) is a run of `does`, and a machine with no step
  enabled has none of `does`, so two runs that end without the fault end
  alike. The diamonds meet by steps of `does`, which may pass a moved
  frozen fact; a tiling over the machine's own steps would need them to
  meet by steps that reach no fault, which is not proved.
- `Preserved.v`: the freeze and the fault keep the invariants of a
  reached machine (`gstep_freeze`, `step_fault`).
- `HolesMadeOnce.v`: two tasks of a reached machine about to make a hole
  make two, neither made already (`holes_made_once`), read off
  `places_fresh`.
