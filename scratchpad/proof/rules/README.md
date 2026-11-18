# The structure of rules and features

What sits on top of the engine: how a rule is chosen for a question, how
a feature adds rules, how one rule text serves the kernel and the
elaborator, and what a rule's form must be. Most files are over the
engine of `../Model.v`; `DTwo.v` and `DRules.v` are over the final
design, `../Design.v`. `./check.sh` builds every file in a directory of
its own, in a few seconds, with Rocq 9.2 in the opam switch
`luminus-model`. `Axioms.v` prints what each theorem rests on: every one
is closed under the global context, with no axiom and nothing admitted.

## The kinds of feature

A feature adds rules, never code to the engine. Judged by what its rules
do to the base's answers, it is one of these.

| Kind | What it keeps | Theorem | Condition | Who makes the condition true | In the prototype |
|---|---|---|---|---|---|
| Extension | no run of a program that does not use it changes | `extension` (Features.v), `extension_design` and `extension_design_back` (DRules.v) | *confined*: each rule answers a question the feature owns, names a kind it owns, or is guarded by a fact it owns; the program asks and tells nothing of it | the engine, when the language is built, from what each feature declares it owns | `generative`; `opacity`, `equations`, `records` once their guards are the engine's; the rules of `levels` for the universe, once the base asserts no universe |
| Restriction | no answer changes; it only refuses | `restriction_only_refuses` (Restriction.v), `restriction_only_refuses_design` (DRestrict.v) | the base is strict (a refusal or a wait of what a rule asked ends the rule) and blind to the feature's facts; each veto answers the unit of its question's join, refuses or waits, and changes only facts the feature owns | blind: types (a rule generic over the language cannot name the feature's facts); strict: the language, a kernel that follows the way each comparison took; the veto's run: its author | `classes` (`count_block`); `levels` (`check_levels`) |
| Relaxation | no answer changes; it only admits | `relaxation_only_admits` (Relaxation.v), `relaxation_only_admits_design` (DRelax.v) | the base is strict; the feature's rules are the base's except where the base refuses; the question it relaxes is one whose "no" is a refusal, never an answer the base goes another way on | its author, for its rules; the language, for strictness and for using the question only as a check | none today; cumulativity, eta, proof irrelevance, coercions would be |
| Both | no answer both languages give changes, only whether there is one | `common_answers_agree` (Relaxation.v) | both strict; the two languages' rules differ only where one of them refuses | its author | none today |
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
| A run depends on a language only through the rules it reaches | `runs_agree` (Runs.v); over the design, `simulate_two` (DTwo.v) | the two languages choose the same rule at every choice the run makes; over the design, between related states, for the steps that occur | — |
| The choice of rule, over the design | `rule_of`, `dispatch_equal` (DRules.v) | the rules that name a question and whose guard is told stand; under `One` the first by rank, under `Every` all as checks | a rule may be guarded by a fact and decline |
| A feature is an extension | see the table above | confined | a plugin declares what it owns, checked when the language is built |
| Confinement is exact | `unconfined_changes_answers` (Features.v) | a rule that does none of the three changes an answer about a question its feature does not own, for some body | — |
| Under `One`, the listing's order changes nothing | `one_listing_free` (Listing.v) | the build refuses two rules of `One` with one question, pattern and guard; precision decides, a guarded rule above an unguarded one | the key of `SOUND` gains the guard |
| The refused pairs are exactly those | `same_key_first_answers` | of two rules with one key, whichever is listed first answers | — |
| Under `Every` run in sequence, the order changes the answer | `every_depends_on_order`, `every_stop_depends_on_order` | for every join: a rule waiting on what an earlier one tells; one refusing while another waits | `Every` rules run as checks that wait in place, outcomes combined free of order |
| Outcomes found apart combine free of order | `outcomes_order_free` | a refusal over a wait over joined answers; a join commutative and associative | as above |
| One rule text, two readers | `two_readers` (Readers.v) | of the elaborator's own part: its own kinds write what the kernel confirms; a postponed argument read back from its value is confirmed; reading back then evaluating is the identity; a type expected, read back, is a type; an answer found with cells empty is the answer once they are filled | the hole of a postponed argument holds its term; holes and names are two types, a hole read only by waiting |
| Two of those cannot be dropped | `stable_is_needed`, `postponed_is_needed` | where either fails, a text is written by the elaborator and refused by the kernel | — |
| A handed part stands at its part | `by_term_suffices_for_distinct_parts`, `by_term_misplaces_repeated_parts`, `by_slot_is_exact` (Handing.v) | checked by term, exactly where the parts are distinct terms; checked by the part each ask was made for, always | `cx.part` records the part an ask was made for; `stands` compares parts |
| Trying in the kernel | `greedy_depends_on_order`, `shortcut_order_free`, `followed_order_free` (Trying.v) | a comparison tried one way and then another, in the order met, gives a verdict free of order where the first way tells nothing the other would not, or where the way is given | for levels, the way each comparison takes is the answer to the comparison question, written by whoever searched |
| The form of a rule | `fields_are_forced`, `pattern_reaches_the_kind` (Form.v) | a field carried in the context makes a nested question a false cycle; a feature's kind at one position is confined only by a pattern that names that position | — |

## How far each holds

- Confinement is exact relative to judging a feature by its rules'
  shapes alone (names, patterns, guards), without their bodies and
  without the other features.
- The conditions on runs (`occurs`, `occurs_run`) are on what a run
  actually asks and tells, in any check it wakes and in a run that does
  not end, not on every branch its program has.
- `two_readers` quantifies over every text the interface allows; each
  of its hypotheses is an obligation of one operation of the
  elaborator's own part. Values are compared after the elaborator's
  cells are filled, as the engine reads a value through its filled
  cells.
- The positions a pattern names are forced relative to a feature
  bringing a kind at that position. That depth one suffices (the engine
  computes a used part to its head before any rule sees it) is argued.
- That no second form of rule is needed rests on
  `every_operation_is_a_program` (Coverage.v).
- A veto may ask questions of the base and of its own and tell facts of
  its own, as long as what it asks of the base tells nothing new of the
  base: the condition is on its run, not its text.
- The extension and the relaxation are proved over both models; the
  restriction over `../Model.v` and over `../Design.v` as it was before
  an attempt kept a floor of the checks kept (6464fbb0, built apart by
  `check.sh`); "both" over `../Model.v`. Over `../Design.v` a veto is a
  check of a question the restriction owns, as `Every` runs there, and
  each check of a veto passes or refuses and leaves the store as it
  found it but for the restriction's facts and checks.
- A veto's question of the base that tells a fact of the base earlier
  than the base would cannot change an answer over `../Design.v`. There
  no rule sees that a fact is absent (`AtLeast` and `Final` wait), so a
  fact told early only answers sooner a read that would wait. A read that
  waits outside a check stops its run for good, so the base cannot tell
  the fact after it; inside a check, the check is kept and woken, and
  every order of telling and waking ends at the same store
  (`every_order_ends_alike`, Wakes.v).
- Patterns of depth one suffice where, in the compiler's rules, every
  choice that depends on the kind of a part deeper than the part a
  subject uses is made by asking a question about that part, whose rule
  is chosen by that part's kind. A rule that must tell apart two
  subjects by the kind of a part of a part, other than through the part
  it uses once computed to its head, is a counterexample. That is what
  to check against the catalogue.
- `Trying.v`'s counterexample is in the real compiler: a block admitted
  or refused by where one statement stands.

## Not proved

- "Both" over `../Design.v`, and the restriction over its floor of
  checks. The floor is a count of the checks kept when an attempt began,
  in force on a slot: a restriction's own checks change that count, so
  the base's store and the restricted one differ in their contexts, not
  only in the restriction's part.
- Patterns deeper than the part a subject uses (see above for what
  would make depth one enough).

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
