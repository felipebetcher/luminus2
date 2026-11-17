# The structure of rules and features

What sits on top of the engine of `../Model.v`: how a rule is chosen for
a question, how a feature adds rules, how one rule text serves the kernel
and the elaborator, and what a rule's form must be. `./check.sh` builds
every file against `../Model.v` and `../Laws.v` in a directory of its own,
in a few seconds, with Rocq 9.2 in the opam switch `luminus-model`.
`Axioms.v` prints what each theorem rests on: every one is closed under
the global context, with no axiom and nothing admitted.

## What is proved

| Property | Theorem | Condition | What the prototype would change |
|---|---|---|---|
| A run depends on a language only through the rules it reaches | `runs_agree` (Runs.v) | the two languages choose the same rule for each question asked, but for reading a fact nobody told and declining | — |
| A feature is an extension | `extension`, `extension_by_question` (Features.v) | the feature is *confined*: each rule answers a question it owns, names a kind it owns, or is guarded by a fact of its own; the program asks and tells nothing of it | a rule may be guarded by a fact and decline; a plugin declares what it owns, checked when the language is built |
| Confinement is exact | `unconfined_changes_answers` | a rule that does none of the three changes an answer about a question its feature does not own, for some body | — |
| Under `One`, the listing's order changes nothing | `one_listing_free` (Listing.v) | the build refuses two rules of `One` with one question, pattern and guard; precision decides, a guarded rule above an unguarded one | the key of `SOUND` gains the guard |
| The refused pairs are exactly those | `same_key_first_answers` | of two rules with one key, whichever is listed first answers | — |
| Under `Every` run in sequence, the order changes the answer | `every_depends_on_order`, `every_stop_depends_on_order` | for every join: a rule waiting on what an earlier one tells; one refusing while another waits | `Every` rules run as checks that wait in place, outcomes combined free of order |
| Outcomes found apart combine free of order | `outcomes_order_free` | a refusal over a wait over joined answers; a join commutative and associative | as above |
| One rule text, two readers | `two_readers` (Readers.v) | of the elaborator's own part: its own kinds write what the kernel confirms; a postponed argument read back from its value is confirmed; reading back then evaluating is the identity; a type expected, read back, is a type; an answer found with cells empty is the answer once they are filled | the hole of a postponed argument holds its term; holes and names are two types, a hole read only by waiting |
| Two of those cannot be dropped | `stable_is_needed`, `postponed_is_needed` | where either fails, a text is written by the elaborator and refused by the kernel | — |
| A handed part stands at its part | `by_term_suffices_for_distinct_parts`, `by_term_misplaces_repeated_parts`, `by_slot_is_exact` (Handing.v) | checked by term, exactly where the parts are distinct terms; checked by the part each ask was made for, always | `cx.part` records the part an ask was made for; `stands` compares parts |
| Trying in the kernel | `greedy_depends_on_order`, `shortcut_order_free`, `followed_order_free` (Trying.v) | a comparison tried one way and then another, in the order met, gives a verdict free of order where the first way tells nothing the other would not, or where the way is given | for levels, the way each comparison takes is the answer to the comparison question, written by whoever searched |
| The form of a rule | `fields_are_forced`, `pattern_reaches_the_kind` (Form.v) | a field carried in the context makes a nested question a false cycle; a feature's kind at one position is confined only by a pattern that names that position | — |
| A restriction only refuses | `restriction_only_refuses` (Restriction.v) | the base's rules never go another way after a question they asked is refused or waits, and neither read nor tell the restriction's facts; the restriction adds vetoes of `Every`, each answering the join's unit, refusing or waiting, and leaving the store as it found it but for facts it owns. The two stores then differ only in those facts | — |

## How far each holds

- Confinement is exact relative to judging a feature by its rules'
  shapes alone (names, patterns, guards), without their bodies and
  without the other features.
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
- A veto in `Restriction.v` may ask questions of the base and of its
  own and tell facts of its own, as long as what it asks of the base
  tells nothing new of the base: the condition is on its run, not its
  text.
- `Trying.v`'s counterexample is in the real compiler: a block admitted
  or refused by where one statement stands.

## Not proved

- A rule guarded by a fact told after it was read absent: the guard
  must read only a fact sealed before it can be read absent.
- A veto whose questions of the base tell a fact of the base that the
  base itself would tell only later.
- Patterns deeper than the part a subject uses.

## The model and the Rust code

| Rust (`../../store/engine.rs`) | Model |
|---|---|
| `Question::NAME`, `Subject` kinds | `name_of`, `shape_of` |
| `Node::PRECISION`, `NAMES` | `pattern_of`, `rank` |
| `Law::One`, the loop over precisions | `chain` of `by_precision` |
| `Law::Every`, `Rules::every` | `every_chain` |
| `Listed`, `SOUND` | `accepted` |
| a plugin of `main.rs` | `feature` |
| `Typing`, a rule over `Q: Typing` | `text` |
| `Typing for Type`, `Typing for Elaborate` | `ktype`, `etype` |
| `Pieced::stands` | `by_term` |
