# Terms and kinds of node

The other half of what a feature writes. A feature brings questions and
rules (`../`, `../rules/`) and kinds of node. This directory models what a
kind of node gives the engine and what the engine derives from it, and
proves that this is the least that meets the criteria of `../README.md`.

`./check.sh` builds every file in a directory of its own, in a few
seconds, with Rocq 9.2 in the opam switch `luminus-model`. Of the model
one level up, it reads only `Canonical.v`. `Axioms.v` prints what each
theorem rests on: every one is closed under the global context, with no
axiom and nothing admitted.

## The model

A kind is what its one function `map` says:
- an outline: the kind and its data, the struct with its parts left out,
  compared for equality;
- its parts in one order, each with the number of variables it stands
  under (`slots`);
- the part a use computes on (`used`).

A term is a variable by index, a mention of a hole with a term for each
variable of the hole's scope, or a node. A value is a variable by level,
an empty hole with the values of its scope, a node of values, or a
closure: a body under k variables with the values around it. A hole is
filled at most once with a body over its scope; reading it through gives
the body the values of its mention, the same operation as a call.
`eval`, `quote`, `alike` (comparing part by part) and `rewrite` are
defined once, for every signature (`Terms.v`).

## A cell, in the design

This is stated once in `../Design.v` (#1037), and `../conduct/` (#1041)
and this directory prove over it.
- A cell is named by its occurrence: the questions open where it was made
  and its place among the cells that rule made. It is never named by a
  count.
- A hole is made with a scope, filled at most once with a body over it,
  and read only by waiting. A mention carries a term for each variable of
  the scope. The scope's types are a fact the terms feature tells; the
  engine keeps no copy.
- A name is never filled: its filling is a fact whose join refuses every
  tell. It is compared by identity, at once.
- Whether a cell is a hole or a name is told when it is made, before any
  comparison can meet it.
- In a key, cells are numbered in order of first appearance, as variables
  are.
- In a kept answer, a hole it made and left open is a parameter.

## What is proved

| Property | Theorem | Condition | Who makes it true | What the prototype would change |
|---|---|---|---|---|
| **1. What a kind says is least** | | | | |
| The engine reads nothing of a kind but its signature | `eval_renamed`, `scoped_renamed` (Least.v) | — | the engine | — |
| How many variables each part stands under is forced | `slots_are_forced`, `scope_needs_slots` | the engine computes a term's scope | the author, in `map` | one number per part in place of `piece`, `under` and `list` |
| The used part is forced, and exact | `used_is_forced`, `verdict_is_right`, `used_must_be_exact` | a refusal is not overturned by a fill; a wait is not left where nothing can come | the author: mark the part whose head a step reads | — |
| Patterns of depth one suffice where a rule may ask about a part | `deep_is_shallow` | — | — | — |
| `map` visits the same positions whatever `Parts` | the definition of a kind | — | the author, by hand, today | derive `map` |
| **2. What the engine derives is right for every kind** | | | | |
| Reading back what a term comes to: the term with the environment put in, filled holes read through | `quote_eval_env` (Terms.v) | the term's variables are in the environment | the engine | — |
| In the identity environment: the term with its filled holes read through | `quote_eval_identity`, `quote_eval_empty` | — | the engine | — |
| Evaluating a value read back gives the same read-back | `quote_eval_quote` | each mention carries its hole's whole scope; a hole's body mentions only its scope and no filled hole | the engine | — |
| …and not the same value | `eval_quote_not_identity` | a binding kind and a kind with no part | — | rules see a value only through its kind, data, parts and `given`; `Value: PartialEq` is not open to them |
| A closure read back is the prototype's | `quote_closure` | — | the engine | — |
| Alike part by part ⇔ one read-back | `alike_quote`, `quote_alike` | as above | the engine | — |
| Reading a hole through commutes with evaluation in every environment | `contextual_commutes` | — | the engine | `Reference { cell, context }`; reading through is `given` |
| A hole whose mention carries nothing is out of reach of every call | `call_reaches_a_hole_through_its_mention` | — | — | the prototype's holes are such: valid programs are refused (confirmed by running) |
| **3. Equal by shape; what stays beside** | | | | |
| Terms that differ in the numbers a run gave have one key | `canonical_renamed`, `canonical_translated_back` (Shape.v) | the renumbering is one to one | the engine | the key numbers cells in order of first appearance |
| A number of the run kept as data breaks the key and is unseen | `data_hides_it`, `as_a_part_it_is_found` | — | — | `Instance.site`, `Reading.block`, `Defined.cell`, `Defined.root` become cells the engine sees |
| A store keeping each shape once keeps nothing per occurrence | `kept_once_has_no_occurrence` | — | — | — |
| Data kept beside, by path, loses nothing | `beside_loses_nothing` | — | — | — |
| **4. The engine's own kinds** | | | | |
| The comparison must know of each empty cell whether it may be filled; told when the cell is made, it does | `one_cell_cannot`, `told_at_making_can`, `names_are_stable` (Own.v) | told before any comparison meets the cell | the engine | names told as such when made |
| Index in terms, level in values | `terms_stay_where_moved`, `levels_in_terms_move`, `indices_in_values_move` | — | the engine | — |
| **5. Terms and values** | | | | |
| A canonical form pays the size of the body at a step | `canonical_pays_the_body` (Forms.v) | the store keeps each shape once | — | — |
| A closure is made in one step and is not canonical | `closures_are_not_canonical` | — | — | — |
| **Kept answers** | | | | |
| The answer found at one place, its holes taken out, is the template: kept with no hole of the place | `kept_is_the_template` (Kept.v) | a rule sees a hole it made only as the i-th it made; the holes made are distinct and new | the engine: a cell's name is compared by identity, never read as a number | `Cell` loses `Ord` and its number for rules |
| Taken again with another place's holes, it is what answering there gives | `taken_again_is_answered_again` | as above | the engine | the record keeps how many holes an answer leaves open and their types |
| Two askers share the answer and no hole of their own | `askers_share_no_hole` | the two places make distinct holes | the engine (names by occurrence) | — |
| Taking it again is reading through a contextual hole | `taking_again_is_reading_through` | — | — | — |
| **Steps** | | | | |
| Computing a value when it is made refuses, at every budget, a program whose answer exists | `made_eagerly_never_answers`, `asked_answers` (Steps.v) | — | the engine: steps are asked for | the doc of `make` |
| …and pays for the part nobody reads | `made_eagerly_pays_the_unread_part`, `each_step_asked_is_needed` | — | — | — |

## How far "least" holds

- **Over every design.**
  - The comparison must know, of each empty cell, whether it may still
    be filled: two runs the engine cannot tell apart by the values need
    two outcomes.
  - Nothing per occurrence can be kept with a shape kept once.
  - No one form is both canonical and cheap to step.
  - A step taken where a value is made, not where it is asked, refuses
    some program at every budget.
- **Relative to the grain: the engine sees a kind only through `map`.**
  Within it, the variables of each part, the used part and the outline
  are each forced, and nothing more is read.
- **Relative to "equal by shape is the same object", per phase.** An
  index in a term and a level in a value.
- **Relative to opacity.** A kept answer's holes are parameters where a
  rule sees a hole it made only by the order it made it, never by its
  number. Names by occurrence and identity-only comparison make that
  hold.
- **Cited, not proved.** Taking steps where asked, each once where shared,
  is the fewest among strategies of weak head reduction: the optimality
  of call by need.
- **Argued.**
  - A name is not a variable by level.
  - "At most one used part" suffices for waiting: a rule that needs a
    second head asks for it and waits. A set of used parts would be
    needed by a kind with two principal positions where two features
    each bring a kind at one of them. An example is a base `Add`
    whose right operand a feature makes a new literal: such a feature
    is confined only by a pattern naming that position
    (`pattern_reaches_the_kind`). No item of the catalogue needs it yet.

## Not proved

- **Steps.** The model takes no step. Conversion up to steps (`Equal`
  with `head`) is the rules' part, and its laws are not proved here.
- **A rule's run.** `Kept.v` takes a rule's answer as a template with the
  holes it made put in. That this is all a rule can do follows from the
  opacity of names, which is argued from the design, not derived from a
  model of rules.

## The model and the Rust code

| Rust (`../../store/engine.rs`) | Model |
|---|---|
| `Kind::map`, `Parts::{piece, under, list}` | `slots` (0, 1, item i under i) |
| `Parts::used` | `used`, `blocker` |
| `Term`, `Variable`, `Reference` | `term`: `Node`, `Var`, `Hole` (with its context) |
| `Value`, `Free`, `Waiting`, `Closure`, `Values` | `value`: `VNode`, `Free`, `Empty` (with its context), `Clo` |
| `evaluate_in`, `build_kind` | `eval` |
| `quote_in`, `Quoting` | `quote` (`quote_closure` is the prototype's way) |
| `alike`, `alike_kind`, `force` | `alike` |
| `rewrite` | `rewrite` (no depth: a hole's body mentions only its scope) |
| `Piece::reach` | `scoped`, `below` |
| `blocker` | `blocker` (Least.v) |
| `Unfold`, `head` | `asked` (Steps.v) |
