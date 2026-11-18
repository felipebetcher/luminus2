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

A term is a variable by index, a cell, or a node. A value is a variable by
level, an empty cell, a node of values, or a closure: a body under k
variables with the values around it. `eval`, `quote`, `alike` (comparing
part by part) and `rewrite` are defined once, for every signature
(`Terms.v`).

## What is proved

| Property | Theorem | Condition | Who makes it true | What the prototype would change |
|---|---|---|---|---|
| **1. What a kind says is least** | | | | |
| The engine reads nothing of a kind but its signature | `eval_renamed`, `scoped_renamed` (Least.v) | — | the engine | — |
| How many variables each part stands under is forced | `slots_are_forced`, `scope_needs_slots` | the engine computes a term's scope | the author, in `map` | one number per part in place of `piece`, `under` and `list`; a part under two or more variables cannot be written today |
| The used part is forced, and exact | `used_is_forced`, `verdict_is_right`, `used_must_be_exact` | a refusal is not overturned by a fill; a wait is not left where nothing can come | the author: mark the part whose head a step reads | — |
| Patterns of depth one suffice where a rule may ask about a part | `deep_is_shallow` | — | — | — |
| `map` visits the same positions whatever `Parts` | the definition of a kind | — | the author, by hand, today | derive `map` |
| **2. What the engine derives is right for every kind** | | | | |
| Reading back what a term comes to is the term with the environment, read back, put in | `quote_eval_env` (Terms.v) | the term's variables are in the environment | the engine | — |
| In the identity environment: the term with its filled cells read through | `quote_eval_identity`, `quote_eval_empty` | — | the engine | — |
| Evaluating a value read back gives the same read-back | `quote_eval_quote` | a cell holds a term over its own scope that mentions no filled cell | the engine | — |
| …and not the same value | `eval_quote_not_identity` | a binding kind and a kind with no part | — | rules see a value only through its kind, data, parts and `given`; `Value: PartialEq` is not open to them |
| A closure read back is the prototype's | `quote_closure` | the body mentions no cell made inside it | the engine | — |
| Alike part by part ⇔ one read-back | `alike_quote`, `quote_alike` | as above | the engine | — |
| A cell made under a binder breaks a call | `call_misses_cell` | — | — | **a defect**: valid programs are refused (confirmed by running) |
| A contextual cell commutes with evaluation in every environment | `contextual_commutes` | the content is a body over the cell's scope; a mention carries its terms | the engine | `Reference { cell, context }`; reading through is `given` |
| **3. Equal by shape; what stays beside** | | | | |
| Terms that differ in the numbers a run gave have one key | `canonical_renamed`, `canonical_translated_back` (Shape.v) | the renumbering is one to one | the engine | the key numbers cells and names in order of first appearance |
| A number of the run kept as data breaks the key and is unseen | `data_hides_it`, `as_a_part_it_is_found` | — | — | `Instance.site`, `Reading.block`, `Defined.cell`, `Defined.root` become name leaves |
| A store keeping each shape once keeps nothing per occurrence | `kept_once_has_no_occurrence` | — | — | — |
| Data kept beside, by path, loses nothing | `beside_loses_nothing` | — | — | — |
| **4. The engine's own kinds** | | | | |
| A hole and a name are two kinds | `one_kind_cannot`, `two_kinds_can`, `names_are_stable` (Own.v) | — | the engine | a `Name` kind, compared by identity, never filled |
| Index in terms, level in values | `terms_stay_where_moved`, `levels_in_terms_move`, `indices_in_values_move` | — | the engine | — |
| **5. Terms and values** | | | | |
| A canonical form pays the size of the body at a step | `canonical_pays_the_body` (Forms.v) | the store keeps each shape once | — | — |
| A closure is made in one step and is not canonical | `closures_are_not_canonical` | — | — | the doc of `make` says a value is computed; it is made as written, and steps are asked for |

## How far "least" holds

- **Over every design.**
  - A hole and a name are apart: two runs the engine cannot tell apart
    need two outcomes.
  - Nothing per occurrence can be kept with a shape kept once.
  - No one form is both canonical and cheap to step.
- **Relative to the grain: the engine sees a kind only through `map`.**
  Within it, the variables of each part, the used part and the outline
  are each forced, and nothing more is read.
- **Relative to "equal by shape is the same object", per phase.** An
  index in a term and a level in a value.
- **Argued.**
  - A name is not a level.
  - Taking steps only where asked is least.
  - "At most one used part" suffices for waiting. A set of used parts
    would be needed only where a feature brings a kind at a second
    principal position.
  - A hole left open in a kept answer is a parameter of the answer, and
    each asker instantiates it with holes of its own.

## Not proved

- **Steps.** The model takes no step. Conversion up to steps (`Equal`
  with `head`) is the rules' part, and its laws are not proved here.
- **Contextual cells, everywhere.** `contextual_commutes` proves the
  remedy for one mention. The engine with contextual cells in place of
  plain ones is not modelled.
- **Fills in the middle of a run.** A store that changes while a value
  is held is covered by reading through: `quote` reads the cells as they
  are now. Only stores whose contents mention no filled cell are modelled.

## The model and the Rust code

| Rust (`../../store/engine.rs`) | Model |
|---|---|
| `Kind::map`, `Parts::{piece, under, list}` | `slots` (0, 1, item i under i) |
| `Parts::used` | `used`, `blocker` |
| `Term`, `Variable`, `Reference` | `term`: `Node`, `Var`, `Hole` |
| `Value`, `Free`, `Waiting`, `Closure`, `Values` | `value`: `VNode`, `Free`, `Empty`, `Clo` |
| `evaluate_in`, `build_kind` | `eval` |
| `quote_in`, `Quoting` | `quote` (`quote_closure` is the prototype's way) |
| `alike`, `alike_kind`, `force` | `alike` |
| `rewrite` | `rewrite` |
| `Piece::reach` | `scoped`, `below` |
| `blocker` | `blocker` (Least.v) |
