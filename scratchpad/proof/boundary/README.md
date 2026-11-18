# The boundary: what enters the engine and what leaves it

The proofs of `scratchpad/proof/` are about the engine. These are about
its edges: the tree a parser hands over, the block the kernel admits,
the diagnostics of a block refused, and anything else a run takes or
gives.

`./check.sh` builds every file in seconds against the design as of the
commit it names and prints (71d2a69d). `Assumptions.v` prints what each
theorem cited rests on; each prints "Closed under the global context".

## What enters (`Intake.v`)

| Property | Theorem | Condition | Made true by |
|---|---|---|---|
| A term holds no name; names live in the written tree | `names_leave_no_trace` (for every injective renaming) | elaboration reads a name only to find its binder | the rules of elaboration |
| A part written twice is one question with one answer, from which its place cannot be told | `place_of_a_shared_part` | its rule reads no place | — |
| The place is a context in force, read only by a refusal: answers are given again at every place, a refusal names its part, the first refused is blamed | `place_in_force`, `reuse_is_sound` (DReuse.v) | the walk puts each part's place before asking it | the language's walk, in one place |
| A check kept, woken elsewhere, refuses naming the place it was kept at | `kept_check_keeps_its_place` | the engine keeps a check's contexts | the engine |

What is written is terms of the ordinary kinds, with the elaborator's
own (a name, a blank, a number), read by the same verbs. Beside its
structure the written tree carries one datum per node, where it stands,
from which the name's text and the place are both derived.

## What leaves an admitted block (`Leaving.v`)

| Property | Theorem | Condition | Made true by |
|---|---|---|---|
| Only a run of the kernel makes a block admitted | `untold_stays_untold` (general), `only_the_kernel_admits` | only the kernel's rule of admission tells it | the owner of a fact is the only one whose rules tell it |
| What leaves is what later blocks read: type, body, facts told of it | `what_leaves_is_read` | the kernel reads its own store alone | two stores, two languages |
| The way the kernel followed leaves | `the_way_leaves` | the kernel follows and does not search | whoever searches leaves the way as an answer |
| The record of what the block read leaves, for the next run | `reuse_is_sound` (DReuse.v) | — | memory between runs |

Nothing of the elaborator's store leaves: its unknowns, logs, memos and
checks kept.

## What leaves a refused block (`Diagnostics.v`)

| Property | Theorem | Condition | Made true by |
|---|---|---|---|
| A refusal names its part, its reason and data | `place_in_force` | as above | the walk |
| A second place: where a variable was bound | `second_place` | the walk puts each binder's place in a slot of its level | the walk |
| A warning is not a refusal | `warning_is_not_a_refusal` | a warning rides on an answer; told from inside an attempt, it is refused | the rules |
| One waking stops at the first check that refuses, the one kept last, and names it | `waking_stops_at_the_first_refusal` | — | the design |
| A conflict between two tells names both: the stop the refused value and its place, the store the value that stands, in either order | `conflict_names_both_tells` | the report reads the work's stop | the design |

A refused block's question answers the fixed `Refused conflicted` and
keeps none of what conflicted, so a report made from the block's answer
cannot name the tells (`conflict_names_both_tells` in
`../catalogue/Reporting.v`).

## What else enters or leaves (`Inputs.v`)

| Property | Theorem | Condition | Made true by |
|---|---|---|---|
| Only the state, the program, the language and the budget enter | `readings_decide` (DCoverage.v), `budget_only_refuses` (DBounds.v) | the design has no other reading | the design |
| An option that changes answers is a context at the root, read and recorded | `option_is_read` | it is put before the run | the driver |
| What is assumed of the library is an input, as an axiom is | `assumed_is_an_input` | it is told before the run | the driver, from the library's externals |
| The order of the source is data, not the order of work | `order_is_data` | blocks that do not read each other | order-free telling; what a block may see is put as data |
| Exports leave with a module's blocks | `exports_leave` | names stay beside terms | the elaborator |
