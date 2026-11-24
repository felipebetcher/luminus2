# The engine's prototype

Measures for `scratchpad/kernel-on-machine/engine-interface.md` (on
`origin/explore/engine-interface`): one head to a class, the unifier with
no read of absence, the order by structure. Nothing of it lands.

- `LUMINUS_PROTOTYPE=DIR` makes the measure net write the counts of each
  process (`luminus_structures::prototype`, `luminus_checker::prototype`);
  `counts.py DIR` sums them.
- `against.py BASE TIP` sets each definition a run measured beside its
  line in a base run, both kept by `measure.py --keep`.
- `unify::WAITING` chooses how `Unify` goes on through the holes a pair
  waits on.

The base is the whole measure at 45cfb3dd with the instruments off: rows
as `origin/explore/one-store` at d24d8b43, 1741 G instructions (0.998 of
it), the library 471 G and 109.5 MB, 2 differences between orders
(`excluded_middle`, `rational_sum_of_integers_is_integer_sum`).

## 1. One head to a class

The design's `shape` of each value a class holds or a read meets, the
values grouped by the equations the language accepted, in the engine's
order; the whole measure.

| | count |
|---|---|
| classes with a head | 69,868 |
| classes with two heads or more | 304 |
| … an `Equal` beside what it stands for (its row) | 156 |
| … a proof beside a variable of a proposition | 116 |
| … an equation in scope (two variables, two constructors) | 17 |
| … a number (`Natural` beside `Offset`) | 10 |
| … eta (a function beside another head) | 5 |
| the checker's reads by head | 920,619 |
| … of a class of two heads (`Fault::TwoHeads`) | 1,454, in 211 classes |
| … of a class of only `Other` (a barrier each) | 84,133, in 10,671 classes |
| ……… a definition not applied | 41,760 |
| ……… a call that does not open (held, opaque, external) | 23,746 |
| ……… a variable taken apart by a `match` | 17,006 |
| ……… a call of the block in work | 1,615 |
| … of a class of only values that wait | 237,269 |

The classes join equations accepted in trials later given up too, so the
counts may be a little high.

## 2. The unifier's waiting

Each form against the base: the whole measure for `ThroughWithSets`, then
for the others three folders (`propositions`, `traits`, `loops`), the
definitions that moved, and the library once, capped at 300 s.

| form | instructions | definitions moved | differences between orders |
|---|---|---|---|
| `ThroughWithSets`: a `Through` for each hole, with the read set | ×6.06; library ×19.1 | 27 at the bound of steps (2 at the base) | 0 |
| A, `Through`: the pair and the hole alone | folders 0.82 to 1.01 | ~48 in the three folders, most refused stuck | 0 |
| B, `Barrier`: `left_out` taken at a barrier | folders 1.00; library 1.034, steps 1.18 | library 14 (5 at the bound, 3 `Mismatch`), `loops` 2 | 0 |
| A', `Blocked`: `left_out` waits, no barrier | folders 0.94 to 1.00; library 0.74 | library +104 refused, `propositions` 6, `loops` 15 | 0 |

`ThroughWithSets` over 23 folders (the library not counted): 404,765
readings that wait posted 508,008 `Through`, 445,425 of which ran.
B in `part_less_is_transitive`: 1,521 barriers in one block.

Of today's unifier, one outcome reads an absence a later tell could undo:
`left_out` reads a value of a scope that opens to a second hole not told
as no variable. B and A' move it, and with it the choices that read the
inversion it gives (which of two holes is solved, a pattern solved,
pruned, an escape). The rest read only stable answers: an escape is a
conflict only where the variable is rigid, a prune drops only variables
met rigidly, `scope_kept` waits where a value is no variable, a pair of
rigid heads is taken apart into a `Unify` for each part.

### A binding's name as a variable with a definition (form C)

`luminus_checker::LETS`: the scope after a binding keeps its name as a
variable, and what the binding gives it is a definition beside it, a
refinement a weak head opens (`scope_given`); a hole's `under` leaves the
definitions out (`scope_taught`), and `left_out` leaves a place out where
the scope defines it, by the scope alone. The inversion maps a place left
out as the variable the mention gives it there, where it gives one. With
A' (`Blocked`), against the base, each run of the folders and the library
once:

| | base | C with A' |
|---|---|---|
| `propositions`, `traits`, `loops` | 43.55, 40.94, 37.93 G | 43.09, 40.94, 37.99 G |
| … definitions moved | | 2 (`excluded_middle` keeps its row, its terms part elsewhere; `walk_list` counted apart for another reason) |
| library instructions, heap | 471.3 G, 109.5 MB | 605.1 G, 795.3 MB |
| library steps, engine's order | 7,721,727 | 7,865,227 (1.019) |
| differences between orders | 1 in the library, 1 in `propositions` | 0 |
| steps blocked where `left_out` reads a hole | | 0 |

None of A''s stuck definitions stays stuck: `left_out` reads no hole. The
library moves 47 definitions, none by a read of absence:

| moved | count | why |
|---|---|---|
| stands, or counted apart, to "a goal not decided" | 35 | a decided goal reads a binding's name as a local with no value |
| stands, or counted apart, to `Mismatch` | 5 (`fixed_integers.lus`) | not found |
| to the bound of steps or of the clock | 2 (`rational_product_with_inverse_is_one`; `niche_value_is_exact_window`, which holds 818 MB) | a weak head opens each definition wherever it reads the variable |
| better (counted apart to stands) | 2 | |
| other | 3 | |

## 3. The order by structure

| what the order serves | comparisons | nodes walked |
|---|---|---|
| ties of choices at one place, by today's sort (`Decide` 17,199, `FromTable` 24,630, `FromHypothesis` 10,570, `Taught` 6,455, `Defaulted` 62) | 58,916 | about 1 each |
| the value a class with no head settles at | 137,876 | 146,882 |
| the sides of a pair in a class with no head | 10,581 | 26,557 |

No two distinct values compared equal: `Fault::Alike` never fires on
values. Every store a choice reaches interns by content (the checker's
values, the terms that grow, frozen blocks; sites are one per place made),
so it cannot fire on a choice. Today's order leaves 4,745 `Taught` ties
and 75 `FromTable` ties equal; their cost by structure is not measured.

No type of the old kernel that derives `Ord` holds a `Site`: its 13 order
by `Id` handles, numbers of creation. `luminus_terms`' levels (`Edge`,
`One`, `Link`, `Atom`) derive `Ord` over `Site`, to lay out arrays read
by lookups.
