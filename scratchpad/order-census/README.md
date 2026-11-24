# The order census

Two measures that size what a rule sees of the engine's state, for the
design in which a rule sees only immutable content and stable answers.
The instruments are on `explore/order-census`; nothing of it lands.

- `runs.py OUT` runs the whole measure (`kernel-on-machine/measure.py`)
  once per configuration, and keeps each run's lines.
- `compare.py OUT` compares each run with the base, definition by
  definition and order by order.
- `reads.py DIRECTORY [PHASE]` tabulates the census of reads.

## The instruments

All are in `luminus_structures/src/census.rs`. Each knob is a seed read
once from the environment; 0 or unset is off.

- `LUMINUS_ORDER`: `Ord` of `Id<T>` (`id.rs`) and of the terms'
  `Unknown` and `Import` (`form.rs`) compares a keyed mix of the number,
  then the number.
- `LUMINUS_HASH`: the seed of `WordHasher` and `hash_words` (`hash.rs`).
- `LUMINUS_MAP_ORDER`: `Map` and `Set` walk their entries in a
  permutation of their places (`map.rs`); a walk that changes them lays
  them so first.
- `LUMINUS_NUMBERING` was already there: the drawn numbers of arenas and
  cells (`numbering.rs`).

The engine's orders stay as they are, so the schedule is the base's.
`Id<T>` keeps the natural order where `T` is a type of `luminus_machine`
or `luminus_rules`. A `Map` keeps it where it was made in one of those
crates (`#[track_caller]` records the place it was made).

A line of the measure carries `frozen:`, a digest of what the core froze
for the statement's members: each node's head as `parted` writes it, an
imported member by name (`luminus_elaboration/src/measure.rs`,
`terms_digest`).

The census of reads (`LUMINUS_CENSUS=DIR`) keeps a stack of runs per
thread, one per machine alive. In the run on top, each event takes the
next number: a hole told (`bound_in`), a second value met by a class
(`equated`, two terms), or a read. At the end of the run each read is
classed by whether the hole it met was told before it, later or never.
The reads are:

- `Store::node_as_it_stands`, by its caller's place;
- `weak_head_where` meeting a hole, as it waits or stops;
- `Identity::identical` of two checker values, by its caller's place;
- the machine's `lead` (`Asking::Final` of a hole), `as it is` and
  `as they are`.

The rule is the listed rule whose resume is running
(`RuleRuns::resume`), or the rule that yielded the verb for the machine's
reads.

## Measure 1: does a result follow the order of creation?

Base: 5527 definitions, 16581 lines (the engine's order, seeds 7 and
1013). Each row counts definitions with any line whose `today`, `core`
(fault and place), `admitted`, `terms` or `frozen` differs from the base.

| run | knobs | definitions changed | steps alone moved |
|---|---|---|---|
| again | none: the control | 0 | 0 |
| order-11 | `LUMINUS_ORDER=11` | 0 | 6 |
| hash-11 | `LUMINUS_HASH=11` | 0 | 0 |
| map-11 | `LUMINUS_MAP_ORDER=11` | 0 | 0 |
| numbering-11 | `LUMINUS_NUMBERING=11` | 0 | 0 |
| every-22 | all four at 22 | 0 | 9 |
| every-33 | all four at 33 | 0 | 7 |
| census-every-22 | all four at 22, with the census | 0 | 9 |

Every run also has 0 differences between orders, and no program stopped.

Steps move only where `LUMINUS_ORDER` is on, by at most 2% (`leaf`, 383 to 389):
`decidable_order_of_fixed_integer` (75318 to 75114),
`fit_past_left_fits_right`, `size`/`size_all` of `termination/cycles.lus`,
`leaf`, `last`, `data`/`generic`/`small` of `judgments/capture.lus`,
`first` (drawn orders only), `c`. The order of handles changes the work,
never the result.

What the knobs reached, with all four at 22 (the whole process, so the
old kernel and today's elaborator too):

| comparisons of handles permuted, by the type | count |
|---|---|
| `Id<luminus_terms::SiteMark>` (sites, shared by the core and today) | 21247538 |
| `Id<luminus_checker::table::Told>` | 13468488 |
| `Id<luminus_checker::features::actions::ActionTold>` | 776 |
| the old kernel's node types | 27068777 |
| comparisons left natural (the machine's types) | 281365232 |

| walks of maps permuted, by the crate that made the map | count |
|---|---|
| `luminus_kernel` | 2185881 |
| `luminus_elaborator` | 1006095 |
| `luminus_decide` | 10577 |
| `luminus_checker`, `luminus_elaboration` | 0 |
| walks left natural (the machine's maps) | 856310 |

So the core's rules order two handle types, `Told` and `ActionTold`, and
walk no `Map`. What they keep by hash (`Dictionary`, `FrozenMap`,
`InternedSets`) they read only sorted (`entries`, `entries_by`,
`items_by`), so a hash seed cannot reach a rule.

A run made before the split was right (see "what surprised") permuted
the machine's own maps too: its schedule moved, and still nothing
changed.

## Measure 2: how often does a rule act on an answer that later changes?

An answer later changed where the read met a hole not yet told that was
told later in the same run, or read a lead that a second value met
later. The run is the census with no knob (`census-plain`). In the
engine's order:

| kind | outcome | reads |
|---|---|---|
| as it stands | no hole | 109291909 |
| as it stands | no hole at the head, one deeper | 6002159 |
| as it stands | a hole, told before | 10790115 |
| as it stands | a hole, told later | 516513 |
| as it stands | a hole, never told | 2320311 |
| identical | identical | 34161097 |
| identical | not identical, no hole | 4090031 |
| identical | not identical, a hole deeper | 288574 |
| identical | not identical, a hole at a head, told before | 709137 |
| identical | not identical, a hole at a head, told later | 174317 |
| identical | not identical, a hole at a head, never told | 6676 |
| lead | one value | 817063 |
| lead | a second value before | 22231 |
| lead | a second value later | 21416 |
| as they are | a value | 229677 |
| as they are | a hole, told before / later / never | 4663 / 23935 / 644 |
| weak head, waits on a hole | told before / later / never | 233205 / 6703 / 3457 |
| weak head, stops at a hole | told before / later / never | 21284 / 2517 / 54 |

In the engine's order: 169737688 reads, 745401 of them (0.44%) later
changed. In the drawn orders: 334797419 reads, 1480159 later changed.
The checker's admission of the frozen block: 33346261 reads, none
changed. The base run and the run with places named agree exactly.

By rule, in the engine's order:

| rule | answers that later changed |
|---|---|
| `conversion::Unify` | 454598 |
| `conversion::Converts` | 147869 |
| `properties::OfType` | 55977 |
| outside a rule: the order of runs of `Unify` (`heads_as_met`) | 52672 |
| `holes::Elaborate` | 19178 |
| `questions::Check` | 7040 |
| `decided::Decide` | 3075 |
| `questions::Infer` | 2236 |
| `stated::Stated` | 885 |
| `hypothesis::FromHypothesis` | 773 |
| twelve others | 1098 |

A read as it stands never changes its answer: a value is an interned
node, and the read does not go through a hole. What changes is whether
"a hole here" is still true of the value. So each place below is classed
by what its code does with that answer, read off the code.

| what the answer did | changed answers | places |
|---|---|---|
| waited, or was read through once told | 113926 | 15 |
| an identity shortcut: "not identical" goes on to compare | 174317 | 3 |
| written as a mention, or named as the question holds it | 110993 | 5 |
| the same branch, told or not, by an invariant | 9157 | 5 |
| decided: the unifier solves the hole or hands the pair on | 325735 | 9 |
| decided: outside that protocol | 11265 | 3 |

- Waited or read through: `evaluate.rs:984, 1034, 1050, 1069, 1083`
  (the reader's weak head), `rename.rs:519, 1341, 1354, 1876, 2041,
  2148, 2166, 2172, 2204` (the unifier opens through a told hole, or
  waits), and the lead (`task.rs:1273`). Every value of a class has one
  weak head, so a second value does not change what a lead is read for.
- Identity shortcuts: `rename.rs:1862`, `convert.rs:218, 276`.
- Mentions: `canonical.rs:229` (the visitors that write the value again
  keep the hole), `rename.rs:653` (renaming writes the hole met),
  `rename.rs:1704` (the holes a `Unify` question names, read for the
  order of its runs), `evaluate.rs:527`, `number_values.rs:687`.
- Invariants: `functions.rs:418` and `evaluate.rs:430` (a kind hole is
  read the same, told or not), `world.rs:1721`, `functions.rs:563` and
  `rename.rs:443` (no hole is ever told a join point).
- The unifier: `rename.rs:1866, 1867` (`solvable`), `1872, 1873`
  (`kind_met`), `2067, 2071` (`solve`), `456` (`invert`),
  `convert.rs:291` (`at_hole`: a side at a hole goes to `Unify`), and
  `as they are` (`task.rs:1380`). This is the protocol the design
  names: the unifier reads holes as they are and tells only what every
  later filling keeps.
- Outside that protocol, the state reads in disguise:
  - `rename.rs:2045` (`left_out`, 7006): each value of a hole's scope
    is opened one step. If the value it opens to waits on another hole,
    the binder is marked left out, though that hole, once told, may be
    the variable. The marks choose what a solution may mention.
  - `rename.rs:1226` (`scope_kept`, 3301): a value of the scope that is
    no variable as it stands is taken as bound, not kept.
  - `actions.rs:252` (`Parts::answer`, 958): a type that is a `Sort`
    as it stands makes the answer's acting erased. A type at a hole later
    told a sort keeps it acting, and the answer of `Check` or `Infer`
    holds that.

None of the three changed a result in any order the measure drew.

## What the instruments cannot see

- An order that goes around `Ord`: a sort by `.index()` or by
  `.word()` of an `Id`, and a place in a `Vec` or a `Table` used as
  data. The numbers of arenas and cells are drawn, but `Id`'s are not.
- `Member` keeps its order. It is the place in the source, so content.
- The engine's own orders, by design. Language functions the machine
  calls outside a rule's resume (`shape`, `order_of_values`, `join`)
  still see the knobs.
- Three permutations per knob: 11, 22 and 33. A dependence that only
  some permutations show may be missed.
- `frozen` digests what `parted` compares. A form with no parts there
  (a sequence, a `let`) is read by its variant alone.
- "Told before" and "told later" are by any space, not the reader's
  view: a hole told in another attempt counts.
- A read inside a `#[waits]` function is placed where the read is, not
  where its caller is, since `#[track_caller]` does not cross the
  coroutine. `variable_level` and `at_hole` carry their callers' places.
- Conversion's own "not equal" (`same`, `Converts`) is not instrumented;
  only identity is.
- "Decided" is read off the code at the 40 places, not measured.

## What surprised

- Nothing moved, under any knob, at any seed. A run made with a bug in
  the split of the counts also permuted the machine's own maps, and its
  schedule. That run changed nothing either.
- The map knob cannot reach the core: no map the checker or the
  elaborator makes is walked. "Maps in the order of creation" is a
  question for today's elaborator and the old kernel only.
- Reads that saw a hole already told outnumber the ones whose hole is
  told later, 20 to 1 (10.8 M to 0.5 M as it stands). As it stands
  ignores a told hole by design.
- 44% of the changed answers are in the unifier's own decisions, and
  3 places, 1.5%, decide outside its protocol.
- The census costs about 50% more instructions: 2694 G with it, about
  1790 G without.
