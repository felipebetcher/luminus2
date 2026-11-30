# The rules of `theory.md`, `proofs.md` and `concurrency.md` read against their code

Each rule of these three files whose row in `rules.md` is in state `rules`
and was not read through (its last column `searched`, or `read` of a
comment or of a part only), read here case by case against the code that
decides it. Line numbers of `language/` and of `compiler/crates/` are those
of `6744bae4f`. A path `count/src/...` is `compiler/crates/luminus_count/src/...`.

Probes are under `scratchpad/health/probes/`, each checked alone with
`compiler/target/debug/luminus check --root std=library FILE` (the binary
built from the sources of `6744bae4f`). A probe names, beside each
definition, the case and what the text expects.

## Summary

### Counts

The rows of these three files in state `rules` are 66. Three of them were
`read` already and are not read again here: `theory.md#classes`,
`theory.md#the-class`, `proofs.md#no-size/a-tag`. The other **63** are
read below, each with its table of cases.

| Verdict | theory.md | proofs.md | concurrency.md | total |
|---|---|---|---|---|
| `whole` | 17 | 34 | 7 | **58** |
| `partial` | 3 | 1 | 1 | **5** |
| `not read` | 0 | 0 | 0 | **0** |

`partial`: `theory.md#where-marks-are-written/three-kinds-of-function`,
`#what-a-type-is-made-of`, `#universes/variance`;
`proofs.md#decided-arithmetic/outcomes`; `#waits/a-wait`.
`proofs.md#decided-arithmetic/terms` and
`#decided-equality/two-procedures` were partial for the views,
`theory.md#conversion-and-equality/arithmetic` for the difference of
`Natural` that holds its proof, and `proofs.md#contents` and
`#contents/filled` for a cell out of range and a record field by field,
built on `rules/open-items` (their sections below).

The place `rules.md` names was right for every rule. Places it does not
name: the stage `OneValue` (`checker_tokens/src/stages.rs:976`) and
`telescope.rs` `one_value` for `proofs.md#decided-holes/one-value`;
`luminus_terms/src/form.rs` `Judgment::at_declared` (1024-1040), which
decides every judgment at a declared former by its class before any
instance is read; `checker/src/definition.rs` `state_role`, which says which
calls are atomic instructions, for `concurrency.md#invariants/an-atomic-invariant`;
`checker_asking/src/views.rs` `view_of` for the views of
`proofs.md#decided-arithmetic/terms`; `decide/src/closure.rs`
`numbers_asked` for `proofs.md#decided-equality/two-procedures`.

### Cases with no code, by theme

**Arithmetic.**
- At the rational sort a failing goal is never the counterexample
  LUS3001 the text promises (`proofs.md:223-227`): a value of `Part` or
  `Rational` is read through its top and its bottom, which are products,
  so `p < q` not giving `q < p` is LUS3008, with tops and bottoms of `0`
  among the values shown. Probe `proofs-decided-arithmetic-outcomes.lus`
  `rational`, `part`.

**Waits.** A lock and a loop that spins are waits the checker does not
prove (`concurrency.md:93-94`): they rest on the turn that waits, absent
already in `rules.md`. No probe.

**Kinds and levels.**
- "A definition that may not end runs, whatever its result"
  (`theory.md:160-161`) has no code in `kind_found`
  (`conversion/src/class.rs:680-705`). It is likely unreachable: an
  `unbounded` loop asks an `Obligations` token, whose binder makes the
  function run. No probe.
- Two sentences of Variance have no code found: "the global of a `type`
  statement is its former applied to its parameters, whose binders are
  read nowhere", and what "a lemma is compared by its body" decides
  (`theory.md:576-577`, 588-589). They may have no verdict of their own.

### Where the code decides by shape, position or a name

- `count/src/replay/region.rs:145-146` reads the kind of an invariant by
  the number of its constructor (`1` is `.Local`, `2` `.Sequential`), and
  337-350 (`among`) a `List` by constructor `1` and two fields: bare
  numbers past `luminus_values/src/enumerations.rs`, which has `ListForm`
  and nothing for `Kind`.
- `checker_search/src/equality.rs:2787-2793`: the closure tests the
  quotient's role itself, a second reader of "how two values of a `type`
  are one" beside `conversion/src/values_of.rs`, which says the role is
  read nowhere else in the rules. The probes show the two agree.
- `rules/src/positive.rs`: positivity is not a property of the one walk of
  a type, as `theory.md:357-367` says each property is; its module says
  why.
- `checker_search/src/disjunction.rs:118-170`: a constructor of no field is
  no case, and any proposition is a field, where the text asks "goal forms
  and nothing else" and says nothing of a case of no field.
- `conversion/src/telescope.rs:294-330` (`one_value`) builds the one value
  of a type by a walk of its own, beside the judgment `OneValue`.
- `decide/src/products.rs:54` (`DIVIDED = 8`): a product of more than eight
  factors brings no divisor fact. It only refuses.
- `conversion/src/level.rs:20-27`, 320-334 (`same_sort`): below a `max`
  that is no single level a fact is refused, "which refuses more than the
  least levels would", against `theory.md:565-566`. Not reached by a probe.

### Where the text contradicts itself or is silent

- A token used by one branch and not another: `theory.md:57-59` says
  LUS4001, `syntax.md:1247` LUS4023. The code says LUS4023 (probe
  `theory-classes-counting.lus` #6).
- `Splits` of a `tracked` former: `proofs.md:719-722` asks an instance of
  `Fractional` and the arguments to split; `theory.md:409-418` says the
  instance stands in the place of the walk. The code does the second
  (probe `proofs-splits.lus` `wrapped`, accepted).
- The table of `Equal` has no row for two function types of one kind that
  differ in a mark; the code gives `Empty` (probe
  `theory-conversion-and-equality-equality.lus` `marks`), the sound
  reading, which the text's rows would make a provable tuple.
- "A natural number for each of the integer sort" (`proofs.md:225-226`):
  an `Integer` counterexample is `-1`.
- Three verdicts with the right code and other data: the hole of `Valid`
  proves the length after reading the value, so a list too short is "not
  read", without the counterexample `proofs.md:647-650` promises; an
  instance's premise of `Plain` that fails is LUS3001, not LUS3005; a
  byte no rule reads is not named (`proofs.md:565`).

### Found on the way

Decided equality at a record with a proof field,
`Q = type { (x: Natural, small: x < 10) }`, `a.x == b.x` proving
`a == b`, is accepted (probe `proofs-decided-arithmetic-terms.lus`
`with_proof`; `tests/equality/records_with_proofs.lus`).

### What was not read

- The three rows already `read`, named above.
- Through, not only at the places a case names: the machine of evaluation
  (`values/src/evaluate.rs`); the search of the arithmetic
  (`decide/src/search.rs`, `simplex.rs`, `bounded.rs`), so "the procedure
  is complete on both" was probed, not read; most of the reading of
  numbers (`conversion/src/reading.rs`, 4367 lines) and of the closure's
  reader (`checker_search/src/equality.rs`, 4176 lines); `writer/src/proof.rs`;
  `model/`.
- A case marked `not probed` in a table has its code named and read, and
  no program was run for it.

## The rules

### `theory.md#classes/counting`

The text states counts as an algebra (`0`, `1`, `*`, sums and products).
The code keeps no counts: each local held once has a slot that a use fills
once (`count/src/replay/uses.rs`, module comment and `used`), and a
position is an `At` the replay computes from the event a rule of typing
logged (`count/src/replay.rs:761-860`, `held_position` at 1185-1212). The
algebra is not written anywhere; the slot gives the same verdicts where
a value is held `free` (any count), once (exactly 1) or `ghost` (0).

| Case of the text | Code that decides it | Probe |
|---|---|---|
| A use **runs**: an argument for a binder held `free` or `linear` (35) | `replay.rs:1205-1210` (`Held::Free` → `Copied`, `Held::Linear` → `Once`) | tests `usage/counts.lus` |
| A field or a scrutinee in the program of a value in the program runs, wherever its `match` stands but in an erased position (35-37) | `replay.rs:815-855` (`EnterSubject`: `Taken`, `Project`, erased first at 820); `uses.rs:425-430` (`At::Taken`) | `theory-classes-counting.lus` #7: a `match` on a `linear` record inside a `ghost` binding counts 0, accepted |
| **Tracked**: an argument for a binder held `tracked`, a field or a scrutinee held so; a `linear` value there is used once (38-39) | `replay.rs:1210` (`Held::Tracked` → `Once { tracked: true }`); `uses.rs:438-440` (a token where a value runs, `TokenWhereValueRuns`); `log.rs` `Given::held_inside` (562-575) | tests |
| **Erased**: inside a type (40) | the argument of an erased callee is erased: `typing/src/call.rs:613` (`self.erased \|\| ...`), 1378; a declared type: `typing/src/declarations.rs:33`; the replay stops at an erased position: `replay.rs:1195`, `uses.rs` via `resolve` (`replay.rs:1242`) | tests (`measure` in `usage/counts.lus`) |
| Erased: an argument for a binder held `ghost` (40) | `replay.rs:1203-1204` (`Held::Ghost` → `Erased` or `Unheld`) | tests (`glance`) |
| Erased: the value of a binding written `ghost` (41) | `log.rs:585-587` `erases_ghost` (a name written `ghost` erases; one held `ghost` by its type alone is `Unheld`, where a call still runs) | `theory-classes-counting.lus` #1: accepted |
| Erased: the body of an erased function (41-42) | `typing/src/binders.rs:1233` (`enter_erased` for `Kind::Erased`); `replay.rs:1008-1009` | tests |
| Erased: a lambda where an erased value is expected (42-43) | the lambda takes the kind of the expected type (`binders.rs:1233`, the kind from `Kinded`) and `replay.rs:1009` (`erased \|\| paths.erased()`) | `theory-classes-counting.lus` #8: a lambda for a `ghost` binding mentions a token twice, accepted |
| Every binder a term there brings is held `ghost` (43-44) | `replay.rs` `Event::Bind` (`if replay.paths.erased() { Held::Ghost }`, 897-898) | #8 |
| The body of a lambda for a tracked function type is tracked wherever the lambda stands (44-45) | `replay.rs:1007-1009` (`kind != Kind::Tracked`) | `theory-classes-counting.lus` #3: a tracked lambda in a binding that is not counted drops its token: LUS4001, as written |
| A use counts 0 erased, 1 elsewhere; a variable into a binder held `free` counts `*` (47-48) | no counts: `uses.rs:432-458` (`Held::Free` refuses nothing; once-held fills a slot; `Copied` of a `linear` is `FaultKind::Copied`) | tests |
| The result of a function, and each field of its result tuple, counts 1 (48-50) | `replay.rs:790-813` (`EnterResult` → `At::Result`); `replay.rs:1206-1208` (a `free` field of a result tuple → `Once`) | #4 accepted; #5 `.Some(value = v)` of a `linear` `v`: LUS4001, as written |
| Counts add and multiply by the position (50-53) | no algebra: a position is the innermost `At` on the stack of positions (`replay.rs` `Paths::flow`, `resolve` 1225-1250) | not probed beyond the tests |
| An argument of a call or constructor counts by its own binder, `y: u64 = take(token)` (53-56) | each argument enters its own position (`call.rs:1376-1386`) | #2 accepted |
| `free` any count, `linear`/`tracked` exactly 1, `ghost` 0 (56-57) | `uses.rs:432-458` (`ErasedUsed` for `ghost`, `UsedTwice`), `close`/`unused` at 804-889 (`NeverUsed`) | tests |
| Anything else (not used, used twice, used by one branch and not another) is LUS4001 (57-59) | `uses.rs` `branch_ended` 642-726 (`BranchesDisagree`), `close` (`NeverUsed`), `used` (`UsedTwice`) | #6b: a `linear` value used by one branch: LUS4001. #6: a **token** used by one branch: **LUS4023**, not LUS4001 |
| A record is counted field by field; the error may name a path (59-61) | `uses.rs` `part`, `locate`, `unused` (870-886 gives the path), `whole_by_fields` | tests (`second`) |

**Verdict: whole.** Every case has code. One case reads otherwise than the
text: a token used by one branch and not another is LUS4023, which
`syntax.md` (line 1247, "A token one path leaves and another does not is
LUS4023") says, while `theory.md:59` says LUS4001. The text contradicts
itself on tokens; the compiler follows `syntax.md`. The algebra of counts
is not written as such; the slots give its verdicts, and nothing found
contradicts it.

### `theory.md#where-marks-are-written/three-kinds-of-function`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| Erased when written `ghost function` (138) | the kind written is `Kinded::Is` of the syntax; `typing/src/binders.rs:1180-1190` (a stated kind must be the kind of the type, else `Wrong::Kind`) | tests |
| Erased when its result is a type (138) | `conversion/src/class.rs:686-689` (`kind_found`: a sort result → `Kind::Erased`) | tests |
| Erased when its result is `ghost` and no binder is declared of a type known to be used once (139-140) | `class.rs:690-704` (the result's class, then each binder: `Some(Class::Tracked)` or `known_used_once`) | tests |
| A binder of a class not known does not make it run (`symmetry`) (140-142) | `class.rs:696-699` (`known_used_once` is false for `T: Type`) | tests (`symmetry` of the prelude) |
| An erased function counts nothing: every binder held `ghost` (142) | `typing/src/binders.rs:1233` (`enter_erased`), `count/src/replay.rs:1008-1009`, 897-898 | tests |
| A type former unfolds where types are compared, and stands only where nothing runs (143-144) | unfolding: conversion (not read here); standing: `count/src/replay/runs.rs:157-159`, 185-192 (`ErasedFunctionRuns`, LUS4002) | tests |
| In a `ghost function`, a binder of a type known used once with no mark is LUS2057, whose fix writes `ghost` (144-146) | `count/src/log.rs:437`, 3406 (`Obligation::NotCounted`) | tests `usage/class_warnings.lus` |
| Tracked when written `tracked function`; its binders, result fields and body binders are held as fields of a value held `tracked` (147-151) | `count/src/log.rs:517-523` (`Given::tracked_binder`), 562-575 (`held_inside`: in a tracked function every part but an argument of a callee) ; `replay.rs:790-800` (result) | tests |
| Its body counts its tokens wherever it stands (152-154) | `replay.rs:1007-1009` | `theory-classes-counting.lus` #3 |
| Nothing in its body runs (rule 6), it admits any `match` (rule 5), it ends (154-156) | `runs.rs:154-156` (an action that runs in a tracked function, LUS4021); rule 5 and termination are read under `theory.md#rules` (outside this reading) | not probed |
| Called from a function that runs or another tracked function (156-157); a call of it where nothing runs is LUS4021 | `runs.rs:151-153` (`At::Erased if no_term`) | `three-kinds-of-function.lus` d: a tracked function that takes its token, called in a binding written `ghost`: LUS4021. A tracked function that gives its token back is a look there (`tokens.md#a-look`) and is accepted |
| Runs otherwise; a result of a class not known runs (158-160) | `class.rs:690-692` (the result's class not `No` → `Runs`) | tests (`identity` in `usage/counts.lus`) |
| A function type with no `->` runs (160) | `checker/src/functions.rs:282-286` (a signature with no `->` and no kind states `Kind::Runs`) | see a |
| A definition that may not end runs, whatever its result (160-161) | **no code** in `kind_found`; what may not end where nothing runs is refused (`runs.rs`, `MayNotEnd`). Not reachable as far as found: an `unbounded` loop needs an `Obligations` token (LUS4018), whose binder makes the function run | not probed |
| A declared function has the kind its type gives (163-166) | the same `kind_found` over its declared type | tests |
| Where a function type is expected, a function with no kind mark has the kind of that type (168-176) | `binders.rs:1186-1199` (`(None, Some(kind))` → the type's kind; waits where not found) | `three-kinds-of-function.lus` a: a function with no `->` where a `ghost function` type is expected: accepted |
| A kind mark on the function that is not the kind expected is LUS2001 (176-177) | `binders.rs:1187-1189` (`Wrong::Kind`) | b: LUS2001, as written |
| `free` and `linear` before `function` state no kind (125-127) | the mark is read as a class mark (`class.rs` `refuses`, outside this reading) | c: accepted |
| An erased or a tracked function used as a value where code runs is LUS4002 (179-181) | `runs.rs:157-159`, 185-192 (an erased one); a tracked one: the same `ErasedMention`, logged by `log.rs:2966-2969` | tests (`usage/erased_errors.lus`, erased only) |

**Verdict: partial.** "A definition that may not end runs, whatever its
result" has no code of its own: `kind_found` reads the result
and the binders only. No program was found where it matters, since
`unbounded` asks an `Obligations` token, so the case is likely
unreachable; it is listed under the cases with no code.

### `theory.md#what-a-type-is-made-of`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| A property: its class (352) | `conversion/src/class.rs:837-985` (`ClassOf`, a `Property` of the walk) | tests |
| A property: whether it holds a code address (353-354) | `conversion/src/walk.rs:1134-1190` (`HoldsCode`) | not probed |
| A property: whether it has one value, `OneValue`, or none (rule 5) (355-356) | one value: the judgment `OneValue` of `Judging` (`conversion/src/judgment.rs:770-964`); none: `conversion/src/built.rs:52` (`CanBeBuilt`) | `theory-what-a-type-is-made-of.lus` `loop_one` |
| A property: whether a former is positive in an argument (357-358) | **not a property of the walk**: `rules/src/positive.rs` is its own reader, which says so at its head (lines 1-12: "this is no property of that walk: it reads a type as written, forced and not at its weak head") | not probed |
| The judgments Depth, `Splits`, `Objective`, `Capturable`, No size, `Plain`, `NoMask` (359-364) | `judgment.rs:770-964` (`Judging`, one `Property` for all, `enters` per judgment at 857-878) | tests `judgments/` |
| Each property is read by one walk, and gives only its leaves and how the answers of the parts combine (366-367) | `walk.rs:233-358` (`Property`: `leaf`, `enters`, `join`, `either`, `across`, `assumed`), driver `walk_from`/`walk_shape` 608-665 | — |

**Verdict: partial.** Every property has code, and all but one are a
`Property` of the one walk. Positivity is read by a walk of its own
(`rules/src/positive.rs`), which reads a type as written and opens
definitions one at a time; the text says each property is read by one
walk. The code says why it differs. This is a place where the text's
general statement is not what the code does, not a missing verdict:
positivity has its code.

### `theory.md#what-a-type-is-made-of/parts`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| The fields of each constructor of a `type` at its parameters (369-370) | `walk.rs:705-741` (`walk_parts`, constructor by constructor, `constructors_read` may skip those never built), `each_field_chosen` 523-556 | tests |
| The fields of a tuple type with their marks (370-371) | `walk.rs:440-443`, 523-556 (`Part.mark`); `class.rs:924-932` and `judgment.rs:871-880` read the mark | tests |
| The branches of a `match` that waits (371) | `walk.rs:766-888` (`walk_branches`: each branch under the refinement of a variable scrutinee; a branch that is the same `match` adds nothing) | `theory-what-a-type-is-made-of.lus` `branches_objective` accepted, `branches_token` LUS3007 |
| The binders and the result of a function type (372) | `walk.rs:414-439` (binders `Negative`, result `Positive`) | tests (`judgments/depth.lus` `erased`) |
| The arguments of a declared former that its polarity lets the walk enter (372-373) | `walk.rs:452-486` (polarity of each binder of a sort, `Mixed` otherwise); each property's `enters` (`class.rs:921-923`, `judgment.rs:852-869`) | tests |

**Verdict: whole.**

### `theory.md#what-a-type-is-made-of/leaves`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| A variable, an application of a variable, a projection and a call that does not reduce are answered by a fact in scope at that part, or by the sort that ends their declared type (374-376) | `walk.rs:392` (`Shape::Waiting`); class: `class.rs:916` (`selected_class`); judgments: `judgment.rs:791-797` (a fact first), `waiting` 966-1005 (the sort) | `theory-what-a-type-is-made-of.lus` `by_sort` accepted, `no_fact` LUS3007, `applied` (a fact over parameters) accepted |
| A sort or a proposition is answered by the property itself (376-377) | class: `class.rs:866` (sort → `GHOST`); judgments: `judgment.rs:830-834` (a sort holds, fails for `OneValue`, `NoSize` holds and `Plain` fails); a proposition: `judgment.rs:835-843` (`waiting_proposition`) and the former leaf `former` (not read) | tests |
| A declared former is answered by what its declaration states (377-378) | class: `class.rs:897-912` (`stated_class`); judgments: `judgment.rs:1008-1047` (`declared`, read under the judgments below: see `proofs.md#objective` and the judgments below) | tests |

**Verdict: whole.**

### `theory.md#what-a-type-is-made-of/cycles`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| A `type` met again at the same parameters counts once (379) | `walk.rs:675-688` (`walk_former` finds it on the stack), `walked_again` 916-984 (`differ.is_empty()`) | tests |
| At other parameters it counts once where each argument that differs is a type with the same answer of the property (379-383) | `walk.rs:968-982` (`final_answer` of each pair, `by_answer`), `final_answer` 1068-1092 | `theory-what-a-type-is-made-of.lus`: `Nest(u64)` holding `Nest((first: u64, second: u64))` is `free` (`nest_free` accepted, `nest_token` LUS2019) and objective |
| A mention made of the arguments above it is read again (383-384) | `walk.rs:962-967` (`occurs_within` → read again) | not probed |
| A reach of Depth is read again (384) | `judgment.rs:952-954` (`by_answer` is false for `Depth`) | tests `judgments/depth.lus` (`Tagged`) |
| Within the budgets of Limits (385) | `walk.rs:633` (`nested`, the bound of the stack) | not probed |
| A cycle reads as the least answer for the class (385-386) | `class.rs:844-846` (`assumed` is `GHOST`) | tests (`Natural` is `ghost`) |
| ... and as the greatest for the judgments (386) | `judgment.rs:777-779` (`assumed` is `None`, holds), `cycle` 946-948 (but `OneValue` fails at a cycle, as `proofs.md#onevalue` says) | `loop_objective` accepted, `loop_one` LUS3004 |

**Verdict: whole.** The walk also checks, at other parameters, that a
variable renamed alike is the same mention (`renamed_alike`, 986-1062),
which the text states only under Depth (`proofs.md`).

### `theory.md#universes`

The lead-in is lines 528-541 (the paragraphs before **Blocks.**).

| Case of the text | Code that decides it | Probe |
|---|---|---|
| `Type` has levels, inferred and never written; each `Type` an unknown level; checking collects `a + k <= b` (528-530) | `conversion/src/level.rs:74-104` (`fact`, kept by `levels/src/facts.rs:209-216` `Keeping::fact`); the ranks are found by the proposer and checked by `levels/src/check.rs` `check_table` | tests |
| A `Type` used as a value of a `Type` lives one level up (530-531) | `level.rs:383-397` (`type_of_sort`: raised by 1) | tests |
| A type at one level is a type at every level above (531) | `level.rs:247-318` (`levels_at_most`: a found level at most the expected) | `theory-universes-parameters.lus` `up` accepted |
| A `type` is at the `max` of the levels of its fields, the lowest for none; its parameters do not count (531-532) | `level.rs:427-454` (`fields_at_most`: each field's level a part of the sort's `max`), 156-165 (`sort_definable`); parameters are not read there | `theory-universes-parameters.lus`: `Phantom(Type)` is at the lowest level (accepted), `Holder(Type)` is not (LUS2006) |
| The types the checker writes (a binding left to inference, a parameter left out, a cell) count as the program's (532-534) | `level.rs:182-206` (`sort_written`: each level of the value at most the site the rule writes) | not probed |
| A lowest level below every level; a sort marked `lowest` is at it (536-537) | `level.rs:9-14` (no site, `Found::LOWEST`), 388-389 | `theory-universes-lowest.lus` (earlier pass) |
| A value of it that holds a type is LUS2006 (537-538) | `level.rs:12-14` (`level + 1 <= lowest`, a cycle), `fact` with `upper = None` | `theory-universes-parameters.lus` `holder_lowest`: LUS2006 |
| A constraint that goes up a level into a level at most the lowest one closes a cycle (540-541) | `levels/src/facts.rs:209-216` → `Facts::fact` (not read through) | as above |

**Verdict: whole.** Every case has code. One place refuses more than the
text, by its own comment: below a `max` that is no single level, a level
is kept at most the part of the same sort (`level.rs:20-27`, `same_sort`
at 320-334), and "where no part is such a sort the fact is refused, which
refuses more than the least levels would". The text (`theory.md:565-566`)
says a block's levels "are the least that refuse no program". No probe
reached that place: an expected `max` arises only where the expected type
is the sort of a `type`, and I did not find a program that writes one.

### `theory.md#universes/variance`

Where each site stands is one walk of the block (`levels/src/variance.rs`
`places`, 167-475); how two mentions made one compare is `relation`
(28-35), and a level read under a mention `under_mention` (47-62).

| Case of the text | Code that decides it | Probe |
|---|---|---|
| *Irrelevant*: only in a proof (571) | `variance.rs:270-290` (the application of a member that gives a proof, `ap`), 293-303 (the proof of a `cast`), 314 (`decided`), the types of hypotheses in a `match` and a `Take` (`form.hypotheses`) | not probed |
| ... in the sort, the parameters or the indices of a `type` (571-572) | `variance.rs:178-180` (a former's type), 185-210 (a constructor's parameters and its result irrelevant) | `theory-universes-parameters.lus` (`Phantom(Type)` at the lowest level) |
| ... or at an irrelevant level of another mention (572) | `variance.rs:49-50`, 57 | not probed |
| Every level of an `external` is irrelevant (572-573) | `variance.rs:178-180` (`Declaration::External`) | not probed |
| *Binder*: only in the types of the leading binders of the function a definition's body is, or of its declared type (574-575) | `variance.rs:212-240` (`Standing::Binder(member)` for each binder of the declared type and of the body) | not probed |
| Irrelevant in a call that gives every argument, invariant elsewhere (575-576) | `variance.rs:51-53` (`place.called && of == target`); `called` is set for a mention applied (`variance.rs:325-328`), not checked to be given every argument | not probed |
| The global of a `type` statement is its former applied to its parameters, whose binders are read nowhere (576-577) | no code found that reads this sentence apart; a former's type is irrelevant whole (178-180) | not probed |
| *Covariant*: only as a sort at a covariant place: the body of a definition, the type of a field, the result of a function type at such a place, a covariant level of another mention (578-580) | body: `variance.rs:236-245` (covariant, irrelevant for a lemma); field: 196-200; result: 351 (`work.push((result, standing, false))`); another mention: 59; a part that is no sort at a covariant place is invariant (`Standing::inside`, 156-162) | not probed |
| *Invariant*: anywhere else (581) | `variance.rs:38-44` (`join`), 241 (the declared type of a definition) | not probed |
| Two calls of one definition are one where their arguments are one and their levels not irrelevant are equal, binder levels aside where both are calls (583-585) | `conversion/src/convert.rs:1937-1943` (`OneKind::Calls` where both are calls); `variance.rs:28-35` (`relation`: binder unrelated for calls) | not probed |
| Those equalities join the constraints; only otherwise do they unfold (585-586) | `conversion/src/level.rs:399-425` (`mentions_one` keeps the link), the caller unfolds where it is refused (not read) | not probed |
| Two mentions of a `type`, its former or a constructor are one where their arguments and their invariant and covariant levels are one; one fits another where its covariant levels are at most the other's (586-588) | `convert.rs:3623-3643` (`rigids_one`, `OneKind::Fits` for a former where fitting); `variance.rs:32` | not probed |
| A lemma is compared by its body, though no call of it unfolds (588-589) | a lemma's body is irrelevant (`variance.rs:240-244`); no unfolding: `values/src/evaluate.rs:3175`. What "compared by its body" decides was not found | not probed |
| A function type or a tuple type stands at the `max` of its parts, the lowest for none (591-593) | `typing/src/binders.rs:457-459` (tuple type), 547-550 (function type, the result among the parts) | tests |
| A term fits where its own type is that type at levels as low or lower, a function type by its result (593-594) | `convert.rs:3033-3039` (two sorts: `levels_at_most` where fitting); `typing/src/forms.rs:987` | `theory-universes-parameters.lus` `up` |
| Conversion makes two sorts it meets one level (594-595) | `convert.rs:3036-3038` (`levels_equal` where not fitting) | not probed |
| A mark on `Type` other than `lowest` does not change its level; belonging to `c Type` is by class, not conversion (595-597) | `convert.rs:3039` (`left == right` compares the class of the two sorts); belonging: the count's `Obligation::Belongs` (LUS2019) | `theory-what-a-type-is-made-of.lus` `nest_token` (LUS2019) |
| `proposition Type` has levels as `Type` has; no sort is impredicative (597-598) | the sort's level does not read its class; a function type takes the `max` of its binders too (`binders.rs:547-550`) | not probed |
| The equality a `cast` is along, and its `ap`, add no constraint (598-600) | `variance.rs:293-313` (the proof of a cast and every part of an `ap` irrelevant) | not probed |

**Verdict: partial.** Two sentences have no code I could find: "the
global of a `type` statement is its former applied to its parameters,
whose binders are read nowhere", and what "a lemma is compared by its
body" decides. Both may be descriptions with no verdict of their own; the
text does not say what a program would show. The binder variance is made
irrelevant at any applied mention, not checked to give every argument
(`variance.rs:325-328`); a call here always gives every argument, so this
reads the same.

### `theory.md#conversion-and-equality`

The lead-in is lines 604-621.

| Case of the text | Code that decides it | Probe |
|---|---|---|
| Two terms convert when computation brings them to one form, up to the rules below (604-605) | `conversion/src/convert.rs` (the machine, module comment 1-160); evaluation `values/src/evaluate.rs` (`unfold`, 3030-3200) | tests |
| Computation unfolds a definition where its cycle is whole and no argument it goes down on waits (605-607) | `evaluate.rs:3100-3115` (`measured`: the argument a call goes down on is opened first, and the call waits with it), 3180-3190 (a definition of the block in work whose cycle is not `whole` is kept). Also kept: a call of an action (3162-3165), of a function the checker runs (3166-3171), one that may not end (3172-3174), a lemma (3175-3178) | not probed |
| ... takes a `match` on a constructor, calls a lambda, reads a field written out, reduces the externals of constants and keys on literals (607-609) | evaluation (`evaluate.rs`, not read through: the machine's eliminations) | tests |
| The names of binders, their defaults, which are implicit and whether an entry is named are not compared; a mark is part of a type (610-611) | `convert.rs:1150-1190` (two binders compared by their types and `marks_one`, `class.rs:359-380`); nothing reads a name or a default there | `theory-conversion-and-equality.lus`: `names`, `defaults` accepted; `marks` LUS2001 |
| A comparison works within the budgets of Limits (611-612) | the machine counts steps (`state_mut().step()`) | not probed |
| A term whose type does not convert with the type asked, and is not cast to it, is LUS2001 (612-614) | the rules answer `Wrong::Mismatch`; the cast is the checker's (`checker_tokens/src/checked.rs`, see `proofs.md#equal-types`, not in this reading) | tests |
| `#[unfolds_only_when_closed]` unfolds only where its arguments are closed (616-618) | `evaluate.rs:3070-3085` (opened where closed as they stand); `convert.rs:3756-3790` (`held_call`: closed once computed, `is_closed`) | `closed` accepted; `open` (`double(n)` against `n + n`) LUS2001, as written |
| ... or where conversion compares it with a value of another head (618-619) | `convert.rs:168-186` (comment), `held_step` with `anyway` (3746-3754); the caller at `convert.rs:2043` | `other_head` accepted |
| A number is no such value: a call on open arguments is an atom (619-621) | `convert.rs:3710-3730` (`held_against_number`: waits on an unknown, else an atom), `atom_keys.rs:280` | `open` |

**Verdict: whole.** A stale line: the module comment of `convert.rs`
(line 121) says "Arithmetic and the rules of computation are not here
yet", while `arithmetic.rs` and `computation.rs` are read by conversion
(see the rows below). The comment is wrong, not the code.

### `theory.md#conversion-and-equality/eta`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| `f` converts with `function (x) { f(x) }` (623) | `conversion/src/convert.rs:2246-2248`, `compare_with_function` 2352-2376 (the body at new variables against the value applied) | `theory-conversion-and-equality-eta.lus` (earlier pass) `eta` |
| A value of a tuple type, or of a `type` of one constructor and no index other than a quotient, converts with that constructor applied to its projections, where there is a field (623-626) | `convert.rs:2208-2312` (`compare_with_waiting_by_eta`: a tuple or a constructor against a value that waits, field by field, `eta_next`); `telescope.rs:73-125` (`record`: no quotient by `values_of`, no index, one constructor) | earlier probe `record` |
| A type of one constructor with no field, or a tuple type of none, has one value: `u: Unit` is `Unit.()` (626-627) | `convert.rs:2296-2299` (no field: equal); two values that wait: `unless_one_value` (4015, by the walk `OneValue`) | earlier probe `units`, `dones` |
| A function type into a type of one value has one value, by eta (628-629) | the walk of `OneValue` enters the result of a function type (`judgment.rs:870-873`), asked by `unless_one_value` | earlier probe `into_one` |
| Having one value is one property, read the same wherever it is asked (629-631) | `judgment.rs` `OneValue`, asked by conversion with no fact (`single_type` 3546-3560, `unless_one_value`), the cut and the mend (module comment of `judgment.rs`, 51-62) | not probed |

**Verdict: whole.** A second reader exists beside the property:
`telescope.rs:284-330` (`one_value`) builds the value of a type of one
value for a binder left out, and reads a record and its fields by its own
walk (`one_value_inside`, with its own cycle test by `Global`). It answers
another question (the value, not whether one exists), and returns none for
a proposition, a token or a function type, which `proofs.md#decided-holes/one-value`
says are found otherwise. The two are not shown to disagree.

### `theory.md#conversion-and-equality/propositions`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| Two proofs of one proposition convert (633-634) | `conversion/src/convert.rs:3507-3560` (`single`: a variable of a proposition by its class, what a lemma or `decided`/`ap` gives); `unless_one_value` 4015 for a proof with no bit | `theory-conversion-and-equality-propositions.lus` `two_proofs` accepted |
| Conversion skips arguments declared of a proposition (634-635) | `convert.rs:1289-1300` (`arguments_begin`), 3600-3609 (`skips`: not compared unless an unknown) | `skipped` accepted |
| ... fields and items declared of a proposition (635) | a field: compared, then equal by `single`/`unless_one_value` (not skipped); items: not found apart | `fields` accepted |
| Two `match`es on proofs of one proposition by motive and branches only (635-636) | no code apart: two such `match`es are proofs, equal by `single`/`unless_one_value` before any branch is read | not probed |
| Two closures of one body compared by their captures, skipping those whose type is a proposition (636-638) | two functions: `convert.rs:1532-1590` (`compare_functions`, the bodies at shared variables, not their captures); a `match` closure: `values/src/reads.rs` (what a term reads of its environment). A capture of a proposition is equal by `single` | not probed |
| Two `match`es of one term that do not reduce are one where they wait on the same value and read the same of their scope, a variable read only through fields compared at those fields (638-640) | `convert.rs:150-153` (comment), `values/src/reads.rs` (`TermReads`, fields read) | `one_term` accepted |
| Two `match`es of two terms that wait on one value are one where motives and branches are one under the same new variables (640-642) | `convert.rs:2820-2852` (arms under shared variables, `arms_next` 2887-2908) | not probed |
| A pair of the same two terms met again inside its own branches is not one; two functions of one shape that call themselves are not one at a variable (642-645) | `convert.rs:2854-2876` (`matches_begin`, `matches_in_work`) | `same_shape`: LUS2001, as written |

**Verdict: whole.** The text's mechanism (skip proofs among captures,
compare `match`es on proofs by motive and branches) is not written as
such; proof irrelevance at the head (`single`, `unless_one_value`) makes
the same comparisons equal before those parts are reached. Nothing found
that the text accepts and the code refuses.

### `theory.md#conversion-and-equality/lemmas`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| A function whose result type is a proposition is a lemma (647) | `rules/src/ends.rs:395-418` (`statement_closes`: a member whose type is of class `proposition` is stated `gives_proof`) | not probed |
| A call of it never unfolds: what uses it depends on its type alone (647-648) | `values/src/evaluate.rs:3175-3178` (kept); `conversion/src/convert.rs` `single` (a call of it is a proof) | not probed: a call of a lemma is a proof, and two proofs convert, so no program tells unfolding from not |

**Verdict: whole.** The class `proposition` of a function type is that of
one that does not run (`class.rs:870-890`), so a function that runs and
gives a proposition is not stated a lemma and would unfold; such a
function takes a value used once, is an action, and never reduces
(`evaluate.rs:3162-3165`). A function written in a body (a lambda) is no
member and is not stated; its calls reduce by beta, which proof
irrelevance makes invisible.

### `theory.md#conversion-and-equality/tokens`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| Two values of a declared former that has an instance of `OneValue` convert, as any type of one value (650-652) | `conversion/src/convert.rs:3546-3560` (`single_type`: a declared former by `one_value_walk`); `judgment.rs:361-376` (the walk with no fact, premises failing) | `theory-conversion-and-equality-tokens.lus` `accesses` accepted; `coins` (no instance) LUS2001 |
| Each is still used once (652) | the count (`theory.md#classes/counting`) reads the class, not conversion | tests |
| Conversion reads whether a type has one value with no fact in scope; a fact `OneValue(T)` proves a goal and never makes two values one (652-656) | `judgment.rs:365` (`JudgedFacts::Given(&[])`), 348-354 (`one_value_type`) | `by_fact` LUS2001, `goal` accepted |

**Verdict: whole.**

### `theory.md#conversion-and-equality/equality`

`conversion/src/equality.rs` `row_by_head` (318-430) gives the row by the
head of `T`; a side read as written first (`convert.rs`, module comment
161-166).

| Case of the text | Code that decides it | Probe |
|---|---|---|
| Row: a proposition → `Unit` (673) | `equality.rs:326-328` | `theory-conversion-and-equality-equality.lus` `proofs` accepted |
| Row: a function type → pointwise (674) | `equality.rs:330-341` (`Row::Pointwise`) | tests |
| Row: `proposition Type`, or a sort where `a` and `b` are propositions → `(to, back)` (675) | `equality.rs:343-347` (`both_ways`, 1249) | tests |
| Row: a declared former with a view into a number system → `Equal(v(a), v(b))` (676) | `equality.rs:1168-1247` (`row_of_view`: an `external` only, the instance the block states it read, a system `Natural` or `Integer`); fixed integers by `row_of_numbers` (1102) | tests (earlier pass read `row_of_view`) |
| Row: a tuple type → the tuple of the equalities of its fields, each under the earlier ones (677) | `equality.rs:365-372` (`fields_row`) | tests |
| Row: a `type`, both written with one constructor → its fields (678) | `equality.rs:943-950`, `fields_row` | `named` (`same.predecessor`) accepted |
| Row: a `type` of one constructor, a side not written → the same by eta, whatever indices (679) | `equality.rs:951-962` (`let [only] = constructors`, no test of indices) | not probed |
| Row: a `type`, two constructors → `Empty` (680) | `equality.rs:944-946` | `two_constructors` accepted |
| Row: a quotient, both written `.Class` → `Equivalent` (681) | `equality.rs:924-940` (`ValuesOf::ByRelation`, `classes_one` 838) | not probed |
| Row: `Type`, two function types of one kind → parameters then results; `Empty` for different counts (682) | `equality.rs:350-361` (`type_head` carries kind and count), `row_of_one_shape` 469-538 | `counts` accepted |
| Row: `Type`, two tuple types → each field type; `Empty` for different lengths (683) | same (`TypeHead::Tuple(count)`) | `lengths` accepted |
| Row: `Type`, two function types of two kinds → `Empty` (684) | same (`TypeHead::Function(kind, _)`) | `kinds` accepted |
| Row: `Type`, two different formers, or a former and a function type, neither a proposition → `Empty` (685) | `equality.rs:350-353`; `type_head` (1061-1093) is none for a proposition, which leaves the equality as written | `formers` accepted; `one_proposition` stays as written (LUS2001), as the text's last line says |
| Row: `Type`, two applications of one former → what its constructors hold (686) | `row_of_one_shape` → `row_of_one_former` (543-580) | see the next rule |
| Fields named by the field; `to` and `back` (688-691) | `fields_row`, `both_ways` | `named` |
| A field whose type mentions earlier fields is cast along `ap` of its type over them (691-693) | `equality.rs:742-766` (`give_cast`), module comment 43-47 (no cast where the two types are one as written) | not probed |
| Where a side is stuck the equality is stuck, but at a type of one constructor; where neither side is written and the type reaches itself, it stays as written (693-697) | `equality.rs:951-959` (`reaches_itself`, 1261) | not probed |
| Two function types are of one kind where conversion makes them one; where a class is not known their equality stays as written (697-699) | `equality.rs:1066-1075` (a kind that waits → none) | not probed |
| A view is injective: an `Equal` of two values with a view and one of their numbers convert (699-702) | `row_of_view` gives `Row::Type` of the numbers' equality, which conversion compares | tests |
| A `type` keeps its row by its constructors (702-706) | `row_of_view` reads only an `external` (1173-1178) | not probed |
| Floats, addresses and arrays compared as the types they stand for (706-708) | `equality.rs:405-409` (floats by their bits, `floats.rs`); addresses and arrays: not found in `row_by_head` | not probed |
| Any other two equalities are compared by their arguments (708-709) | `row_by_head` returns none (`_ => Ok(None)`) | `one_proposition` |

**Verdict: whole**, with one row the text does not have. Two function
types or two tuple types of one kind and one count whose binders hold
their values otherwise (a mark differs, both classes known) are `Empty`
(`equality.rs:354-359`, `binders_apart` 433-466, `class.rs:378-396`
`marks_apart`). The text's table gives them the tuple of the equalities
of their parameters and results, which `u64` against `u64` proves. Probe
`marks`: `Equal(function (a: u64) -> u64, function (a: ghost u64) -> u64)`
is taken as `Empty`. The code is the sound reading (a cast along such an
equality would erase a binder that runs); the text's table lacks the
row, though `theory.md:469-471` says two function types are one "mark
for mark". Addresses and arrays have no row of their own in
`row_by_head`; what "compared as the types they stand for" decides was
not found.

### `theory.md#conversion-and-equality/two-applications-of-one-type`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| For each constructor, for each field, the equality of its two types under the fields before it cast (739-740) | `conversion/src/equality.rs:543-580` (`row_of_one_former`: a `Part::Binder` for each field of each constructor), `part_past_its_binders` 598-673 | tests `equality/types_of_one_former.lus` (`same_index`, `field_back`) |
| Where the type has an index, under all the fields, the equality of the two equations of the index, each `Equal(X, x, y)` cast to `X` (741-745) | `equality.rs:566-570` (`Part::Index`), `index_equation` 787-831 (the side cast unless one shape as written) | tests (`apart`) |
| One equation for one index, their conjunction for several (744-745) | `equality.rs:827-830` (`conjunction`, 887-896) | `theory-conversion-and-equality-two-applications-of-one-type.lus`: two indices, the second equation refuted, accepted |
| The two are propositions, so their equality is `(to, back)` (745-746) | the `Equal` at a sort of two propositions (`row_by_head`, 343-347) | tests |
| For a quotient, under two values, the equality of `Equivalent(r, x, y)` and `Equivalent(r', cast(x), cast(y))` (748-751) | `equality.rs:573-575` (`Part::Related`), `classes_one` 838-885 (cast from the other quotient) | tests (`one_quotient`, `agreement`) |
| Two relations that join the same values give one type: their least equivalences are compared (752-753) | `classes_one` builds `Equivalent` (the least equivalence), not the relation | tests `equality/quotients_errors.lus` (`one_type`) |
| `Equal(IsZero(0), IsZero(1))` only where `0 == 0` gives `1 == 0`; `Equal(Quotient(r), Quotient(r'))` only where they join the same values (755-759) | as above | tests |

**Verdict: whole.**

### `theory.md#conversion-and-equality/quotients`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| `Quotient(T, Related, objective)`; `.Class(value)` makes one, held as its value with no tag (766-768) | the library's declaration; the layout (`compilation.md`, not read) | not probed |
| Two classes are equal where their values are `Equivalent(Related, u, v)` (768-769) | `equality.rs:924-940` (`ByRelation` → `classes_one`) | tests `equality/quotients.lus` |
| Its constructor that joins two steps holds a value no index fixes, so both ask `Objective(T)` (770-771) | the `proposition type` rule of rule 4 (`typing/src/proposition.rs`, not read here) | `theory-conversion-and-equality-quotients.lus` `generic`: LUS3007 |
| `.Class` is no record: no eta, path or index unification reads it (771-772) | `values_of.rs:76-84` read by eta (`telescope.rs:88`), unification (`unify.rs:245`), the row (`equality.rs:925`), the reading of numbers (`reading.rs:3155`), a path (`count/src/records.rs:54`), `typing/src/matching.rs:998,1072`, `proposition.rs:231` | tests (`field`: LUS2011; `refuted`: LUS2014) |
| Two equal classes say nothing more of their values (772-773) | the rules: as above; **decided equality reads `.Class` by its own test of the role** (`checker_search/src/equality.rs:515-519`, 2787-2793: `reader.quotient == Some(former_key)`), not by `values_of` | `decided`, `boxed`: LUS3002, as written |
| Of every other `type`, two values are one exactly where one constructor builds them of equal fields (773-775) | `values_of.rs:79-84` (`ByConstructors` for every other former) | tests |
| A rule that takes two values apart by their constructors reads first which of the two a `type` is (775-777) | `ByConstructors` has no public maker (`values_of.rs:35-40`); every reader in the rules listed above | — |
| Only a `match` reads the value, and its result is one for related values (777-779) | `typing/src/matching.rs` (LUS2002 where no proof; LUS2060 for a statement that takes a class apart) | tests |

**Verdict: whole.** A second reader of "how two values of a `type` are
one" stands in the checker: the congruence closure of decided equality
tests the quotient's role itself (`checker_search/src/equality.rs:2787`)
in place of asking `values_of`, which says of itself that the role "is
read here and nowhere else in the rules". The closure is a proposer whose
term the rules check, so a mistake there would be refused, not accepted;
the probes show the two agree.

### `theory.md#conversion-and-equality/ap`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| `ap(F, a, b, e)`, `F` a function of one binder to a sort `S`, proves `Equal(F(a), F(b))` at `S` (794-795) | `typing/src/equality.rs:171-275` (`Ap`: one binder, `ArgumentCount` otherwise; the result a sort, `is_sort`; the type `equal_at(former, sort, F(a), F(b))`) | tests `equality/equal_types.lus` (`along`) |
| The proof of a `cast` or an `ap` states its two sides in either order; no rule reads the proof (795-797) | `conversion/src/equality.rs:1508-1534` (`proves_equal`: both orders) | not probed |
| It has no level of its own and adds no constraint (797-798) | `typing/src/equality.rs:255-265` (its type is made, not typed); `proves_equal` compares under `levels_aside` (1521); `levels/src/variance.rs:303-312` (every part irrelevant) | not probed |
| Only the checker writes it, for the casts it writes (798-799) | no form of the source writes `ap` (no keyword in `syntax`); its one writer is `checker_tokens/src/proof_casts.rs:97` | — |

**Verdict: whole.**

### `theory.md#conversion-and-equality/cast-reflexivity`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| Where `A` and `B` convert, `cast(A, B, e, x)` converts with `x`, whatever `e` is (801-802) | `conversion/src/cast.rs:152-176` (`cast_alone`: `from == to`, then `converts_as_it_stands`, with no unknown solved); 261-264 (read after the rules of the heads) | tests `equality/casts.lus` (`on_reflexivity`); `theory-conversion-and-equality-indexed-types.lus` `reflexive` accepted |

**Verdict: whole.** "Convert" is read as "convert with no unknown
solved": a cast between two types that convert only once an unknown is
solved waits. The text does not say which.

### `theory.md#conversion-and-equality/indexed-types`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| A constructor whose result fixes an index holds the equality of that index; where the program builds it, `.Reflexivity`, nothing written (804-806) | the equation is the row's (`equality.rs` `index_equation`); the constructor's rule checks the index by conversion (typing, not read) | tests |
| A `cast` between two applications of such a type, on a constructor, computes where the type the constructor gives at the cast fields converts with the second type: the constructor stands there, its fields cast (806-809) | `cast.rs:206-338` (`cast_constructor`, 316-330: the index compared by `converts_as_it_stands`) | tests (`on_constructors`, no index) |
| Otherwise the cast waits, and a `match` on it waits with it (809-812) | `cast.rs:327-329` (`AtAnotherIndex`: `cast_alone` gives none, 166-168) | not probed |
| A path on it is the field cast along it (812-815) | `cast.rs:130-150` (`cast_projected`) | `theory-conversion-and-equality-indexed-types.lus` `path` accepted |
| A closed equality of two indices computes, so a closed cast does not wait (815-816) | by `converts_as_it_stands` on closed types; no code of its own | not probed |
| Such a type has no eta (816) | `telescope.rs:106-110` (`record`: a `type` with an index is none) | `no_eta` LUS2001. Through `Equal`, `equal_by_row` is accepted: the row "a `type` of one constructor, a side not written" reads it by its fields whatever its indices (679), so the text's own table proves what eta would |
| A `match` on a value of a type of one constructor that is a proof or has no field is that constructor's branch once the indices convert, whatever the value (816-818) | `conversion/src/proposition.rs:31-96` (`match_step`) | tests (`by_indices`, a proof); `no_field` (no field, not a proof) accepted |
| Comparing indices there solves no unknown (819) | `proposition.rs:86` (`converts_as_it_stands`) | not probed |

**Verdict: whole.**

### `theory.md#conversion-and-equality/arithmetic`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| Two values of one number system, `Natural`, `Integer`, `Part` or `Rational`, convert where they are one linear form (821-823) | `conversion/src/convert.rs:1059-1064`, 1090-1098 (asked before and after opening); `conversion/src/reading.rs:989-1056` (`linear_one`: both read at one sort, the sums compared first, then the polynomials); a fraction type only where the block states its one spelling (1003-1007) | earlier `theory-conversion-and-equality-arithmetic.lus`; `theory-conversion-and-equality-arithmetic-more.lus` `parts` (at `Part`, under a binder) accepted |
| The library states the sum, difference, negation and product of a system; conversion reads the sum, the difference and the negation as such (823-827) | `reading.rs` (`linear_operation`: a computed call of `Sum`, `Product`, `SignedDifference`; a declared operation of `Natural`: the difference with its proof; of `Integer`: sum, product, negation; of a fraction type: sum, product, difference, negation, half). The difference of `Integer` is no operation of its own: its definition, a sum and a negation, is opened | tests `arithmetic/linear_forms_under_a_binder.lus`, a cell for each system and each operation under a binder |
| ... and a product only where a factor is closed (827-828) | the reading at `Extent::Linear` (not read through) | `products` (`a * x` against `x * a` under a binder): LUS2001, as written; `closed_factor` accepted |
| Two values one linear form gives are equal by the laws of the system, which the role names as lemmas and the rules check (828-831) | `rules/src/known.rs` (`FractionLaw`, `stated_law`; `stated_operation`: an operation the `Natural` computes by its equations, `stated_computed`, at the binders it is computed at; the difference of `Natural` with its proof and of `Part` by their bodies under the proof read as a fact, `reading.rs`, `stated_guarded_difference`, `stated_fraction_function`) | test `arithmetic/difference_stated/` (a difference one less than `a - b` refused, LUS1015) |
| A literal is a constant; `.Zero` is 0, `.Successor(m)` `m + 1`, `.NonNegative(m)` `m`, `.Negative(p)` `-(p + 1)` (831-834) | `reading.rs:1060-1074` (`is_arithmetic`: a natural literal, a layer of `.Successor`, an integer constructor); `arithmetic.rs` (`natural_form`, `cancelled`) | earlier probe (`built`, `negative`); `successor` under a binder accepted |
| The difference of `Natural` that holds a proof of `b <= a` is exactly `a - b` (834-836) | `checker/src/definition.rs` (`state_role`: `natural_difference` is the `Difference` of the `Natural`, with three binders); `reading.rs` (`linear_operation` and `operation_call` read it by its role whatever its proof, `interpret` gives `a - b`, of closed operands what it computes to) | `difference` accepted; tests `arithmetic/difference_with_its_proof.lus` (a proof in scope, decided, a binder, a call that waits; inside a type; the truncated difference an atom, LUS2001, or what it computes to) |
| Anything else is an atom, compared by conversion (836-837) | `linear_one` returns none where each side is its one atom | tests: a product of two atoms in each system, LUS2001 |
| The rule reads no hypothesis: `Array(T, a + b)` is `Array(T, b + a)`; with `Equal(n, m)` in scope it is a cast (837-839) | `linear_one` takes no fact | earlier probe `swapped`; test `equation_in_scope` (under a binder, LUS2001) and `cast_by_equation` (outside one, a cast) |

**Verdict: whole.** Each cell of systems and operations is a statement of
`arithmetic/linear_forms_under_a_binder.lus`, under a binder.

### `proofs.md#decided-holes`

The lead-in is one sentence (31): "These hold of a hole of every kind."

| Case of the text | Code that decides it | Probe |
|---|---|---|
| The rules of the section hold of a hole of every kind (31) | one driver for every hole: `checker_search/src/deciders.rs` (module comment 1-70; a decider chosen by the role of the goal's head, then the rules of the goal, then a contradiction, then cases); the term is `decided`, checked by the rules (`typing/src/decided.rs`) | probes below (holes of arithmetic, equality, a judgment, a user former) |

**Verdict: whole.**

### `proofs.md#decided-holes/one-value`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| A binder or a hole whose type has one value that constructors build is that value: a tuple type, or a `type` of one constructor and no index other than a quotient, each field of such a value (33-36) | `checker_tokens/src/stages.rs:976-995` (the stage `OneValue`); `conversion/src/telescope.rs:294-330` (`one_value`: `record`, each field built, a record met again inside itself none) | `proofs-decided-holes-one-value.lus` `left_out` accepted |
| Such a binder is left out of a call, and such a field of a result is not given (36-37) | the stage runs where a statement ends (`stages.rs:774`); a field of a result: the same unknown left open | `left_out`, `result` accepted |
| A proposition, a token and a function type into a type of one value have one value too, which says only that two values are one: none is made from nothing (37-40) | `telescope.rs:284-293` (`one_value` gives none for them: no term builds them) | `from_nothing`: a token binder with no token in scope is LUS4018 |
| A token is found by the search, a proof decided as a goal, a function type decided under its parameters (40-43) | the stages after `OneValue` (`stages.rs:182-240`: `Token`, `Deciders`) | `left_proof`, `left_function` accepted |

**Verdict: whole.**

### `proofs.md#decided-holes/one-constructor`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| A hole whose type is a `type` of one constructor is that constructor (45) | `checker_search/src/deciders.rs:1535-1575` (`one_constructor`: a tuple type or a former of one constructor) | tests `propositions/one_constructor.lus` |
| The equations of its indices are decided (decided equality) (45-47) | `deciders.rs:1666-1700` (where the type built does not convert with the goal, the `Equal` of the two is a part, and the value is cast along it) | `proofs-decided-holes-one-constructor.lus` `by_equation` accepted, `no_equation` LUS3002 |
| Each field is a hole; a record of goals is decided field by field (47-48) | `deciders.rs:1599-1640` (`named_part` for each field, at the fields before it) | `fields` accepted |

**Verdict: whole.**

### `proofs.md#decided-holes/under-parameters`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| A hole whose type is a function type into a goal is decided under its parameters, which are hypotheses there (50-51) | `conversion/src/goals.rs:76`, 109-110 (the reader of a goal's head opens a function type, its binders new variables); `deciders.rs` module comment 10-15 and 55-58 (a part of function type is decided under its binders) | tests `propositions/under_parameters.lus` |
| A bare `_` is read as the lambda `function (h) { _ }`, of the kind of that type (51-52) | the proof of a part of function type is "the function of them over a sequence of its own steps" (`deciders.rs:55-58`); written by `writer/src/proof.rs` (not read) | tests |
| `Not(P)` is such a type (52-53) | `Not` is a definition the reader opens a step to a function type to `Empty` | tests (`flips`) |
| A lambda for a tracked function type uses each token once and a goal none: a hole of a tracked function type that takes a token is LUS4001 (53-57) | the count of the lambda the hole is (`count/src/replay.rs:1007-1009`, a tracked body counts its tokens) | tests `propositions/tracked_function_to_a_proposition.lus` (`forged`: LUS4001; `grows` accepted) |

**Verdict: whole.**

### `proofs.md#decided-holes/contradiction`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| Any contradiction in scope decides a hole of any kind (59) | `deciders.rs:1714-1742` (`refuted`), asked by the driver after the head's decider fails, and at the end of the definition (module comment 41-46) | `proofs-decided-holes-contradiction.lus` `judgment` (an `Objective` goal) accepted |
| A hypothesis that computes to `Empty` (62) | `checker_asking/src/unify.rs:1710-1719` (`never_built_here`: the facts in scope of a type never built, `Empty` among them) | `computes` (an `Equal` of two constructors) accepted |
| A value of a type no constructor of which can be built, refuted by the `match` on it or on its field of such a type, down to a type of no constructor (63-65) | `checker_search/src/equality.rs:3570-3660` (`refuted_by_scope`, `refutation`: a type met again on the way down is not refuted, as `Chain`) | `in_a_field` accepted |
| Hypotheses that decided arithmetic refutes (66) | `deciders.rs:1735` (`decided::arithmetic` at `Empty`) | `judgment` |
| Two different constructors made equal (67) | `deciders.rs:1739-1741` (`equality::closure` at `Empty`) | `computes` |
| A value made equal to a term that holds it under constructors (68) | the closure (`checker_search/src/equality.rs`, not read through) | `cycle` accepted |
| A difference whose two sides the closure makes equal (69-70) | the closure | `difference` accepted |
| The proof is a proof of `Empty` and the `match` with no branch on it (72-73) | `deciders.rs` module comment 41-46; the driver writes it at the goal | — |
| A branch whose hypotheses contradict still gives a value of its type (73-74) | `syntax.md#match`, outside this reading | not probed |

**Verdict: whole.**

### `proofs.md#decided-holes/cases`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| A goal that waits on a `match` stuck on a variable `s` of a `type` is decided by cases, one branch per constructor the unification of `match` leaves, where the goal and the hypotheses that wait on `s` reduce (76-79) | `checker_search/src/cases.rs:117-305` (`split`), `waited` 467-534 (the scrutinees of the goal and the hypotheses), `split_variable` 547 (each constructor asked of the rules' probe) | tests `propositions/cases.lus` |
| An equality is split as a refutation is: `Equal(next(next(next(c))), c)` (79-80) | the same split, the goal an `Equal` | `proofs-decided-holes-cases.lus` `three` accepted |
| A `match` stuck on a value `e` that is no variable: taken over by a new variable, each hypothesis that reads `e` read over it, each branch with `Equal(e, .C(fields))` (80-86) | `cases.rs:250-283` → `generalized` 880 | tests `equality/cases_taken_over.lus` |
| A goal is split only where the procedure did not prove it, and asked again in each branch, split again where it still waits (86-88) | the driver asks `split` only after the decider and a contradiction (`deciders.rs` module comment 41-49); each branch asked of `deciders::proved` (`cases.rs` module comment 41-50) | tests |
| A field a split gives is split again only at a type of another former than the splits it comes from (88-91) | `cases.rs:220-225` (`ancestry.contains(&former)` → skipped) | `deeper` (a goal true two levels down a `Natural`): LUS3001, as written; `written` (the inner level a `match`) accepted |
| A split of an inversion is taken whatever splits it comes from (91-92) | `cases.rs:137-170` (`Split::Inverted`, no ancestry test) | not probed |
| The branches are a budget, `splits` (92-93) | `cases.rs` module comment 76-83 (`QuestionBudget`, `Limits::splits`; LUS9002 when passed) | not probed |

**Verdict: whole.** The code also splits on the condition of a rule of
computation and on two numbers that would make two calls one, and tries
the bounds of atoms first (`by_bounds`); the text says the second under
`decided-equality/two-procedures`, and the first under Rules of
computation.

### `proofs.md#decided-holes/disjunction`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| A goal that is an erased `type` of two constructors or more, each of which holds goal forms and nothing else, is decided as their disjunction (95-97) | `checker_search/src/disjunction.rs:118-170` (`cases`: erased, two constructors or more, each field a proposition or a disjunction, **and a constructor of no field is no case**: 162-165) | `proofs-decided-holes-disjunction.lus` `no_field`: LUS2002; `other_field` accepted |
| A case whose fields the hypotheses prove is the goal (97) | `disjunction.rs:58-68` (each case alone, `fields_proved`) | `other_field` |
| Otherwise the hypotheses with every case negated are refuted together: a `match` on the decision of the first case, down to the last (97-102) | `disjunction.rs:69-99`, `chain` 244 | `negated` accepted |
| A case of one field that has a decision is taken in turn; a case with none, at most one, is the last (102-103) | `disjunction.rs:72-90` (a second case with no decision → `neither`, LUS3001) | not probed |
| `Lexicographic` and `Or` are such goals (104-105) | read by shape, not by name | tests `propositions/disjunction.lus` |

**Verdict: whole**, with two edges where the code and the text part.
A constructor of no field is not a case (`disjunction.rs:162-165`), so a
goal with such a constructor is no disjunction and its hole is LUS2002;
a case with no field holds nothing but goal forms, and the text would
take it as proved. And a field may be any proposition, not only a goal
form: the code accepts `other_field`, whose case `Sort` holds a former a
program declares, which the text's "goal forms and nothing else"
excludes. Both are readings of a sentence that does not say what a case
of no field is, nor whether "goal form" includes a goal of a rule.

### `proofs.md#decided-holes/the-term`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| In the core a decided hole is a `decided` term of its goal, which the rules check (124-125) | `typing/src/decided.rs:61-120` (the goal closed; a judgment read again with the hypotheses as facts, or the certificate checked by `work/src/certificate.rs` `refutes`; every hypothesis read, `asked.rs` `Unread`) | tests `equality/decided.lus` |
| So a wider search adds no trust (125) | the rule reads the certificate, not the search; a decided equality or a contradiction is written as terms the rules type (`writer/src/proof.rs`, not read) | — |
| Two proofs of one proposition convert: `nth(items, index, _)` twice is one value (125-127) | `typing/src/decided.rs` module comment 24-28; conversion `single` (`Head::Decided` is one, `convert.rs:3537`) | tests |

**Verdict: whole.**

### `proofs.md#decided-arithmetic/goals`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| A hole in an erased position whose expected type is a goal form is decided (135-137) | `checker_search/src/decided.rs` (the decider the driver asks where the head has no decider of its own; module comment 1-20); the goal read by the rules' reading (`conversion/src/reading.rs`, `proposition`) | tests `arithmetic/` |
| `Equal` and the two orders over `Natural`, `Integer`, `Part`, `Rational` (139-140) | `reading.rs` (`fraction_order`, 2005-2040, for `Part` and `Rational`; the integer sort otherwise) | `proofs-decided-arithmetic-goals.lus` `parts` accepted; tests |
| `Empty` (141) | `deciders.rs:1714-1742` (`refuted` asks the arithmetic at `Empty`) | tests |
| `Not(P)`: the goal is `Empty` with `P` a hypothesis (142) | the reader of a goal's head opens the function type `Not` stands for (`conversion/src/goals.rs:76`, 109) | `negation` accepted |
| The disjunctions of Decided holes (143) | `checker_search/src/disjunction.rs` | see `proofs.md#decided-holes/disjunction` |
| `Full(content)` (144) | `checker_search/src/contents.rs` (see `proofs.md#contents`) | — |
| A goal that is no goal form is computed, one call at a time, until it is one (146) | `goals.rs:63-90` (`goal_read`: a member or a value that waits is opened one step, `opened_value`) | `computed` (two definitions deep) accepted |
| `Less` and `LessOrEqual` at a number system whose instance is not filled yet are that system's order (147-148) | the roles `Less`, `LessOrEqual` (`names/src/operations.rs:115-125`); where the instance is read while it waits was not found | `generic_order` (`LessOrEqual(a = a, b = b)`, its instance left out) accepted |

**Verdict: whole.** Where the order whose instance waits is read as the
system's was not found in the code; the probe passes, likely because the
stage of instances fills the instance before the deciders run. The case
of a hole decided while the instance still waits was not built as a probe.

### `proofs.md#decided-arithmetic/terms`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| Two sorts: the integer sort (`Natural`, `Integer`) and the rational sort (`Part`, `Rational`) (150-152) | `reading.rs` (`Sort::Natural`, `Sort::Integer`, `Sort::Fraction`) | tests |
| Literals and constructors are their numbers; a term that computes to a closed number is that number, and a name a binding or a pattern made a number (154-156) | `reading.rs` (`read_number`; `closed_integer` 1241) | `proofs-decided-arithmetic-terms.lus` `bound` accepted |
| Each operation of a system is read as that operation whatever its body; the procedure reads product, quotient, remainder, minimum, maximum, truncated difference and half (157-162) | `reading.rs:964-972` (the tags of calls read as unknowns: truncated, half, quotient, remainder, exact quotient); `stated_fraction_function` 2702 (each function of a fraction type checked by its body) | tests `arithmetic/quotients.lus`, `parts.lus` |
| A product, quotient or remainder by a closed number is exact; by a term not closed, bounded under the sign of its divisor (163-166) | `reading.rs` (the reading at the procedure's extent, not read through) | tests (`by_a_term`, `by_a_term_alone`) |
| A product of two terms neither closed is a number of its own, the same in any order (167-168) | `reading.rs` and `decide/src/products.rs` | `products` (`a * b` read as `b * a`) accepted |
| A `Natural` is never below zero; a `Part` above zero, and a product of parts; a `Rational` either sign (169-171) | the reading of each sort (`fraction_parts`, the laws stated) | tests (`grows`, `product_below`) |
| A view reads a type through an instance of `View` at the former of the type, into `Natural` or `Integer`; a program declares one for a type of its own (172-176) | `checker_asking/src/views.rs` (`view_of`): a declared former applied, or one that takes no argument (`external Word: free Type`, a `type` of no parameter), whose instance the table holds | `proofs-decided-arithmetic-terms.lus`: a. `external Word: free Type`, b. `Counter = type { ... }`, c. `Box(T)` with a generic view: each accepted. Tests `arithmetic/view_of_a_former_with_no_argument.lus`, `view_of_a_type.lus` |
| An equation, a difference or a negated difference of two values of the type is read as one of their numbers; `a == b` the goal of their numbers (176-178) | `checker_search/src/decided.rs` (`through_views`, `through_goal`) | as above |
| Each atom that is the number of a value through its view is stated in its range (178-180) | `decided.rs` (`ranges`), `views.rs` (`range_of`: an atom that is an application whose last argument is the value) | a: `word_below` accepted. A number that is no application of the value, as a `match` written in the instance, was not probed |
| Any other call is read through its definition where conversion reduces it, one step at a time; stuck it is an atom whose arguments are not read (182-185) | `reading.rs` (an atom keyed by `atom_keys.rs`) | tests |
| `#[unfolds_only_when_closed]` is read as conversion reads it (185-187) | `conversion/src/atom_keys.rs:280` | tests `arithmetic/unfolds_only_when_closed.lus` |
| Two atoms of one type are one unknown when they convert, and so are two calls of one operation on arguments that convert (187-188) | `atom_keys.rs` | `products` |

**Verdict: whole.** A view is read of every type whose former has an
instance of `View` in the table, applied or taking no argument.

### `proofs.md#decided-arithmetic/hypotheses`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| Every erased variable in scope whose type has a goal form, and every such field a pattern matched with `_` or left out (192-193) | `checker_asking/src/unify.rs:1278-1345` (each local of the scope, then its fields at any depth, entered once; a join point and the opened binder of a loop's head are not), `hypotheses_in_scope` 2159-2176; whether a type is a goal form is the reading's (`conversion/src/reading.rs`, `proposition`) | `proofs-decided-arithmetic-hypotheses.lus` `left_out` accepted |
| The erased fields of a record, a tuple or a type of one constructor in scope, at any depth (194-195) | `unify.rs:1336-1345` (the work list over fields) | `deep` (two records deep) accepted |
| The equation an operator gives and the fact a statement `e;` leaves (196-197) | the statement binds the erased fields of its value in scope with no name (`syntax.md#blocks`), entered as any local | `statement` accepted |
| The facts the checker states of the tokens in scope (198-199) | `checker_search/src/token_facts.rs` (`of_atoms`), stated by `decided.rs` | tests |
| The hypotheses of each branch, `Equal(e, .C(fields))` and the index equations left open (200-201) | entered as locals of the branch's scope | tests `arithmetic/hypothesis_of_branch.lus` |
| The equations the rules of Contents give (202) | `checker_search/src/contents.rs`, `conditional.rs` (via `decided.rs`) | see `proofs.md#contents` |
| The equations decided equality shares, and the ranges of views (203-204) | `decided.rs` (`exchanged`, `ranges`, module comment 23-50) | `proofs-decided-arithmetic-terms.lus` |
| Every hypothesis in scope is read; a hole sets no bound on them (206) | `hypotheses_in_scope` takes every standing one | — |
| A hypothesis `function (g1: G1, .., gk: Gk) -> R`, each `G` and `R` an order or an `Equal` over `Natural` or `Integer` that says nothing of a parameter, holds `R` where every `G` holds (206-209) | the reading of a guarded fact (`reading.rs`, `Said::Guarded`) | `two` (two parameters) and `integers` accepted; tests (`guarded`, one parameter) |
| A function type to `Empty` is a negation (209-210) | the reading (`Said`) | `negation` accepted |
| Any other function type states nothing (210) | the reading gives `Said::Nothing` | `reads_parameter` (a result that reads its parameter): LUS3001, nothing read |
| `Not(Not(P))` is read as `P` (210-211) | the reading | `double` accepted |
| An `Equal` or a `Not(Equal)` between terms that are no numbers states nothing here (211-212) | `decided.rs` module comment 50-52 | tests |

**Verdict: whole.**

### `proofs.md#decided-arithmetic/the-facts-of-products`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| Where values found break the goal and give a product of the integer sort another value than the product of its factors, more facts are stated and the goal decided again (214-216) | `decide/src/products.rs:32-41` (`broken`: any product, of either sort) | earlier `proofs-decided-arithmetic-products.lus` |
| Each fact that names a product or a factor, a fact under a condition with its condition, times each proper divisor of the product (216-217) | `products.rs:107-131` (facts and guards that name the product or a factor, times each divisor); `divisors` 58-82, **none past 8 factors** (`DIVIDED`, 54) | not probed |
| For each `x * y`, each bound of `x` times each bound of `y`, a bound a fact of one unknown or `x >= 0` (217-219) | `products.rs:132-158` (`bounds`: `NonNegative`, and facts over one atom with no product) | earlier probe (`2 <= x`, `3 <= y` give `6 <= x * y`) |
| For two integers of either sign that a product joins, the products of their bounds (219-220) | the same: an integer is the two unknowns of its sign, "a fact over one atom, of one unknown or of the two of an integer" (module comment 15-17) | not probed |
| Each is the product of two facts at least zero; the set is read off the problem, not off the search (220-221) | `stated` (91-208) reads `problem` alone; rational factors take no divisor and no `NonNegative` (103-110) | — |

**Verdict: whole.** A bound the text does not have: a product of more than
eight factors brings no divisor fact (`DIVIDED`); past it a goal is
LUS3008 where the text would state more facts. It only refuses.

### `proofs.md#decided-arithmetic/outcomes`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| Both sorts are decidable, and the procedure is complete on both (223) | `decide/src/search.rs`, `simplex.rs`, `bounded.rs` (not read through) | see below |
| Without a product the goal holds, or the error is a counterexample (LUS3001) (224-225) | `checker_search/src/decided.rs` (module comment 15-18) | integer sort: tests; `proofs-decided-arithmetic-outcomes.lus` `integer` LUS3001 |
| A natural number for each atom of the integer sort, `m/n` in lowest terms for the rational sort (225-227) | the error's values | `integer`: the value is `-1`, not a natural number. `rational`, `part`: **LUS3008**, not LUS3001 |
| With a product, a third outcome, not decided (LUS3008), which shows the values and the product they break (227-228) | `decided.rs`; `decide/src/products.rs` | `product` LUS3008 |
| The error names each hypothesis it read, or where it comes from (229) | the error's data | the probes show "the hypotheses read are ..." |
| Atoms are opaque (229-232) | the reading | — |

**Verdict: partial.** The rational sort is not read as linear: a value of
`Part` or `Rational` is read through its top and its bottom
(`std.memory.part_top`, `part_bottom`, `std.rationals.rational_top`), so
a linear goal over it that fails is LUS3008 ("a product of numbers that
are not closed is in play"), not the counterexample LUS3001 the text
promises, and the values it shows include tops and bottoms of `0`, which
no rational has (probes `rational`, `part`: `p < q` does not give
`q < p`). A goal over them that holds is proved (`holds`). So "the
procedure is complete on both" does not hold of the outcome at the
rational sort: no failing goal there is ever LUS3001. The text's "a
natural number for each of the integer sort" is contradicted by an
`Integer` counterexample `-1`; the text is likely what is wrong there.

### `proofs.md#contents`

Read again on `rules/open-items`, sentence by sentence, each with a
program the text accepts and, where it refuses something, one it
refuses. Line numbers of `proofs.md` are those of this branch.

| Sentence | Code that decides it | Accepted | Refused |
|---|---|---|---|
| Before a goal is decided and a read checked, each cell read off a list of contents and each length of one is brought to a constructor where it can (237-239) | conversion with the rules of no condition (`conversion/src/computation.rs`); the decided procedures with the rules with a condition (`checker_search/src/conditional.rs`); `contents.rs` `length_steps` (the length of a list of type `Array(T, n)` is `n`) | `computation/computed_as_defined.lus`; `memory/full.lus` `read` | — |
| By the rules of computation the library states over lists, those with a condition among them, each condition a hole decided where the rule is read (239-242) | `conditional.rs`: a condition with a decision asked of the procedures alone, one with none of the whole driver; no instance made while a condition is asked | `memory/content_cases.lus` `split`; `computation/cells_out_of_range.lus` `read_past` | `computation/cells_out_of_range.lus` `read_in_range` (the condition refuted, LUS3002) |
| A condition neither decided nor refuted: the goal is checked under each case and holds where both hold (242-243) | `cases.rs` `split_decision`, named by `conditional.rs` (`deciders::Split::Condition`) | `memory/content_cases.lus` `split`; `computation/cells_out_of_range.lus` `either_case` | — |
| Otherwise the error shows the failing side (243-244) | `cases.rs` `split_decision`: a branch refuted at closed numbers says its own failure with the case first among its values; one refuted at atoms says the head's failure with the case among its values where the head's names none of its own (`deciders.rs`, `Refutation::names_no_values`) | — | `memory/content_cases.lus` `failing_side`; `computation/cells_out_of_range.lus` `one_case` (LUS3002, `values="length(c) <= i = holds"`) |
| A cell out of range reads `.Uninitialized` (244-245) | the rule `content_past_length_is_uninitialized` of the prelude, condition `length(c) <= i` | `computation/cells_out_of_range.lus` `read_past`, `read_at_the_length`, `read_after_a_write_past` | `read_not_known`, `read_in_range` (LUS3002) |
| A write out of range changes nothing (245) | the rule `update_past_length_keeps_it` of the prelude, condition `length(c) <= i` | `computation/cells_out_of_range.lus` `write_past`, `on_an_array` | `write_in_range` (LUS3002) |

**Verdict: whole.** Both rules are stated in the prelude after
`update_keeps_other_indices`, each proved by recursion on the list as
the rules there are, and read by the mechanism that reads every rule
with a condition. Two changes of `conditional.rs` made them affordable:
before them the prelude and the modules every run loads took 58 s to
check instead of 2 s, since each condition was asked of the whole
driver, which made the instances of every call in scope again under it,
each match asking its own conditions in turn, the calls taken in every
order (72,000 matches for one goal of `forget_at`, nine conditions
deep), and split the list a condition's `length` waits on in every
question. Now no question under a condition makes instances, and a
condition with a decision is asked of the procedures alone and split on
at the goal where they leave it open. The probe `one_side`, LUS9002 at
64 splits between the two changes, is LUS3002 again.

The failing side is named among the values of the error, which a mark
reads and `--format json` writes; the text of a message whose template
has no place for values, as that of two terms not proved equal, does not
show it. A goal of arithmetic whose branch is refuted at atoms keeps the
counterexample of its head, which another reading found, and names no
case: `level(n) == 0` over the two rules of `computation/conditional.lus`
says "where level(n) = 1", the value of the failing side, not the side.

### `proofs.md#contents/full`

| Sentence | Code that decides it | Accepted | Refused |
|---|---|---|---|
| `Full(content)` of the prelude says a content is full (248-256) | `prelude.lus` `Full` | `memory/full.lus` `by_fact` | — |
| It is a goal form, and a read asks it (258) | `deciders.rs` (`Role::Full`), the read (`memory.md#access`) | `memory/full.lus` `read`; `memory/full_where_nothing_runs.lus` `runs` | `memory/full_where_nothing_runs.lus` `not_shown_runs` (LUS4005) |
| A hole of it is the one constructor of `Full`: the content decided `.Initialized(v)`, `Filled(v)` a hole (258-260) | `contents.rs` `full` | `memory/full.lus` `by_fact`, `by_solid`, `in_hand` | `memory/full.lus` `in_hand_erased` (LUS4005) |
| A rule of the library gives `Full` of another content, as a cell below the length of filled cells (260-264) | `conditional.rs` `by_rules` | `memory/full.lus` `cell`, `cell_below_length`, `cell_of_list` | `memory/full.lus` `past_the_end` (LUS4005) |
| Where a condition splits, each side holds such a value, by the `match` of the split (264-265) | `cases.rs` `split_decision` | `memory/full.lus` `split` | — |
| A content that is the `match` of a scrutinee is full under a `match` on it again (265-266) | `cases.rs` (the split of what the goal waits on) | `memory/full.lus` `by_cases`, `read_by_cases` | `memory/full.lus` `one_case_empty` (LUS4005) |
| Any other content is not, and the read is LUS4005 (266-267) | `contents.rs` `not_full` | — | `memory/full_where_nothing_runs.lus` `not_shown_erased` |

**Verdict: whole.**

### `proofs.md#contents/filled`

| Sentence | Code that decides it | Accepted | Refused |
|---|---|---|---|
| `Filled(value)`: every cell of every array in `value`, at any depth, is full; defined over the layout (269-271) | `prelude.lus` `Filled`, `FilledRep`; `contents.rs` `filled_goal` | `memory/filled_by_field.lus` `nested` | `memory/filled_by_field.lus` `nested_not_shown` (LUS4005) |
| At a type that holds no array every value is filled; an `Array`, a field that holds one or `Unaligned` of one holds one, an address and a function type none (273-275) | `contents.rs` (`ValueWithoutArrayIsFilled`, `has_array(layout(T)) == .No` a part) | `memory/filled.lus` `an_address`, `a_function`, `unaligned_word`; `memory/full.lus` `read_option`, `read_next` | `memory/filled.lus` `unaligned_array` (LUS4005) |
| At an array, the cells read as the list is written, each `.Initialized(x)` with `x` filled; `.Uninitialized` fails (276-278) | `contents.rs` (an array: `FilledCells` of its cells), `filled_cells` | `memory/filled.lus` `replicated`; `memory/filled_by_field.lus` `written_out` | `memory/filled.lus` `empty_cell`; `memory/filled_by_field.lus` `one_cell_empty` (LUS4005) |
| A tuple or a `type` whose layout computes is read field by field, and `pack(x)` at `Unaligned(U)` at `U` (279-280) | `contents.rs` `by_fields`: the goal computed to the tuple of a link of the layout for each field with bytes, `rep` of the value to the tuple of `rep(T_i, x_i)`, each `Filled(T = T_i, x_i)` a part; the sides of a choice of a `type` of several constructors read through (`side_of_choice`); at `Unaligned(U)`, `Filled(T = U, unpack(x))` | `memory/filled_by_field.lus` `by_fact`, `by_projection`, `nested`, `tuple`, `array_of_records`, `chosen`, `packed_array`, `packed_in_a_field`, `unpacked`, `read` | `memory/filled_by_field.lus` `no_fact`, `chosen_not_shown`, `read_not_shown` (LUS4005) |
| A rule the library states gives `Filled` or `FilledCells` under a condition (281-288) | `conditional.rs` `by_rules` | `memory/filled.lus` `element`, `updated`, `taken`; `memory/full.lus` `updated` | — |
| A fact `Filled(v)`, `FilledCells(cells)` or `function (value: T) -> Filled(value)` answers; a value in hand by `held(value)` (289-292) | `contents.rs` `fact`, `Solid` as a fact over parameters, `held_value` | `memory/filled.lus` `by_fact`, `by_solid`, `in_hand` | `memory/filled.lus` `not_in_hand` (LUS4005) |
| A type whose layout is not known may hold an array, and needs such a fact (293) | `by_fields` is `NotMine` where the goal does not compute to a tuple | `memory/filled_by_field.lus` `not_known`, `not_known_in_a_record` | `memory/filled.lus` `unknown_layout`; `memory/filled_by_field.lus` `not_known_no_fact` (LUS4005) |
| `Solid(T)` is `Filled` of every value of `T`, decided where `T` holds no array (299) | `Solid` is a function type to `Filled`: decided under its binder | `memory/filled.lus` `under_binders` | `memory/filled.lus` `solid_array` (LUS4005) |
| Its binder is erased, so it holds at a `linear` type as at a `free` one (299-300) | the type of `Solid` in the prelude | `memory/filled.lus` `solid_linear` | — |
| A generic function that reads a `T` whole takes `solid: Solid(T)` (300-301) | `contents.rs` (`Solid` of the type as a fact) | `memory/filled.lus` `by_solid`; `memory/full.lus` `by_solid` | — |

**Verdict: whole.** A record is read field by field at any depth, each
field by every way the text gives for any value; the proof is the tuple
of the fields' proofs along the links of the layout, which the rules
check against the goal as it computes. A record of a type whose layout
is not known, `Wrap(T)` at a parameter `T`, does not compute, and needs
a fact of the record whole.

### `proofs.md#decided-equality`

The lead-in is lines 304-326. The closure is `decide/src/closure.rs`; its
reader and the proof are `checker_search/src/equality.rs` (module comment
1-127).

| Case of the text | Code that decides it | Probe |
|---|---|---|
| A hole `Equal(a, b)` at any type is decided by congruence closure over the `Equal` hypotheses in scope (304-305) | `checker_search/src/equality.rs:264-372` (`equal`, `closure`) over `decide/src/closure.rs` (`close` 446, `merge` 609) | tests `equality/decided.lus` |
| A lemma is no hypothesis: the closure uses what a program calls, and instantiates none (305-306) | the hypotheses are the locals in scope (`checker_asking/src/unify.rs` `hypotheses_in_scope`); a call's erased result is one (statement `e;`) | `proofs-decided-equality.lus` `no_instance` refused (LUS3001, the goal being of numbers), `called` accepted |
| Both sides and every hypothesis brought to normal form by computation, with the externals on literals and the rules of Contents; the closure does not compute; two sides that convert by `.Reflexivity` (308-312) | `equality.rs:2200-2280` (`computed`), `reduced` 846 (a call whose argument's class holds a constructor is equal to what it computes to), `reflexivity` 1656 | tests |
| Equal up to symmetry, transitivity and congruence (313-314) | `closure.rs` (`merge`, `congruent_call` 329, `explain` 937) | tests (`through`, `congruent`) |
| Congruence at each argument whose position the result's type does not mention; a proposition is skipped (315-317) | `equality.rs` module comment 13-18 (`Position::Fixed`, `Skipped`, `Compared`, `Cast`), `head_of` 2678 | `skipped` (`nth(items, i, p)`, `nth(items, j, q)`) accepted |
| Where a later parameter's type mentions a position whose arguments differ, the later argument is cast along the equation (318-321) | `equality.rs:2822-2871` (`arguments_cast`), `closure.rs:813-935` (`casts_asked`, `cast_congruence`) | tests `equality/decided_dependent.lus` |
| A field `e.f` whose type does not depend on the value is the function that takes the field; `Equal(e, (a, b))` says `Equal(e.f, a)` (322-324) | `equality.rs:2577-2663` (`field_node`, `field_head`) | `fields` accepted |
| No congruence under a call that is no term (325-326) | such a call is bound in front of its statement and is a local to the closure, never a call node: by construction | `actions` (two calls of an action at one argument): not proved equal (LUS3001) |

**Verdict: whole.**

### `proofs.md#decided-equality/two-procedures`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| Decided equality and decided arithmetic share every equality between terms they both see, to a fixpoint (328-330) | `equality.rs:1430-1522` (`exchanged`), `shared` 1627 | tests |
| A number inside a term is named first: `Equal(.Some(a), .Some(b + 1))` gives `a == b + 1` (330-332) | `shared` | `proofs-decided-equality-constructors.lus` `arithmetic` accepted |
| Two `Natural`, `Integer` or `Part` arguments are equal where the arithmetic decides it (332-333) | `decide/src/closure.rs` (`numbers_asked`: positions `Compared { number: true }`); `equality.rs` (`is_asked_of_the_arithmetic`: `Natural`, `Integer`, `Part`, `Rational`, and a type with a view) | tests `equality/shared_parts_in_constructor.lus` |
| A call of an operation of a number is one number to the closure, not opened (333-334) | module comment 26-31 | `proofs-decided-equality-two-procedures.lus` `operation` accepted |
| An equation or a difference of a type with a view is read through the view (334-335) | the arithmetic reads it (`decided.rs`, `through_views`, also of the hypotheses the pairs are asked under, `held.rs`, `given`); the closure asks the arithmetic of the numbers of two arguments of the type and makes them one by `ViewInjective` (`equality.rs`, `numbers_of_pair`, `numbers_equal`), and tells it the equation of the numbers of two values it makes one, by `ViewEqual` (`shared`, `Exchange::read_by_the_arithmetic`); a split is on the equation of the numbers (`splits_named`) | `viewed` accepted. Tests `arithmetic/view_shared_with_equality.lus` |
| The integers are not convex: the example with `g(1)`, `g(2)` (335-337) | `cases.rs` `split_decision`, named by `splits_named` (`equality.rs:1565`) | tests `equality/shared_by_cases.lus` |
| Where not proved, two numbers that would make two calls one are split on by cases (337-340) | `cases.rs:285-302` (`Split::Equality`, last) | tests |
| Within the budget of the splits this decides every goal the two theories together decide (341-342) | — | `viewed` (the view's injectivity, then congruence) accepted |

**Verdict: whole.** An argument of a type with a view is shared through
the view as an argument of a number is. A split on the numbers of two
values of a `type` with a proof field makes them one by their fields in
the branch where the numbers are equal, and the goal fails, LUS3002, in
the other (`counter_unrelated`, `tests/arithmetic/view_shared_with_equality.lus`).

### `proofs.md#decided-equality/constructors`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| These hold of every `type`, one with an index too (344-345) | the reader takes a constructor of any former (`equality.rs`, `read_head`, `Constructor { of, number, fields, taken_apart }`); a constructor of a `type` with an index has a head for each run of the indices of the type its node is read at, so the fields its result reads are compared (`head_of`), and a value of a `type` of one constructor with an index is read by its fields (`eta`) | `proofs-decided-equality-constructors.lus` `indexed`, `disjoint` (at `Vector(n)`, `Pick(n)`) accepted; tests `equality/constructors_with_an_index.lus` |
| Two values built by one constructor at one type are equal where their fields are, a proposition among them skipped; a record read by its fields; the equation of an index not read | `equality.rs`, `congruence_of_fields` (the proof is the row of their equality, as two tuples'), `eta` | tests `equality/records_with_proofs.lus`, `constructors_with_proofs.lus`, `constructors_with_an_index.lus` |
| A function call is not injective, but for the inversion (346-347) | calls are heads with no injectivity in `closure.rs` | tests `equality/decided_errors.lus` (`not_injective`) |
| Constructors are injective, except `.Class`; one side written or computing to it; of each field whose type depends on no other field, and again of a field written with a constructor (349-354) | `equality.rs:2787-2793` (`taken_apart`: not for the quotient, not for a field whose type names an earlier one); `closure.rs:571-607` (`constructors_meet`); `reduced` 846 (a side computing to it) | `computing` (`wrap(a)` against `.Some(b)`) accepted; tests |
| Constructors are disjoint (355-356) | `closure.rs` `constructors_meet` (a `Conflict`) | `disjoint` accepted |
| No value is its own part, at fields whose type reads no other field (357-361) | `closure.rs:662-739` (`cycle`); the proof `cycle_refuted` (`equality.rs:3884`) | tests (`cycle`, `cycle_of_a_call`) |
| These hold of what the closure makes equal, read again until nothing is new (362) | `closure.rs` `close` (the loop of merges) | tests |
| What the constructors say of a hypothesis is a fact of the scope, which decided arithmetic reads; a parameter of a goal of function type is read as it stands (363-365) | `exchanged`/`shared` | `arithmetic` accepted |

**Verdict: whole.**

### `proofs.md#decided-equality/differences`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| The closure reads `Not(Equal(c, d))` at a type the arithmetic does not read (378-379) | `closure.rs:382` (`difference`), `equality.rs` (the reader) | tests |
| ... and a hypothesis of a default branch, `function (fields, Equal(e, .C(fields))) -> Empty`, as `e` no value of `.C` (379-382) | `equality.rs:1829-1884` (`exclusion`), `closure.rs:389` (`excluded`), `excluded_equality` 3793 | tests `equality/default_branch.lus` |
| Of a `type` with an index the equation is of the tuples of the indices and the value (382-384) | `equality.rs:1886-1909` (`indexed_last`) | `proofs-decided-equality-differences.lus` `indexed` accepted |
| A goal `Not(Equal(a, b))` holds where, with `Equal(a, b)` added, the closure makes the two sides of such a hypothesis equal (384-386) | the driver opens `Not` (a function type to `Empty`) and the closure refutes it (`refuted` 3730) | `goal` accepted |
| The chain proves the goal at the type it is stated at; an equation at `List(Content(T))` proves nothing at `Array(T, n)` (388-391) | `equality.rs:2442-2505` (`seen_node`: a list seen as an array under a head of its own, `equal_contents_give_equal_arrays`) | tests `equality/array_contents.lus` |
| The outcome is a proof or LUS3002, with the two normal forms and the first place they differ (393-394) | `equality.rs:4152` (`differ_at`) | the probes' errors |
| Nothing about `List` is built in (394-396) | the lemmas the closure reads are found by role (`lemmas` 1007) | — |

**Verdict: whole.** A goal `Equal` at a number type that fails is
LUS3001 of the arithmetic, not LUS3002, since the arithmetic's decider
takes it first; the text does not say which of the two answers.

### `proofs.md#no-size/nosize`

The judgments are one walk (`conversion/src/judgment.rs`, `Judging`,
770-1180); at a declared former the class answers first
(`terms/src/form.rs:1024-1040`, `Judgment::at_declared`), and otherwise
the former's instance, with its premises (`conversion/src/known.rs:86-146`,
`instance_premises`).

| Case of the text | Code that decides it | Probe |
|---|---|---|
| `NoSize(T)`: the layout of `T` has no byte; read off the type by the walk (422-425) | `judgment.rs:798-808` (a type not in the program holds), 820-830 (a sort holds, a function type fails), `former` 1082-1115 (no constructor built holds, two that need a tag fail), `part` 880-888 (a field held `ghost` or `tracked` holds) | `proofs-no-size-nosize.lus` `tagged` LUS3003, `never` accepted, `held` accepted, `code` LUS3003 |
| A variable by a fact `NoSize` in scope at that part (426) | `judgment.rs:791-797` (a fact first) | tests `judgments/nosize.lus` |
| A declared former by what its declaration states (426-427) | `form.rs:1030-1032` (`proposition`, `ghost`, `tracked` hold), 1038 (else its instance) | tests |
| A type whose layout is not known: a variable of sort `Type`, `linear Type` or `free Type` needs a fact; of `tracked Type` or `ghost Type` has none (427-430) | `judgment.rs:985-990` (`waiting`: `ghost`, `tracked`, `proposition` hold by the sort) | `tracked_sort`, `ghost_sort` accepted; `free_sort` LUS3003 |
| The judgment proves what the definition states, and is trusted; failure LUS3003 with the part (440-442) | the error names the part | the probes |

**Verdict: whole.**

### `proofs.md#valid`

The lead-in is lines 484-525: the definitions of `bytes.lus` and what they
say. What decides is the library's definitions, computed over the layout
the rules give a type (`conversion/src/layout.rs`, `rep.rs`).

| Case of the text | Code that decides it | Probe |
|---|---|---|
| `Valid(T, bytes)`: `bytes`, `size(T)` contents of `Byte`, is a value of `T`; `from_bytes` asks it, an access to bytes owes it (484-503) | `library/bytes.lus:509` (`Valid`), `from_bytes`; the move of an access to bytes (`checker_tokens/src/reinterpreted.rs`, outside this reading) | tests `memory/valid.lus`, `memory/bytes.lus` |
| `whole(layout)` is `.Yes` where the bytes give all of the value: no field erased or tracked, no address of code, no type of several constructors with no tag, no array of cells of no size; at the niche shape no field held `ghost` or `tracked`; a `ghost` or `tracked` type is not whole (505-509) | `bytes.lus:401-432` (`whole`, by the layout's nodes: `.Erased` and `.Untagged` are `.No`, `.Code` is `.No`, an array of a count above zero of cells of size zero `.No`) | `proofs-valid-an-empty-cell-over-bytes.lus` (a record with a `ghost` field is not whole) |
| `long`, `filled`, `bounded`, `read`: what each says (510-522) | `bytes.lus` (`Reads` 461, `Filled`, `Bounded`) | tests |
| Every target puts the lowest byte first (522) | `bytes.lus` (`Reads`), `value_piece` 59 | — |
| Two proofs of one list of bytes hold one value (524) | the library's lemmas (`value_reads_alike_from_same_bytes`, `bytes.lus:2610`); no code of the compiler | not probed |
| A content `.Initialized(from_bytes(valid))` is full by `valid.filled` (524-525) | the field `filled` of `Valid` | not probed |

**Verdict: whole.** Every case is a definition or a lemma of `bytes.lus`,
which exists; the compiler's part is the layout, read elsewhere.

### `proofs.md#valid/the-hole`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| A hole of `Valid(T, bytes)` is filled by the checker with a term the rules check (LUS3005) (527-529) | `checker_search/src/valid.rs:77-98` (`valid`), the module comment 1-60 | tests |
| The value: `item` where the bytes are `to_bytes(item)` at its type (531) | `valid.rs:85-89` (`own_bytes`: left to the rule of a goal `valid_bytes_of_value`) | tests (`own`) |
| Otherwise each scalar from the bytes at its place: an integer from its numbers, a `Byte` the byte, an address `address_as(of, T = T)` of the address whose eight pieces are there, a type with a tag the constructor its tag names (531-535) | `valid.rs` (the walk over `LayoutNode`; `byte` 1530, `address` 1539-1586, the tag) | tests (`word`, `byte`, `narrower`, `none`) |
| No list of numbers is an address (535-536) | `valid.rs:1543-1557` (an address is read only from bytes that are `piece(of, k)`, by its role) | `proofs-valid-the-hole.lus` `from_numbers` LUS3005 |
| `whole` and `read` by computation; `long` by decided arithmetic, `filled` as a hole of `Filled`, `bounded` below (537-539) | module comment 37-45 (each field a part of the goal) | tests |
| A tag from closed numbers, or from a byte `number(n = t)` of the scope, by a `match` on `t == i` for each constructor; a tag of several bytes a byte at a time from the lowest (541-547) | module comment 24-35 (the split `Split::Equality`, the contradiction past the last digit) | tests (`tag_of_scope`, `tag_unbounded`, `tag_of_bytes`) |
| A niche is read from closed numbers only (547-548) | the niche node of the walk | `niche` (eight numbers of the scope at `Option(Pointer(u64))`) LUS3005 |
| At a function type no bytes are a value; at a type whose layout is not known only a fact answers (548-549) | the layout of a function type is `.Code`, never whole | tests (`code`, `variable`) |

**Verdict: whole.**

### `proofs.md#valid/the-bytes-of-a-value`

This reading takes in the lead-in **The bytes of an array** (567-572),
which `rules.md` has no row for.

| Case of the text | Code that decides it | Probe |
|---|---|---|
| `to_bytes(item)` places each scalar, tag and record where `Reads` reads them, `.Uninitialized` in every free byte and an empty cell, padded to `size(T)` (551-553) | `bytes.lus` (`to_bytes`) | tests (`pair`) |
| It is `#[unfolds_only_when_closed]` (554-555) | the attribute on `to_bytes`; conversion (see `theory.md#conversion-and-equality`) | — |
| `layout_apart`: at the type of `item` its bytes are read back as `item`, their length is `size(T)`, and a value in hand gives `Filled` and `Bounded` (556-559) | `bytes.lus:1272` (`layout_apart`, external), 307 (`length_of_bytes_is_size`, a lemma, not a rule) | tests (`own`) |
| At another type, read byte by byte by the layout of the type of `value`: an address its pieces, padding `.Uninitialized`, an erased or tracked field nothing, a constructor its fields, a value of a type with a tag only where it computes to a constructor (561-565) | `valid.rs` (the walk reads the bytes as written, each at its weak head) | `proofs-valid-the-bytes-of-a-value.lus` `other` (a record of two `u8` at `u16`) accepted; `half` (an erased field) and `tagged` (a variable of a tagged type) LUS3005 |
| A byte no rule reads fails the hole, and the error names it (565) | the error says "the length of the bytes is not shown to be the size of the type" and names no byte | `half`, `tagged`, `cells_erased` |
| The bytes of an array: cell by cell; of a cell not written, and past it, nothing is known: `to_bytes(cells)` with `cells: ghost Array(u8, 4)` is no `u32`; a value in hand holds no empty cell (567-572) | the walk; `held` for a value in hand | `cells_erased` LUS3005; tests (`own_array`, `own_array_erased`) |

**Verdict: whole.** The refusals agree with the text; their error says
the length is not shown (the length is asked first, `the-length` below),
not which byte no rule reads.

### `proofs.md#valid/the-bound-of-an-address`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| `Bounded` asks the bound of each address the value holds, at every `Pointer` of the type, under `Unaligned`, in a constructor a tag names and the record held (574-576) | `valid.rs` (module comment 52-56: `held_bounded` for a value in hand, otherwise the goal it computes to) | tests `memory/address_bound.lus` |
| An address in hand has it: `held_bounded` (578-579) | the same | tests (`in_hand`) |
| `address_as(of, T = T)` has it where `of` has and `size(T)` is at most `size(U)`; at a larger `T` a goal of arithmetic (581-584) | the goal `Bounded` computes to, with the bound of each value in hand read as a hypothesis | tests (`retyped`, `retyped_bounds`, `retyped_bounded`) |
| An address not in hand has both bounds as goals (585-587) | the same | tests (`stated`); `proofs-valid-the-bound-of-an-address.lus` `stated` accepted |
| Otherwise LUS3005, naming the address and its type (589) | the error | `cell` LUS3005 ("the addresses of `at_cell(at, i)`, of type `Pointer(u64)`") |
| The pieces of an erased address such as `at_cell(at, i)` owe the bound (591-592) | as above | `cell` |

**Verdict: whole.**

### `proofs.md#valid/kept`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| `Kept(T, bytes, part)`: at part 1 the bytes may hold more; below it they are the bytes of the value exactly (594-606) | `bytes.lus` (`Kept`); `valid.rs` module comment 47-50 | tests (`exact`, `padded`, `shared_word`) |
| A hole is filled as one of `Valid`: `.Alone` where the part is `1` by conversion (a variable part is below 1), `.Exact` otherwise, `same` where the bytes are those `Valid` reads and every free byte is `.Uninitialized` (608-611) | the same | `proofs-valid-kept.lus` `variable` (a variable part with `p == 1` in scope: `.Exact`) accepted; `alone` (part 1, bytes that hold more) accepted |
| Past a stretch whose count is no number, `same` holds only where the type leaves no byte free (611-612) | not found apart | not probed |

**Verdict: whole.**

### `proofs.md#valid/an-empty-cell-over-bytes`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| `as_uninitialized` owes `Equal(whole(layout(T)), .Yes)` and no `Valid` (614-615) | `bytes.lus:2006` (`as_uninitialized`), the move written by the search for tokens | tests (`emptied`) |
| At `(a: Atom, y: u8)` with `Atom` of class `ghost` the layout is not whole, and the one byte stays an empty `u8` (LUS3002) (615-617) | `whole` (`.Erased` is `.No`) | `proofs-valid-an-empty-cell-over-bytes.lus`: LUS3002, as written |

**Verdict: whole.**

### `proofs.md#valid/the-number-of-a-piece`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| For `k` below 8, the number of `piece(of, k)` is the `k`-th byte of the address's number, by the law `value_piece` (619-621) | `bytes.lus:59` (`value_piece`, external); the compiler reads `piece` only to put an address back together (`valid.rs:1539-1586`, by its role) | tests (`copied`) |
| `freeze_bytes` leaves that number where it was given a piece (`frozen_keeps_piece`) (622) | `bytes.lus:2363` | not probed |
| The equation exposes nothing (623) | no verdict | — |

**Verdict: whole.** Both cases are laws of the library, which exist.

### `proofs.md#valid/plain`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| `Plain(T)` holds where `T` asks no more of each byte than to be a number or free; a judgment read off the type (625-637) | `Judging` with `Judgment::Plain` | tests `judgments/plain.lus` |
| A declared former answers by its instance: the integer types and `Byte`; `Unaligned` of a plain type; an array of one whose cells have a byte; a `Pointer` is not (637-640) | `form.rs:1027-1029` (`ghost`, `tracked`, `proposition` fail), 1038 (else the instance); `bytes.lus:2399-2420`, 2959 (`array_of_plain_is_plain`, premise `0 < size(T)`), 3014 (`plain_of_unaligned`) | `proofs-valid-plain.lus` `unaligned` accepted; `no_byte_cells` (`Array(Tok, 3)`, `Tok` of no size): **LUS3001**, not LUS3005 |
| Tuples and records of plain types; a `type` whose indices leave one constructor that can be built, of plain fields (640-642) | `judgment.rs` `constructors_read` (the one `alone` leaves), `former` (none fails) | `indexed` (`Sized(0)`) accepted |
| A type with a tag, of no value, a function type, an erased or tracked field, a type whose layout is not known are not (LUS3005) (642-644) | `judgment.rs:798-808`, 820-830, `former`, `part` | `no_value`, `erased_field`, `code` LUS3005; tests (`tagged`) |
| A type variable takes it as a premise; `device.read` asks it (644-645) | `waiting`: `Plain` holds by no sort, a fact | tests (`premise`) |

**Verdict: whole.** One verdict differs in its code: where an instance's
premise that is no judgment fails (`0 < size(T)` of the instance at
`Array`), the error is that of the arithmetic hole (LUS3001, "`Empty` ...
does not follow ... where any values"), not the judgment's LUS3005 the
text gives. The text says which code; the code answers another.

### `proofs.md#valid/the-length`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| The hole owes `Equal(length(bytes), size(T))` first, by decided arithmetic, the length read by the rules of Contents (LUS3005, with the counterexample) (647-650) | `valid.rs` (`long` is a field proved as a part, module comment 37-41; `contents.rs` `length_steps`) | `proofs-valid-the-length.lus` `short` (three bytes at `u32`): LUS3005, but the error is "the bytes are not read as a value of this type", with no counterexample |
| A type no bytes are a value of, or whose layout is not known, fails before (650-651) | the walk over the layout | tests (`code`, `variable`) |
| The bytes are read as a written list; before the first stretch whose count is no number at their place; past it nothing, except a stretch `contents(numbers(values))` that ends the list (653-658) | module comment 17-22 | `before` (a byte before the stretch) accepted; `after` (a byte after it) LUS3005; tests (`numbered`, `raw`) |

**Verdict: whole.** The order differs from the text: the code reads the
value off the bytes first and proves `long` as a field after, so a list
too short is refused as "not read", without the counterexample the text
promises.

### `proofs.md#depth`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| `depth(P)` is the largest bound of a `Mask` that `P` reaches, `0` where none (666-667) | `judgment.rs:378-...` (`reach_of`), `bounds` of the walk | tests `judgments/depth.lus` |
| A declared former reaches the level its `#[depth(binder)]` names, a `Natural` or a `Bound`, and what the arguments the walk enters reach, but one of class `ghost` (672-679) | `judgment.rs:1123-1170` (`reach_of_declared`: `depth_binder` 1198-1225; a former of class `ghost` or `proposition` enters nothing); `enters` 857-864 (all but `unused`) | tests (`masked`, `traded`, `invariant`, `fact`, `leased`, `ticket`) |
| `trade.make` owes that the kept part reaches no more (678-679) | the library's type of `make` (`trade.lus`) | not probed |
| A `Mask` whose bound does not reduce to `.At(b)` reaches `depth` of itself, an atom; a bound that names a binder inside the type is never below a level (680-681) | `judgment.rs:1162-1166` (`Bound::Part` of the whole), `reach_of` 386 (none where a bound names a binder inside) | `proofs-depth.lus` `atom` (a fact on the atom) accepted; tests (`inner`) |
| A function type that runs reaches nothing; an erased or tracked one reaches its binders and result (682-683) | `judgment.rs:811-819` | tests |
| A proposition reaches nothing (684) | `judgment.rs:1110` (`former`: a `proposition` `type` holds); `form.rs:1026` | `of_a_proposition` accepted |
| A call of a definition that does not reduce is an atom (685) | `judgment.rs:997-1002` (`waiting`: `Bound::Part`) | tests (`open`); a definition whose body is a `match` that waits is read by its branches (`stuck`, accepted) |
| In a goal, `depth(P)` is the largest of the bounds, nested maxima, `0` for none; the checker of the certificate computes the bounds again (687-690) | `checker_search/src/judgment.rs` (`depth_bounds`), the rules' reading of a `depth` (`reading.rs`) | tests |
| A part nothing computes is one more bound unless a fact bounds it: `depth(P) <= depth(Q)`, `depth(P) < depth(Q) + 1`, or a function type that ends in one (695-699) | `checker_search/src/judgment.rs` (the facts of `depth` in scope) | `plus_one` (the form `< depth(Q) + 1`) accepted; tests (`<=`, a function type) |
| Failure is LUS3006, with the `Mask` reached and where (703-704) | `decided.rs` module comment 19-20 | tests `judgments/depth_errors.lus` |

**Verdict: whole.**

### `proofs.md#splits`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| `Splits(T)`: every token a content of `T` holds has a part; a judgment read off `T` (712-717) | `Judging` with `Judgment::Splits` (`enters`: `contained` parts) | tests `judgments/splits.lus` |
| A declared former of class `tracked` splits where it has an instance of `Fractional`, **and the arguments the walk enters split** (719-722) | `form.rs:1038` (`Instance(Splits)`); `known.rs:111-121` (the instance of `Splits` is that of `Fractional`, the part binder skipped); the arguments are **not** walked: only the instance's premises are read (`judgment.rs:1018-1047`, `declared`), as `theory.md` says ("the instance stands in the place of the walk into the arguments") | `proofs-splits.lus` `wrapped`: a `tracked` former `contained` in its argument, with an instance of `Fractional` of no premise, at a `Prophecy`: accepted. `proofs.md` reads it LUS4019 |
| A declared former of class `free` or `linear` splits where its arguments split; one of class `ghost` holds no token and splits (723-726) | `form.rs:1031` (`ghost` holds), 1033-1036 (`free`, `linear`: `Arguments`) | tests (`array`) |
| A function type splits (727) | `judgment.rs:835` (a sort, a function type, a row hold) | tests |
| A variable of sort `free Type` or `ghost Type`, or an application of a variable whose type ends in one, splits; else a fact (728-730) | `judgment.rs:982-984` (`free`, `ghost`, `proposition` by the sort) | `applied` accepted; tests |
| Failure is LUS4019, naming the token (732-733) | `checker_search/src/judgment.rs` (the error table) | tests `judgments/splits_errors.lus` |

**Verdict: whole**, and the text contradicts itself. `proofs.md:719-722`
asks both an instance of `Fractional` and the arguments to split;
`theory.md:409-418` says the instance stands in the place of the walk
into the arguments. The code does the second: an `Access` splits where
its cell's type does only because its instance takes a premise
`Splits(T)` (`memory.lus:1874`).

### `proofs.md#objective`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| `Objective(P)`: holds where every part is objective, erased fields included (741-748) | `Judging` with `Judgment::Objective`; `part` (880-888) does not skip an erased field | tests `judgments/objective.lus` (`tuple`) |
| A type of sort `proposition` is objective, with no look inside (750-751) | `judgment.rs:1110` (`former`), 839-847 (a `match` that waits on a proposition), 978-981 (`waiting` by the sort) | tests (`a_proposition`) |
| A declared former of class `free` or `linear` is objective where its arguments are; one of class `ghost` or `tracked` where it has an instance and the premises hold (752-756) | `form.rs:1033-1038` | tests (`stamped`, `array`) |
| A sort is, and a function type is; what an index names does not count (757-758) | `judgment.rs:835` (a sort, a function type, a row hold); indices are no parts of the walk | tests (`a_sort`, `function_type`) |
| On a type variable of any sort, an application of a variable or a projection, and a stuck call, a fact answers; an erased field of a record in scope is one (759-764) | `judgment.rs:791-797` (`fact_answering`), the facts the hypotheses of the hole (`decided.rs`) | tests `judgments/objective_in_a_field.lus` |
| A type not objective is made so under `At(Q, v)`; failure LUS3007 names the token (766-769) | `atomic.lus` instance of `At`; the error | tests |

**Verdict: whole.**

### `proofs.md#capturable`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| `Capturable(P)` is decided as `Objective` is, except that a declared former of class `tracked` counts as objective (777-780) | `form.rs:1032` (`Capturable` at `tracked` holds), 1037 (`Capturable` otherwise reads the instance of `Objective`) | tests (`token`) |
| A fact of one thread, `In`, still does not (780-781) | `In` is declared `ghost` (`atomic.lus:178`) and has no instance of `Objective` | `proofs-capturable.lus` `fact_of_thread` LUS3007 |
| A fact `Capturable` or `Objective` in scope answers for a part not decided (781-782) | `form.rs:1007-1009` (`answered_by`) | `by_fact` accepted; tests (`answered`) |

**Verdict: whole.**

### `proofs.md#onevalue`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| A type of sort `proposition` has one value (795) | `judgment.rs:1110` (`former`), `waiting` by the sort (978-981) | `proofs-onevalue.lus` `by_sort` accepted |
| A tuple type and a `type` of one constructor and no index other than a quotient have one where each field has, erased ones included; a `type` met again has none; any other `type` has not (796-799) | `judgment.rs:1112` (`record` none → fails), `cycle` 946-948, `part` (erased fields read) | `indexed` (`IsZero(0)`, an index) LUS3004; `erased` accepted; `theory-what-a-type-is-made-of.lus` `loop_one` LUS3004 |
| A function type has one where its result has; a sort has not (800) | `judgment.rs:830-832`, `enters` 870-873 (`Positive`) | earlier `theory-conversion-and-equality-eta.lus` `into_one` |
| A declared former of class `proposition` has one; any other where it has an instance of `OneValue` with its premises (801-804) | `form.rs:1030`, 1038 | `at` (`At(Unit, v)`) LUS3004; `theory-conversion-and-equality-tokens.lus` `accesses` |
| A variable, an application, a projection, a stuck call: one where its sort is `proposition`, else a fact (805-807) | `judgment.rs:966-1005` (`waiting`) | `by_sort` |
| A hole reads the facts; conversion and the mend read none (809-811) | `judgment.rs:361-376` (`one_value_walk`, no fact) | `theory-conversion-and-equality-tokens.lus` `by_fact`, `goal` |
| Failure LUS3004 with the part (812) | the error | the probes |

**Verdict: whole.**

### `proofs.md#the-classical-module`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| `classical.lus` adds choice and excluded middle; no other file of the library imports it (816-818) | `library/classical.lus`; no other file names it (`grep`) | — |
| `Nonempty(T)` holds a value of `T`, so `T` is objective (rule 4) (830-832) | `classical.lus:16` (`objective: Objective(T) = _`), the rule of a `proposition type` | not probed |
| `choice` is the one `external` of the module; its `nonempty` is a proof, so two calls at one `T` are one value (833-835) | conversion skips a proof argument (`convert.rs` `skips`) | `proofs-the-classical-module.lus` `one_value` accepted |
| `choice` is erased; a `match` on it in code that runs is LUS4003; stuck under `constant` (LUS2029) (836-838) | `count/src/replay/runs.rs` (LUS4003); `constant` (LUS2029) | `runs` LUS4003; `stuck` LUS2029 (the message says it is stuck "at `_`") |
| `excluded_middle` is proved from `choice` alone; it gives a proof and decides no data (839-840) | `classical.lus:49`; rule 4 | `decides`: LUS2045 |

**Verdict: whole.**

### `concurrency.md#invariants`

The lead-in is lines 9-12.

| Case of the text | Code that decides it | Probe |
|---|---|---|
| The content `P` of `Invariant(name, P, kind, level)` is of sort `lowest tracked Type`, so a content that holds a type at any depth is refused (9-11) | `library/invariant.lus:53` (the binder `P: lowest tracked Type`); the levels (`theory.md#universes`, `conversion/src/level.rs`) | tests `levels/lowest.lus` (`content`, `content_deep`); `concurrency-invariants.lus` (a content that holds a `Type`, given to `create` whose `P` is a function to `tracked Type`): LUS2006 at the type of the result |
| What `create` owes of the level, `depth(P(name)) < level`, is decided by Depth (11-12) | `invariant.lus:213` (`deep: ... depth(P(name)) < level = _`), decided as `proofs.md#depth` | tests `concurrency/invariant_contents.lus` (`deep`: LUS3006) |

**Verdict: whole.**

### `concurrency.md#invariants/an-atomic-invariant`

`count/src/replay/region.rs` (the module comment 1-43 and the analysis
124-300) is the one reader.

| Case of the text | Code that decides it | Probe |
|---|---|---|
| While the `Opened` of an `.Atomic`, a `.Sequential` or a kind not known is held (14-15) | `region.rs:127-155` (`bound`: the kind read by the number of its constructor, `Some((1, _))` `.Local`, `Some((2, fields))` `.Sequential`, anything else `.Atomic`, 145-148) | tests |
| ... nothing runs but one atomic instruction (15-16) | `region.rs:194-246` (`called`: `Instruction::Atomic` or `Sequential` spends the one instruction); which calls are instructions: the roles `Load`, `Store`, `CompareExchange`, `ReadModifyWrite`, `Fence`, `RiseLoad`, `RiseStore` and the sequential four (`checker/src/definition.rs:1487-1499`) | tests `concurrency/atomic_region.lus` |
| ... the resolution of a prophecy (16), not counted | `region.rs` `called` (`Instruction::Resolution` costs nothing); the role `resolve` (`prophecy.lus`, `checker/src/definition.rs` `Role::Resolve`) | `resolved` accepted; tests `concurrency/region_resolution.lus` (two in one region, with a value its instruction gave, alone, under `.Atomic` and `.Sequential`) |
| ... what is no instruction: calls of tracked and erased functions, constructors, statements on erased or tracked values, a binding with a pattern one constructor fits, a list literal, the address of a local or of a field (16-20) | `region.rs:200-206` (only an `Event::Call` with `runs: true` is asked) | `list` (a list literal) accepted; tests `concurrency/region_steps.lus` (a pattern) |
| A step that touches no memory and no token: a machine operation on values, a call of a declared function written `#[operation_on_values]`, `old + 1`, and a `match` on a value in the program (21-26) | `region.rs` `called` (`Instructed::OnValues` costs nothing); `typing/src/known.rs` `instruction` reads `on_values` of the callee's `Declaration::External`; the attribute stands where `operation_on_values_fits` (`rules/src/declaring.rs`: a function that runs, no value used once taken or given) holds, else LUS1015 (`checker_state/src/attributes.rs` `placed`), and `declare_external` asks it again | `operations` accepted; tests `concurrency/region_operations.lus` (each kind, `.Atomic` and `.Sequential`), `concurrency/operation_on_values/` (LUS1015 at a token taken, a token given, a tracked function, outside `std`) |
| Any other call that runs, a loop, a read or a write of a cell, the frame of a local cell are LUS4024, naming the statement and where the `Opened` was given; a function of the program is such a call whatever its body (26-31) | `region.rs` `called` (`StepWhereOpened` with the place `given_at`) | tests (`read_inside`, `loop_inside`; `concurrency/region_refusals.lus`: a second load, a function of values, a device read, a frame, a write, under `.Atomic`; a read, a call that takes an access, a loop, under `.Sequential`) |
| The rule holds from the call that gives the `Opened` to the call that takes it, at each statement (26-27) | `region.rs:127-155` (held from its binder), 157-192 (`used`: no longer held) | tests |
| One count covers every `Opened` held, nested ones included (29-30) | `region.rs:68-73` (`State::spent`, one for all held) | not probed |
| Only tracked functions pass one on: a call that runs and takes or gives one, and the declaration of such a function, are LUS4024 (30-31) | `region.rs:176-190` (a use given to a binder of a function that runs); `typing/src/declarations.rs` (`Obligation::NoOpened`) | tests (`passes`); `takes` (a declared function that runs and takes an `Opened`): LUS4024 |

**Verdict: whole** for the steps admitted. A machine operation on values
is a declaration written `#[operation_on_values]` (`syntax.md`,
Attributes), which the rules accept only on a function that runs and takes
and gives no value used once; the region reads it from the declaration,
and no list of roles names the operations. The resolution of a prophecy is
the role `resolve`, admitted and not counted. `maximum` of two words is
`fixed_integer_maximum`, so it is admitted; a function of the program is
a call that runs, as the text says.

The kind of an invariant is read by the number of its constructor
(`region.rs:145-146`: `Some((1, _))`, `Some((2, fields))`), and the cells
of a `.Sequential` by `List`'s constructor `1` and two fields
(`region.rs:337-350`, `among`), bare numbers past the table of
`luminus_values/src/enumerations.rs`, which has `ListForm` and nothing for
`Kind`. A library that reordered `Kind` would change what is admitted.

### `concurrency.md#invariants/a-sequential-invariant`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| While the `Opened` of a `.Sequential(cells)` invariant is held, its one instruction is a sequential load, store, compare and exchange, or read, modify and write (33-35) | `region.rs:219-221` (`Instruction::Sequential { at }`); the four roles (`definition.rs:1494-1499`) | tests `concurrency/sequential_region.lus` (`load_inside`; `load_atomic` LUS4029) |
| ... at an `at` that is one of `cells` by reduction, and of each such `Opened` held (35-36) | `region.rs:226-244` (each held `.Sequential` asks `among`, conversion as it stands, 337-350) | `concurrency-invariants-a-sequential-invariant.lus` (an address equal to the cell by a hypothesis only): LUS4029, as "by reduction" says; tests (`load_elsewhere`) |
| Any other instruction on memory there is LUS4029 (36-37) | `region.rs:240` (`InstructionNotAdmitted`) | tests |
| The kind and the place are asked of the one instruction the count admits: a second instruction is LUS4024 (37-39) | `region.rs:222-226` (the count first, then the cells) | tests (`load_twice`) |
| A kind not written `.Sequential(cells)` follows `.Atomic` (39-40) | `region.rs:147-148` | not probed |
| The `Opened` of a `.Local` invariant asks nothing of what runs (40-41) | `region.rs:145` | tests (`local`) |

**Verdict: whole.** The same reading of `Kind` and `List` by bare
numbers as above.

### `concurrency.md#waits/obligations`

Every case is a declaration of `library/threads.lus`; the compiler reads
`Obligations` and `Signal` as roles (`names/src/role_table.rs`) only for
what `unbounded` asks (`typing/src/join.rs`, outside this reading).

| Case of the text | Code that decides it | Probe |
|---|---|---|
| Each thread holds one token `Obligations(thread, owed)`, `owed` the finite list of the signals it has to set (79-80) | `threads.lus:48`; `main` holds one from its first statement (`library.md`) | tests `concurrency/waits.lus` |
| It is of its thread (80-81) | `Obligations` is `tracked` with no instance of `NoMask` (`judgment.rs`, `form.rs:1038`) | `concurrency-waits-obligations.lus` `Kept` (a field that holds one): LUS4025 |
| `spawn` alone splits it: the child gets `.Prepend(end, given)` and gives back `[end]` (83-85) | `threads.lus:111-133` (the type of `spawn`); no instance of `Fractional`, so no move of the search splits it | not probed beyond the type |
| `make_signal(level)` adds a signal to `owed`; `set_signal` removes one (86) | `threads.lus:60-67` | `made_and_set` accepted; `not_set` (a signal made and not set): LUS2001 at the result |

**Verdict: whole.**

### `concurrency.md#waits/levels`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| A signal has a level; a level is a pair of naturals in lexicographic order, well founded, with no largest (88-89) | `threads.lus:32-35` (`Level`, `LevelBelow` as an `Or` of two goal forms), decided as a disjunction (`proofs.md#decided-holes/disjunction`) | `concurrency-waits-levels.lus` `first`, `second` accepted; `equal` LUS3001 |

**Verdict: whole.**

### `concurrency.md#waits/a-wait`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| A thread waits on another agent only on a signal whose level is below every level it owes: `Below(level, owed)`, a hole of decided arithmetic (91-93) | `threads.lus:52-57` (`Below`), a binder of `join` (`threads.lus:147`, `below: Below(level_of(thread), owed) = _`) | `concurrency-waits-a-wait.lus` `free_to_wait` (owing nothing) accepted; `owing` (owing a signal at `(0, 0)`) LUS3001 |
| A lock, a `join`, a bell and a loop that spins are waits (93-94) | `join`: as above. A lock: `mutex.lus` writes its loop `unbounded`, and a loop that spins has no code (`rules.md`, `concurrency.md#waits/a-turn-that-waits`, absent) | not probed |

**Verdict: partial.** A `join` asks `Below`; a lock and a loop that spins
are not waits the checker proves: they rest on the turn that waits,
which has no code (already in `rules.md` as absent). A bell was not
found in the library.

### `concurrency.md#atomics/facts-of-a-thread`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| A view is a set of writes; what a thread has seen only grows; a token that is not objective is true of what its thread has seen (121-123) | the model and the library (`atomic.lus`); no verdict of its own | — |
| `In`, `Acquires` and `Releases` are facts of a thread (123-124) | `atomic.lus:178-180` (each `ghost Type`, with no instance of `Objective`) | `concurrency-atomics-facts-of-a-thread.lus` `not_objective` (`Acquires`): LUS3007 |
| Each fact of a thread is monotone in its views, and none is a proposition (124-126) | rule 4 (`typing/src/proposition.rs`, LUS2047: a field of a proposition that is not objective) | `Holds` (a `proposition type` with a field `In(v)`): LUS2047 |
| That a fact of a thread an `external` adds is monotone is an assumption of the library, proved in `model/` (126-128) | `model/` (not read) | — |

**Verdict: whole.**

### `concurrency.md#atomics/orders`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| An instruction takes its memory order as a key, and a proposition of `atomic.lus` that the key admits that order, computed on the key (130-132) | `atomic.lus:70-89` (`LoadOrder`, `StoreOrder`), the binder `admitted: LoadOrder(order) = _` of `load` (774-778) | tests (the library's own uses) |
| A call at an order its instruction does not admit fails that hole: the proposition computes to `Empty`, a goal of decided arithmetic, LUS3001 (133-136) | the goal `Empty` (`deciders.rs` `refuted`) | `concurrency-atomics-orders.lus` `admitted` accepted, `refused` LUS3001; `passed` (a key passed on, with the fact) accepted |
| Which orders each instruction admits is in `atomic.lus` (136-137) | `atomic.lus` | — |

**Verdict: whole.**

