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

(Written when the reading ends.)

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
| A property: whether it has one value, `OneValue`, or none (rule 5) (355-356) | one value: the judgment `OneValue` of `Judging` (`conversion/src/judgment.rs:770-958`); none: `conversion/src/built.rs:52` (`CanBeBuilt`) | `theory-what-a-type-is-made-of.lus` `loop_one` |
| A property: whether a former is positive in an argument (357-358) | **not a property of the walk**: `rules/src/positive.rs` is its own reader, which says so at its head (lines 1-12: "this is no property of that walk: it reads a type as written, forced and not at its weak head") | not probed |
| The judgments Depth, `Splits`, `Objective`, `Capturable`, No size, `Plain`, `NoMask` (359-364) | `judgment.rs:770-958` (`Judging`, one `Property` for all, `enters` per judgment at 852-869) | tests `judgments/` |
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
| A variable, an application of a variable, a projection and a call that does not reduce are answered by a fact in scope at that part, or by the sort that ends their declared type (374-376) | `walk.rs:392` (`Shape::Waiting`); class: `class.rs:916` (`selected_class`); judgments: `judgment.rs:791-797` (a fact first), `waiting` 960-1010 (the sort) | `theory-what-a-type-is-made-of.lus` `by_sort` accepted, `no_fact` LUS3007, `applied` (a fact over parameters) accepted |
| A sort or a proposition is answered by the property itself (376-377) | class: `class.rs:866` (sort → `GHOST`); judgments: `judgment.rs:830-834` (a sort holds, fails for `OneValue`, `NoSize` holds and `Plain` fails); a proposition: `judgment.rs:835-843` (`waiting_proposition`) and the former leaf `former` (not read) | tests |
| A declared former is answered by what its declaration states (377-378) | class: `class.rs:897-912` (`stated_class`); judgments: `judgment.rs:827` (`declared`, not read through: see `proofs.md#objective` and the judgments below) | tests |

**Verdict: whole.**

### `theory.md#what-a-type-is-made-of/cycles`

| Case of the text | Code that decides it | Probe |
|---|---|---|
| A `type` met again at the same parameters counts once (379) | `walk.rs:675-688` (`walk_former` finds it on the stack), `walked_again` 916-984 (`differ.is_empty()`) | tests |
| At other parameters it counts once where each argument that differs is a type with the same answer of the property (379-383) | `walk.rs:968-982` (`final_answer` of each pair, `by_answer`), `final_answer` 1068-1092 | `theory-what-a-type-is-made-of.lus`: `Nest(u64)` holding `Nest((first: u64, second: u64))` is `free` (`nest_free` accepted, `nest_token` LUS2019) and objective |
| A mention made of the arguments above it is read again (383-384) | `walk.rs:962-967` (`occurs_within` → read again) | not probed |
| A reach of Depth is read again (384) | `judgment.rs:948-951` (`by_answer` is false for `Depth`) | tests `judgments/depth.lus` (`Tagged`) |
| Within the budgets of Limits (385) | `walk.rs:633` (`nested`, the bound of the stack) | not probed |
| A cycle reads as the least answer for the class (385-386) | `class.rs:844-846` (`assumed` is `GHOST`) | tests (`Natural` is `ghost`) |
| ... and as the greatest for the judgments (386) | `judgment.rs:777-779` (`assumed` is `None`, holds), `cycle` 942-944 (but `OneValue` fails at a cycle, as `proofs.md#onevalue` says) | `loop_objective` accepted, `loop_one` LUS3004 |

**Verdict: whole.** The walk also checks, at other parameters, that a
variable renamed alike is the same mention (`renamed_alike`, 986-1062),
which the text states only under Depth (`proofs.md`).

