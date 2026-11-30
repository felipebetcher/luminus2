# What the count takes on its driver's word

The count is a log the rules write as the checker drives them, and one
replay of it (`luminus_count/src/log.rs`, `replay.rs`). No second pass
reads the finished term. So what the replay does not check for itself,
the count believes because the driver did it right. This file lists
every way the checker can reach the count, the obligation each puts on
the driver, and what happened when the obligation was broken on
purpose.

## How it was done

Each breach was planted in the checker with the smallest edit, on
`refactor/no-second-pass` at `1bba9230f`, then built in the one profile
(debug assertions on). The programs that reach the path were checked
with `luminus check --root std=library`, and the codes and lines
compared with the same programs on the clean tree (596 programs of
`tests/` were checked once clean as the baseline; each planting ran the
folders that reach it, 30 to 176 programs). Where a planting accepted a
program the text refuses, the smallest such program was written; each
is below, and each is refused on the clean tree. Each planting was
taken back with `git checkout` before the next. The eight programs
were checked again on the tip after merging `origin/rules/open-items`
(`4b34a759f`): each is told what it was told on `1bba9230f`.

The outcomes:

- **compile**: a type refuses the edit;
- **lint**: the structure test or `clippy -D warnings` refuses it;
- **every build**: the rules or the replay refuse it in every build
  (a `Wrong`, said as LUS9003 or LUS7001, or an `assert!`), so the
  mistake is a fault of the compiler and never an acceptance;
- **debug**: only a `debug_assert!` or a test sees it;
- **nothing**: nothing names the mistake. Then one of: *accepted* (a
  program the text refuses passes), *told otherwise* (the program is
  refused with another error, or a valid one is refused), *no change*
  (every program reached is told what it was told), *not reached* (no
  program found reaches the edited path with a value that matters).

No planting failed the structure test or `clippy`. The eight plantings
of the **nothing** rows that change an answer, applied together, pass
`cargo test -p luminus_cli --test structure` (18 tests) and `cargo
clippy -p luminus_checker -p luminus_checker_asking -- -D warnings`.
Two spellings did not: deleting the line `check.mark_inside(class,
type_)?;` leaves `class` and `type_` unused, and `Result::is_err` is a
disallowed method. Both are refused for their spelling, not for the
breach: `let _ = (class, type_);` passes.

## What refuses each row now

Items 1 to 11 of "What nothing refuses, ranked" are closed on
`refactor/no-second-pass`. Each planting below was planted again on the
closing tip, refused as said, and taken back; the seven programs of
"The programs accepted" are refused on the clean tip with their codes.

| Row | What refuses it now | Planted again |
|---|---|---|
| 44 | **every build**: `statement_ends` keeps the first refusal of the statement's count on the check (`Ended::counted`), and `BlockEnd::refused` refuses the block (LUS7001 where the checker said nothing) | `drop(ended.faults)` in `definition.rs`: `used_twice` is LUS7001 `Fault(UsedTwice)` |
| 17 | **every build**: a write where nothing runs whose part reaches past it is bound in front of a statement where something is counted, from where nothing is; the count notes it (`front_out_of_place`) and the replay refuses the member as `Misplaced` where nothing else refuses it. `may_write` is asked of the local every write starts from, whole, a field, a path or a cell, so the clean tree says LUS4030 for each (`tests/elaboration/erased_writes.lus`) | the ask skipped in `writes.rs`: `erased_write` and `field_write_erased` are LUS9003; the field, path and index writes of `erased_writes.lus` LUS9003 |
| 22 | **every build**: `block_ends` takes the leans itself and judges each against the actions the block states (`leaned_actions`, `BlockEnd::leaned`), and refuses the block; the checker says them from there | the leans not said in `block_end_said`: `lean` is LUS7001 |
| 35 | **compile**: `Typed::holding_taken` and `standing_for_walk` are private, offered through `TypedForRules`, which `luminus_rules` does not re-export | `drop(typed.holding_taken())` in `expression.rs`: E0624 |
| 3 | **every build**: the subjects open in a record are a stack (`Count::subjects`); one taken while a subject asked after it in its record is open is refused at the replay (`Misplaced`) | `subjects.reverse()` in `expression.rs`: `ghost_field_matched` is LUS9003 |
| 2 | **compile**: the fields of `Subject` are private | `Subject(None, ..)` in `rows.rs`: E0423 |
| 9 | **compile**: `raised` and `verdict_since` are the rules' own, and the fields of `Raised` private; whether a part needs a front is `Check::front_needed`, read from the `Began` | `let mark = check.raised()` in `front.rs`: E0624 |
| 10 | as 9: `stands_leaning` takes the `Began` | |
| 36 | as 9: the entry of a label holds what it raised from the mark `label_begins` made (`LabelEntry::ends`); the checker no longer calls `held_by_sequence` | |
| 16 | **lint**: the reader of marks gives a `MarkInside`, not `Copy` nor `Clone` and `#[must_use]`, which only `mark_inside` spends | `let _ = (class, type_);`: `let_underscore_must_use`. An explicit `drop(class)` still passes |
| 14 | **compile**: `StatementDepth` has private fields and is not `Copy` | the first depth kept for every statement: E0382; `StatementDepth(None, ..)`: E0423 |
| 11 | **every build**: a `WalkGave` is not `Clone`, `#[must_use]`, and spent by `walk_gives`, `settle_reserved` or `given_nowhere`; the count keeps how many are unspent and the replay refuses a statement that ends with one (`Misplaced`) | `drop(gave)` in `steps.rs`: LUS9003 in 20 of 41 programs of `loops/` |
| 37 | as 11 | |
| 31 | **compile**: `Later` is not `Copy`, and `Check::resumed` takes it | a copy resumed first in `steps.rs`: E0382 |

Of the 56 sites that ask a subject, one did not take its subjects
innermost first: a write through a path (`writes.rs`, `write`) asked one
for each step in the order of the steps, so the first step took the
outermost. It asks them outermost first now, as a read of a path does.
No program of `tests/` has two of its steps taken by rules where
something is counted, so none changed.

## The entry points

What the checker crates reach is what is public on the layers and what
`luminus_rules` re-exports (`compiler/CLAUDE.md`). Of that, these write
to the count's log or its side tables, or hand the driver something the
replay later reads. 48 entry points, by layer:

Count (`luminus_count`, public on `Counting`, or a re-exported type):

1. `subject` and the `Subject` it gives
2. `Subject::began`
3. `began` and the `Began` it gives
4. `began_unused`
5. `raised` and the `Raised` it gives
6. `verdict_since`
7. `stands_leaning`
8. `walk_gives` and the `WalkGave` it takes
9. `at`
10. `field_stands_at`
11. `statement_depth` and the `StatementDepth` it gives
12. `erased_in_front_of`
13. `mark_inside`
14. `may_write`
15. `found_refused`
16. `kind_asked`
17. `kind_waits`
18. `count_finished`
19. `take_leans`
20. `in_hand`, `in_hand_value`
21. `looked_in_hand`
22. `made_outside_lambda`, `lambdas_open`
23. `value_held_here`, `position_here` and `Here`
24. reads that make nothing: `bound_where_counted`, `given_whole`,
    `standing_spot`, `is_constant`, `locals_named`, the view of the log
    (`log_length`, `log_stamp`, `log_kept_through`, `logged`,
    `logged_before`, `logged_in`, `record_placed`, `record_counted`,
    `record_within`, `record_first`), and the types `Logged`,
    `Computes`, `FoundFor`, `StuckAt`, `Ran`, `Reason`, `Standing`,
    `Copy`, `Demanded`

Typing (`luminus_typing`):

25. `Typing::part`
26. `Typing::part_apart`
27. `Typing::computed`
28. `Typing::aside`
29. `later` and the `Later` it gives
30. `Typing::resumed`
31. `Typing::in_front`
32. the brackets of a member and a name: `member_inside`,
    `definition_body`, `definition_walk`, `found_definition`, `defined`,
    `given_to_name`
33. the brackets of a scope and a comparison: `in_scope_of`, `at_top`,
    `as_asked`, `at_last`, `where_asked`
34. `given_up`
35. `taken_up`
36. `again`
37. what a part holds that may not end: `Typed::holding_taken`,
    `standing_for_walk`, `holds_what`, `holding_as`
38. `held_by_sequence`
39. `Statements::holds_walk`, `leans_on`
40. `checkpoint`, `rollback`, `commit`, and the checker's own
    `begin_attempt`, `keep`, `give_up` around them

Writing (`luminus_writer`):

41. `bind_in_front`
42. `reserve`, `settle_reserved`
43. `settle_late`, `decide_late`
44. `walk_waits`, `fill_unknown`, `given_for_solved`

Rules (`luminus_rules`):

45. `statement_starts`
46. `statement_ends` and the `StatementEnded` it gives
47. `statement_fails`
48. `block_ends`, then `Judged::admit` or `Judged::give_up`

## The rows

One row for each obligation: 46 rows over the 48 entry points. 32 rows
were planted; 14 were not, each with why (the last section). Of the 32:
compile 2, lint 0, every build 6, debug 1, nothing 23. Of the 23: 7
accepted a program the text refuses, 6 told the program otherwise, 6
changed nothing on every program that reached them, and 4 were not
reached.

Paths below are under `compiler/crates/`.

| # | Entry | What the driver must do | Stated where | The planting | What happened |
|---|---|---|---|---|---|
| 1 | 1 | Hand a subject to one rule, once | `log.rs`, `Subject` | `subjects.first().cloned()` in `luminus_checker/src/expression.rs` (postfixes) | **compile**: E0277, `Subject` is not `Clone` |
| 2 | 1 | Have a subject only from `subject()` | `log.rs`, `Subject` ("asks for a `Subject`") | `luminus_checker/src/rows.rs`, `mention`, `Stands::Level`: `Subject(None, check.raised(), check.raised().attempt)`; the fields are `pub` | **nothing, told otherwise**: a valid nested split (`linear_split_ok`) is refused LUS4001 "`_` would be copied"; `ghost_split` is told LUS4001 in place of LUS4003. Forged as `Subject(Some(1), ..)`: **every build**, LUS9003 malformed at `replay/closed.rs:262` |
| 3 | 1 | Hand subjects to their rules in the order asked, innermost last | `luminus_checker/src/expression.rs:1434` (a comment of the driver) | `expression.rs`, the postfixes: `subjects.reverse()` | **nothing, accepted**: `ghost_field_matched` below. `usage/erased_call_matched.lus` passes; valid `usage/paths.lus:21` is refused |
| 6 | 2, 3, 4 | Spend a `Began` once | `log.rs`, `Began` | `luminus_checker/src/front.rs`, `named_in_front`: `began_unused(began)` twice | **compile**: E0382, use of a moved value |
| 7 | 2, 3, 4 | Spend each `Began`, while it is the innermost open | `log.rs`, `Began`, `began_taken` | `front.rs`, `named_in_front`: `drop(began)` for `began_unused(began)` | **every build**: LUS9003 "gave a rule a part walked in another place" (`Wrong::Misplaced`), in 5 of 100 programs |
| 8 | 3, 25, 26, 40 | Use no `Began` and no part made in an attempt given up | `layer.rs` of `luminus_work`, `Attempts`; `typed.rs`, `Made::attempt` | `luminus_checker/src/tuples.rs`, an inferred tuple: `begin_attempt` before `began()` and the walk, `give_up` after (both public in `luminus_checker_state`) | **every build**: LUS9003, `Misplaced` from `alive` |
| 9 | 5, 6 | Read the verdict of a part from the mark made for it (`began.raised()`), never a later one | `log.rs`, `Raised` ("one older than it should be binds more calls") | `front.rs`, `named_or_kept`: `let mark = check.raised();` | **nothing, accepted**: `split_left` below; `usage/no_branch_after_a_value_that_ended.lus` passes. Elsewhere the statement refuses (`NewValueInsideExpression`, LUS9003), 10 of 46 programs |
| 10 | 7 | Say where a part that leans stays in place | `log.rs`, `stands_leaning` | `front.rs:143`, the call removed | **nothing, not reached**: 0 of 121. The path needs a part with no front to take it (`Front::Closed`) whose verdict is undecided. By the code, `statement_ends` leans what is left at the driver's spot (`5995c49da`), so only the blame would move |
| 11 | 8 | Give each `WalkGave` to `walk_gives` or `settle_reserved` | `log.rs`, `WalkGave`; `brackets.rs`, `resumed` | `luminus_checker/src/steps.rs:347`: `drop(gave)` | **nothing, not reached**: 0 of 176. Only a walk with no reserved place (a meeting) gives one here, and none found gives a call that is no term. `WalkGave` is `Clone` and not `#[must_use]`; the checker already drops one at `luminus_checker_tokens/src/stages.rs:301` and `:352` (`let (x, _) = resumed(..)`) and in `steps.rs` where `walk.statement` is none |
| 12 | 9 | Say where it stands before each part | `log.rs`, `at` | `luminus_checker_tokens/src/checked.rs`, `stand_at`: the call removed | **nothing, told otherwise**: 17 of 47 programs blamed at other lines; no code and no exit status changed |
| 13 | 10 | Say where each field of a branch stands | `log.rs`, `field_stands_at` | `rows.rs:868`, the call removed | **nothing, no change**: 0 of 74. By the code it rewrites only the spot of a `Bind` |
| 14 | 11, 31 | Write in front at the depth of the statement in work | `log.rs`, `statement_depth`; `brackets.rs`, `in_front` | `luminus_checker/src/statements.rs`, the loop: the first statement's depth kept for every statement (`StatementDepth` is `Copy`); then `StatementDepth(None, ..)` (the fields are `pub`) | **nothing, no change**: 0 of 101, 0 of 102, and two programs written for it. The depth reads how many positions stood where the statement began, which is the same along a sequence |
| 15 | 12 | Bind a part where nothing runs in front only where the rules say | `log.rs`, `erased_in_front_of` | `luminus_checker_tokens/src/in_front.rs:74`, the answer negated | **nothing, no change**: 0 of 132 |
| 16 | 13 | Owe the class of every mark written inside a type | `log.rs`, `mark_inside`; `Obligation::Unchanged` ("Only a checker owes it") | `expression.rs:348`, `Marking::Holding`: the call replaced by `let _ = (class, type_);` | **nothing, accepted**: `mark_inside` below; `usage/marks_inside.lus` passes with its six errors gone |
| 17 | 14 | Ask before every write whether it may be written | `log.rs`, `may_write` | `luminus_checker/src/writes.rs:870`, the `if` deleted | **nothing, accepted**: `erased_write` below. **The clean tree accepts one too**: `field_write_erased` below. The field writes (`records.rs`, `field_written`, `path_written`) never ask |
| 19 | 16 | Ask a kind again once what it waited on is solved | `log.rs`, `kind_asked` | `luminus_checker_asking/src/woken.rs:42`, answered without asking | **nothing, told otherwise**: 77 of 96. A kind left open makes the library's role check refuse (LUS1015 at `prelude.lus:2640`, `size_of`), and every program rests on it |
| 21 | 18 | Replay a statement only where it is finished | `replay.rs`, `count_finished` | `luminus_checker/src/expression.rs`, `infer`: `count_finished()` after every part | **every build**: LUS9003 in 131 of 135 programs (`placed_early_elsewhere`, `Misplaced`). Called in nested sequences too: 0 of 135. Not called: a tuning (`Replayed`), which the nets compare |
| 22 | 19 | Say each lean whose member turned out an action | `layer.rs`, `take_leans`; `luminus_rules/src/ends.rs:249` | `luminus_checker_asking/src/actions.rs:127`: `if gives && false` | **nothing, accepted**: `lean` below |
| 23 | 20 | Read `in_hand` to steer the search only | `log.rs`, `in_hand` | `luminus_checker_search/src/valid.rs:625`, `contents.rs:365`, `decided.rs:407`: every value taken as in hand | **nothing, told otherwise**: 4 of 30. The count refuses the proofs found that way (LUS4005); valid `memory/address_bound.lus:22` is refused |
| 25 | 22 | Offer no token of the scope around a lambda | `log.rs`, `made_outside_lambda` | `luminus_checker_tokens/src/request.rs:119`: the check skipped | **nothing, told otherwise**: 2 of 40 valid programs refused (LUS4020, the search's own). A lambda that takes an outer token is refused by the count's captures (LUS4004), planted or not |
| 30 | 28 | Walk aside only what stands nowhere | `brackets.rs`, `aside` | `tuples.rs`: a field walked with `aside(infer)` for `part_apart(infer)` | **nothing, no change**: the part's record is placed by the rule that takes it, so `aside` around it hides nothing |
| 31 | 29, 30 | Take a walk up once | `brackets.rs`, `Later` | `steps.rs:305`: a copy of the `Later` (it is `Copy`) resumed first with an empty walk | **nothing, no change**: reached 141 times in each program; 0 of 94 differ. A second walk of the same step cannot be written: the step moves into the first |
| 32 | 34 | Give up every part no rule takes | `typed.rs`, `given_up`; `log.rs`, `part_dropped` | `expression.rs:2448` (a `match` on an address): `drop(typed)` | **every build**: LUS9003 "walked a part that no rule took and none gave up" (`Wrong::PartDropped`) |
| 33 | 35 | Place a part's record with `taken_up` only inside a take-up | `typed.rs`, `taken_up` | `expression.rs`, `match_`: `check.taken_up(walked)` on the scrutinee before the rows | **every build**: LUS9003 (`Misplaced`) in 62 of 76, and a spurious LUS4001 at `prelude.lus:109`; no error lost without a LUS9003 in its place |
| 35 | 37 | Leave what a part holds that may not end with the part | `typed.rs`, `Typed::holding` ("none can forget to") | `expression.rs`, `infer`: `drop(typed.holding_taken())` | **nothing, accepted**: `holding` below; `termination/bound_then_given.lus` and `record_given_to_a_binder.lus` pass but for the loops' own LUS4018 |
| 36 | 38 | Move to the sequence what a label's entry typed | `forms.rs`, `held_by_sequence` | `rows.rs:1963`, the call removed | **nothing, not reached**: 0 of 96; no program found raises a call in the entry |
| 37 | 39 | Hold in an ended sequence the walks and reservations made in it | `in_front.rs:816` (a comment of the driver) | `luminus_checker_tokens/src/in_front.rs:832`, `:835`, both removed | **nothing, not reached**: 0 of 141 |
| 38 | 40 | Close every checkpoint before the statement ends | `ends.rs`, `statement_ends` (`LeftOpen`) | `tuples.rs`: `mem::forget(begin_attempt(check))` | **every build**: `assert_eq!` at `luminus_checker_state/src/logs.rs:77`, "a log shrinks only where no attempt is open", before the rules' `LeftOpen` |
| 40 | 42 | Settle each statement reserved in front once its part is walked | `writes.rs`, `settle_reserved` | `front.rs:284`, the call removed | **nothing, told otherwise**: 7 of 100. Each reservation left is said LUS2002 where it stands; `usage/used_in_a_walk_taken_up_later.lus` loses its LUS4001 for two LUS2002 |
| 43 | 45 | Start each statement in the rules | `declaring.rs`, `statement_starts` | `luminus_checker_state/src/checker.rs:245`, the call removed | **nothing, no change**: 0 of 80 |
| 44 | 46 | Say every fault the statement's replay gives | `ends.rs`, `StatementEnded::faults` | `luminus_checker/src/definition.rs:139`: `drop(ended.faults)` | **nothing, accepted**: `used_twice` below, and any fault of the count; `usage/erased_errors.lus` passes with its twelve errors gone |
| 45 | 47 | End as failed only a statement that said why | `definition.rs:130` | `definition.rs:115`: `Err(Stop::Reported)` for a statement that stood | **debug**: the `debug_assert!` "a statement that fails says why" panics. Without it, admission refuses the block (LUS7001, `Failed`), so in no build is anything accepted |

The rows not planted (4, 5, 18, 20, 24, 26 to 29, 34, 39, 41, 42, 46)
are in the last section.

### The programs accepted

Each passes with exit 0 under its planting, and is refused on the clean
tree with the code given.

Row 44, faults dropped (LUS4001):

```
external Token: tracked Type;

double = function (token: Token) -> (first: Token, second: Token) {
    (first = token, second = token)
};
```

Row 17, `may_write` skipped (LUS4030):

```
in_a_binding = function (x: u64) -> u64 {
    y = x;
    g: ghost u64 = { mutable y = 3; y };
    y
};
```

Row 17, on the clean tree today (LUS4030 by `language/syntax.md`,
Writes; accepted, exit 0, at `1bba9230f` and at `4b34a759f`):

```
Pair = free type { (a: u64, b: u64) };
f = function (x: u64) -> u64 {
    p: Pair = .(a = x, b = x);
    g: ghost u64 = { mutable p.a = 3; p.a };
    p.a
};
```

Row 22, leans not said (LUS4021, three times):

```
Word = free type { Of(bits: u64) };
Resource = linear type { Of(bits: u64) };
Same = ghost type (left: Word, right: Word) { Refl };
external make: function (word: Word) -> Resource;
external eat: function (resource: Resource) -> Word;
external reflexive: function (word: ghost Word) -> Same(word, word);

count: function (n: u64, word: Word) -> Word;
count = function (n: u64, word: Word) -> Word {
    match 0 < n {
        .No { eat(resource = make(word)) }
        .Yes {
            m = n - 1;
            proof: Same(count(n = m, word), count(n = m, word)) = reflexive(count(n = m, word));
            word
        }
    }
};
```

Row 35, what may not end dropped (LUS5003, twice):

```
(ThreadId) = std.invariant;
(Obligations) = std.threads;
Spin: Type = function (n: u64, thread: ThreadId = _, obligations: Obligations(thread, .Nil) = _) -> u64;
spins = function (n: u64, thread: ThreadId = _, obligations: Obligations(thread, .Nil) = _) -> u64 {
    loop forever unbounded { forever() }
};
take = function (g: ghost Spin, x: u64) -> u64 { x };
given = function (x: u64) -> u64 {
    f = spins;
    take(g = f, x)
};
direct = function (x: u64) -> u64 {
    take(g = spins, x)
};
```

Row 3, subjects in the wrong order (LUS4003):

```
Flag = free type { Up, Down };
Shown = free type { (flag: Flag, count: u64) };
external picked: ghost function (n: u64) -> Shown;

f = function (n: u64) -> u64 {
    match picked(n).flag {
        .Up { 0 }
        .Down { 1 }
    }
};
```

Row 9, a mark made after the part (LUS4001, `right` and `no` left):

```
Key = tracked type { Make };
external split: function (key: Key) -> (left: Key, right: Key, no: Empty);

left_with_no_match = function (key: Key) -> (key: Key) {
    (left = kept, no = no) = split(key = key);
    (key = kept)
};
```

Row 16, `mark_inside` skipped (LUS2018):

```
erased = function (o: Option(ghost u64), n: u64) -> u64 { n };
```

## The ten fixes

Each fix of the list in `faults.md` (`luminus_count/log.rs`), the row
of its mistake, and what refuses the same mistake today.

| Fix | Row | What it fixed | What refuses it today |
|---|---|---|---|
| `2bc90b42d` (55) | 3 | A subject entered before a statement in front, taken inside it | That one case: an `assert!` in every build in `take_subject`. The order of the driver's calls in general: nothing. Row 3 accepts a program |
| `361683b87` (204) | 32 | A part read and never taken | Every build: `Wrong::PartDropped` (LUS9003), shown |
| `071b292fc` (298) | 40 | An attempt given up dropped captures noted before it | The mark of the count keeps how many captures there were (`Raised::captures`, `CountMark`), and a checkpoint names each field it restores, so a field added does not compile until it says how it comes back. Not reachable by the driver: the checkpoint is the rules'. Not planted |
| `113e85b56` (363) | 9, 41 | The rules trusted the driver's verdict of a part bound in front | `bind_in_front` reads the verdict from the `Began` itself. But whether to bind in front at all is still the driver's reading of `verdict_since`, and a later mark there accepts a program (row 9) |
| `f0eea296d` (367) | 31 | A walk taken up after its lambda ended met no lambda | `Later` holds the lambda it stood in, and its fields are private to `luminus_typing`, so a driver cannot write another. A `Later` taken up twice changes nothing (row 31). Not planted as such |
| `2d56a85eb` (368) | 8 | A `Typed` made in an attempt given up could be taken | Every build: `alive` refuses it (`Misplaced`, LUS9003), shown |
| `a233c4c2d` (370) | 6, 7 | A `Began` was `Copy` | It does not compile (E0382, shown), and a `Began` dropped or taken out of turn is refused in every build (LUS9003, shown) |
| `ab0646007` (373) | 9 | A mark of the calls raised spent from an attempt given up | `alive` refuses a mark from an attempt given up. But `Raised` has public fields, so a driver can write any mark with the attempt open now, and a mark made later accepts a program (row 9) |
| `5995c49da` (383) | 10, 22 | A call leaning on an undecided member dropped where the statement ended | `statement_ends` leans what is left at the driver's spot. But a lean reaches the program only when the checker says it (`take_leans`), and one not said accepts a program (row 22) |
| `4092dc623` (425) | 44 | A check aside was taken back whole, and the fault it logged with it | The rules judge what a reading owes before they take it back (`owed_since`), inside `give_entry`; the driver does not reach it. Not planted. A fault that does reach the driver can still be dropped by it (row 44) |

## What nothing refuses, ranked

First the rows that accept a program the text refuses, the most a
breach loses first; then those that only change what is said or change
nothing; then the one only a debug check sees. For each, the smallest
change of structure that makes the breach impossible to write, and the
call sites it touches, counted on `4b34a759f`.

1. **Row 44: the faults of a statement.** One dropped line accepts every
   fault the count finds in a statement. The rules already refuse the
   faults of what is owed to the end of the block
   (`BlockEnd::refused`, `owed`), but a statement's faults leave the
   rules in `StatementEnded` and reach admission only as what the
   checker says. Change: `statement_ends` keeps the faults on the check
   beside the reasons (`Ended`), `BlockEnd::refused` refuses a block
   that holds one that is no warning, and the checker reads them to
   word them, as it reads `owed`. Touches `ends.rs` (`statement_ends`,
   `BlockEnd::refused`) and one call site,
   `luminus_checker/src/definition.rs:139`.
2. **Row 17: `may_write`.** The rule is the checker's to call before a
   write, and the field writes never call it: the clean tree accepts a
   write to a field inside a `ghost` binding today. A write is a new
   binding in the core, so the rules cannot tell it from one by the
   term. Change: one rule of a write, `Check::write(local, ..)`, that
   asks `may_write` itself and binds the new value, the only way the
   checker writes a local. Touches 3 call sites: `writes.rs:870` (with
   `bind_written`, `statements.rs:794`) and `records.rs`
   `field_written` and `path_written`.
3. **Row 22: the leans.** Whether a member turned out an action is
   stated by the checker (`state_acts`), and checked by the rules
   against the reasons (`block_stated`); but the leans are judged and
   said by the checker alone. Change: `block_ends` judges each lean
   against the acts stated (`leaned_decided_as` is the rules' already)
   and refuses there; `take_leans` becomes the rules' own. Touches 1
   call site, `luminus_checker_asking/src/actions.rs:120`.
4. **Row 35: what may not end.** `Typed::holding_taken` and
   `standing_for_walk` are public, and either one makes a part forget
   what it holds. The checker calls neither. Change: offer both through
   `TypingForRules`, which `luminus_rules` does not re-export. Touches 0
   call sites in the checker, and the 4 in `luminus_writer`
   (`writes.rs:305`, `:481`, `:514`, `:741`), which name the trait.
5. **Row 3: the order of subjects.** A subject is any event index; the
   rule that takes one cannot tell it was asked for another part.
   Change: subjects open as a stack, as `Began` is (`Count::begun`): a
   rule takes a subject only while it is the innermost one open, and the
   fields of `Subject` become private (row 2). Touches `subject` and
   `take_subject`, and 0 call sites of the checker if each of the 56
   sites of `subject()` already takes them innermost first; those 56
   are what a review of the change reads.
6. **Row 9: the mark the driver reads.** Whether to bind a part in front
   is decided by the checker from `verdict_since(mark)`, and `Raised`
   has public fields. Change: the fields of `Raised` private (0 sites
   build one), and the decision a rule's: given the `Began` and the part,
   the rules answer "stands here" or "needs a front", reading the mark
   the `Began` holds; the label's mark is given by `label_begins`.
   Touches 3 call sites: `front.rs:128-129`, `labels.rs:182`,
   `rows.rs:1921`.
7. **Row 16: `mark_inside`.** A mark inside a type leaves no trace in
   the term, so only the checker knows it was written. Change: the mark
   is a node of the term, which conversion reads through and whose rule
   owes the class; then the checker cannot write the type without the
   rule that owes it. Touches the term's forms and builder
   (`luminus_terms`), conversion, one rule, and 1 call site,
   `expression.rs:348`. A smaller guard, which refuses forgetting but
   not an explicit drop: the reader of marks gives a `#[must_use]` value
   that only `mark_inside` consumes (2 sites: `expression.rs:348` and
   the reader in `luminus_names`).

The rows that only change what is said, or change nothing that was
reached:

8. **Row 2: a `Subject` forged.** Its fields are public. Make them
   private: 0 call sites build one. Part of 5.
9. **Row 14: a `StatementDepth` forged or stale.** Its fields are public
   and it is `Copy`. Nothing changed; but a depth from another sequence
   would set aside positions that are not the statement's. Make the
   fields private (0 sites build one) and give the depth only through
   the `Front` frame that holds it.
10. **Row 11: a `WalkGave` dropped or given twice.** It is `Clone` and
    not `#[must_use]`, and the checker drops it in 3 places. Make it
    `#[must_use]` and not `Clone`, spent by `walk_gives`,
    `settle_reserved` or a `given_nowhere` that says why: 5 sites
    (`steps.rs:335-348`, `front.rs:288`, `in_front.rs:816`,
    `stages.rs:301`, `stages.rs:352`).
11. **Row 31: a `Later` taken up twice.** It is `Copy`. Nothing changed,
    since the step moves into the walk. Make it not `Copy`: 9 sites (6
    of `later`, 3 of `resumed`).
12. **Rows 12, 13: where the walk stands.** Blame only. Nothing to
    change in the count.
13. **Rows 10, 36, 37: not reached.** Each obligation sits on a path no
    program found reaches with a value that matters. Rows 10 and 36
    spend a `Raised` (6 above covers them); row 37 a `WalkGave` (10).
14. **Rows 15, 19, 23, 25, 30, 40, 43.** The search's own reads (15,
    23, 25) are checked by the count where it matters; 19 and 40 leave
    an unknown or a kind open, which the end of the statement or the
    library says; 30 and 43 changed nothing. None needs a change for
    the count.

Only a debug check:

15. **Row 45: a statement that stood ended as failed.** A
    `debug_assert!` sees it, and admission refuses the block in every
    build (LUS7001). No change needed for soundness.

## Not reached or not planted

Each of the 14 rows below has an obligation that was not planted, with
why.

- **Row 4 (entry 1): a subject from an attempt given up.** Every rule
  that takes a subject asks `names_its_value` or `alive` first, but
  `Binding::left`, which holds its subject inside an `InAttempt`. Not
  planted: the same `alive` as row 8, which was.
- **Row 5 (entry 1): a subject asked and never taken.** No obligation:
  "A subject no rule takes is nothing" (`log.rs`, `subject`). It only
  stops `count_finished` at it until the member is whole.
- **Row 18 (entry 15): `found_refused`.** Asked where an entry is still
  open at the end of a definition; skipping it says "nothing fills
  this" in place of the class fault, and both refuse
  (`luminus_checker/src/ends.rs:175`). Not planted.
- **Row 20 (entry 17): `kind_waits`.** A read before a rule that
  branches on a kind; a wrong answer leaves the rule reading a kind not
  found, which `kind_value` refuses as stuck. Not planted.
- **Row 24 (entries 21, 23, 24): the reads.** `looked_in_hand`,
  `value_held_here`, `position_here` and the reads of entry 24 make
  nothing. A driver that acts on a wrong answer is rows 9, 15, 23 and
  25; `looked_in_hand` steers a proposer, and the replay checks each
  look's tokens itself (`replay/uses.rs`, `looked`).
- **Row 26 (entries 25, 26): a part walked outside `part` or
  `part_apart`.** Such a part has no record, and a rule takes it only in
  the position it was made in (`take_place_frame`, `Misplaced`), where
  its events already stand. Not planted.
- **Row 27 (entries 27, 32, 33): the brackets.** Each is one function
  of the rules that takes the driver's code as a closure, opens and
  closes on every path, so a driver cannot leave one open or close it
  out of turn. A statement ended inside one is `LeftOpen`
  (`luminus_rules/tests/rules.rs:615`). Cannot be planted the wrong way.
- **Row 28 (entry 29): a `Later` forged.** Its fields are private to
  `luminus_typing`. Cannot be written.
- **Row 29 (entry 30): a walk taken up from an attempt given up.**
  `resume_begins` asks `alive`. Not planted: the same `alive` as row 8.
- **Row 34 (entry 36): `again` of a part whose uses count.** `again`
  refuses it (`Misplaced`) by reading the part's own position. Not
  planted.
- **Row 39 (entry 41): `bind_in_front` given another part's `Began`.**
  `began_taken` refuses a `Began` that is not the innermost open, and
  `luminus_rules/tests/rules.rs` has the case (`a233c4c2d`). Row 7
  shows the same refusal from the checker.
- **Row 41 (entry 43): `settle_late`, `decide_late`.** Run once, by the
  end of the block (`actions::settle`); an unknown left late is open at
  the freeze, which refuses an entry still open (`Check::freeze`). Not
  planted.
- **Row 42 (entry 44): `walk_waits`, `fill_unknown`,
  `given_for_solved`.** The obligations are the entry's: `give_entry`
  refuses a second value, a value of another type and one that reads a
  binder opened after the entry (`Wrong::Given`), and `fill_unknown`
  places the part's record. The count is reached only through
  `taken_up` (row 33). Not planted.
- **Row 46 (entry 48): admit or give up.** The checker admits a block
  where it said no error. A block admitted with a statement's faults
  unsaid is row 44; the exit status follows what was said. Not planted
  apart from 44.
