# The waits: who may read a wait, and where it must stop

Read on `origin/main` at `ca1dfb8f5`, 7 December. No code changed. The
rows are listed by `python3 -I scratchpad/structure/waits.py`
(`waits_marks.tsv`), and each place's lines are printed by
`sh scratchpad/structure/waits_show.sh FIRST LAST`. The kinds are my
reading of each place's code and reason, not the script's.

## Bottom line

- Of the 80 places, 21 keep the work and 11 only pass the wait up. 15
  answer for a reason later knowledge cannot change. 10 answer or press
  at a boundary the text names. 17 answer now where a later solution
  could answer otherwise. 6 are the wait itself: its maker, its
  conversion, the fault and three arms that say a `Refused` holds no
  wait.
- Of the 17 that answer now, 5 have a later check. 12 have none: these
  are the defects waiting, and where the order design begins.
- The tidy sees only part of it. Besides the 80, 103 lines make or read
  the wait variant of 12 other enums. The rules name `Refusal::Stuck` 95
  times. The walk asks first through 53 calls of `waits_on` and about 10
  probes of its own.
- The 8 waits nothing kept have one shape in 5 cases. A probe asked first
  for what a rule reads, the rule read past it, and its wait came out of
  the rule after it had written. The `?` that dropped it sat in the walk
  of a part, where no keeper stands between the rule and the statement's
  door. Each fix added a probe or a door.
- Rust's types can carry one line cheaply: the walk of a part returns an
  error with no wait in it. Today a wait never leaves a part on purpose:
  a step that waits is postponed and returns `Ok`. A wait that leaves a
  part is then refused at that part, named, by the one door every part
  already goes through. That changes 2 signatures and asks no new
  attempt. Of the 8, it names 5 at their part and refuses 1 in part by
  type. A door at the statement refuses 1 more. The last was work lost,
  which a check where the definition ends finds. None is made impossible
  to write: the probe is still a second reader of what its rule reads.
- No type refuses a wait read as an answer. That was 17 of the 26. What
  helps there is a named way at each place, so the place says which way
  and the 12 with no reason are a counted list.

## 1. Each place, of one kind

**The kinds.**

- **K, keeps.** It keeps the work where it stopped, or hands the unknown
  as a value to the place that keeps it.
- **P, passes.** It names the wait only to set it apart from a refusal,
  and passes it up unchanged or on another unknown. It reads nothing.
- **F, answers for good.** It answers for a reason later knowledge cannot
  change. The reason is said in the row. "The way taken waits" means the
  answer sends the work to a reader of the same unknown, which waits
  itself.
- **B, boundary.** It answers or presses at a boundary the text names:
  a statement's end, where a loop begins, where paths meet, a claim
  read, a block's or a definition's end.
- **O, answers now.** A later solution could answer otherwise. **O+**
  names what checks it later. **O−** has nothing that checks it later.
- **R, the representation.** The maker, the conversion, the fault, and
  the arms that say a `Refused` is never a wait.

Paths are under `compiler/crates/`, crate names shortened by dropping
`luminus_`. The line is the item's first line.

| # | Place | Item | Kind | Why |
|---|---|---|---|---|
| 1 | checker/src/blocks/block.rs:222 | `unit_where_known` | F | Picks which error is said. The check against the type expected decides either way (LUS2001 for LUS2027). |
| 2 | checker/src/calls/call.rs:34 | `builds` | F | `Counted` and `Erased` count the entries alike. The rules judge the class later. |
| 3 | checker/src/calls/entries.rs:411 | `hole` | O− | A `_` whose class waits becomes a `Hole` for good. If the class comes out tracked, it was a request to the search. Nothing makes it one later. This is the shape of `207b952e2`. |
| 4 | checker/src/definitions/block.rs:503 | `block_end_said` | B | The block's end. What a field waits on was said where it was written. |
| 5 | checker/src/definitions/expected_types.rs:130 | `part_fits` | P | |
| 6 | checker/src/definitions/expected_types.rs:212 | `compared` | P | |
| 7 | checker/src/definitions/statement.rs:765 | `state_instance` | O− | A type whose head waits at an `instance` is refused as no trait. A later part could fix the head. The text does not settle it. |
| 8 | checker/src/dispatch/forms.rs:608 | `number_expected` | O− | "No number expected". The form's own type then fixes the unknown, so the first reader decides. |
| 9 | checker/src/dispatch/forms.rs:624 | `check_inferred` | O− | "No some-type expected". The same: the form's type fixes the unknown, and nothing is packed. |
| 10 | checker/src/functions/function.rs:726 | `warn_defaults` | O− | LUS2053 is not said. It is a warning, so no verdict changes. |
| 11 | checker/src/loops/entry.rs:288 | `invariant_erased` | O+ | Accepted now. The rules judge the class once it is known, with their own code. |
| 12 | checker/src/meetings/decided_early.rs:47 | `decided_unless_carried` | O− | A join point whose class waits is decided early, as one that carries nothing used once. |
| 13 | checker/src/meetings/decided_early.rs:121 | `decided_if_read` | O− | An unknown in the expected type holds no occurrence. The text does not settle it (§3). |
| 14 | checker/src/meetings/decision.rs:40 | `decide` | F | Where a solution cannot be written, the two are compared. The way taken waits. |
| 15 | checker/src/operators/decide.rs:50 | `decided_of` | K | `Step::Decide`. |
| 16 | checker/src/patterns/tree.rs:669 | `fits_wait` | K | The probe whose answer is the unknown. The `match` is kept on it. |
| 17 | checker/src/places/place.rs:448 | `holds_address` | F | No address now. The projection reads the same type, and the way taken waits. |
| 18 | checker/src/termination/fuel.rs:445 | `operand` | P | |
| 19 | checker/src/termination/order.rs:370 | `below` | K | Carried as `NotBelow::Waits` to `decide`, which presses where paths meet. Waits 1: it hands the unknown to `NotBelow::Waits`, a keeper; the press is `decide`'s. |
| 20 | checker/src/termination/order.rs:623 | `step_at` | O+ | The unknown is dropped. It is pressed only where a column waited on it too. |
| 21 | checker/src/termination/servers.rs:284 | `decided` | O− | A probe that waits reads as "not a server turn", so the call needs a measure. |
| 22 | checker/src/termination/waits.rs:195 | `named` | O− | The same, for a signal. |
| 23 | checker_asking/src/actions.rs:47 | `settle` | F | A statement that failed, and said why. |
| 24 | checker_asking/src/heads.rs:456 | `where_it_stands` | K | The door of a step that cannot wait. It keeps the part of the head and reads again. It passes other waits up. |
| 25 | checker_asking/src/heads.rs:906 | `solve` | B | A candidate whose solution cannot be written where paths meet is none. |
| 26 | checker_asking/src/instances.rs:149 | `from_table` | O− | The table gives way to the later stages where a slot waits. A hypothesis may then answer what the table would have. The text does not settle it. |
| 27 | checker_asking/src/unify.rs:516 | `inverted_any` | K | The pair stays owed. |
| 28 | checker_asking/src/unify.rs:599 | `solved_with` (`Escape::Waits`) | K | `Solving::Waits`. |
| 29 | checker_asking/src/unify.rs:599 | `solved_with` (`Stop::Waits`) | K | `Solving::Waits`. |
| 30 | checker_asking/src/unify.rs:599 | `solved_with` (`Refusal::Stuck`) | R | A `Refused` holding a wait is malformed. |
| 31 | checker_asking/src/unify.rs:798 | `deeper_solved` | F | It is solved the other way. The way taken waits. |
| 32 | checker_asking/src/unify.rs:1290 | `stuck_on` | K | The hypothesis is marked stuck and entered again. |
| 33 | checker_asking/src/unify.rs:2438 | `owed_at_last` | K | `AtLast::Waits`. |
| 34 | checker_asking/src/unify.rs:2553 | `answered_by_search` | F | The search reads the class, and the way taken waits. |
| 35 | checker_propositions/src/judgment.rs:153 | `refused` | K | Passed to the driver as `Answer::Waits`. A wait on its own hole is `NotMine`. Waits 1: it hands the unknown to the driver, which keeps it. |
| 36 | checker_report/src/blame.rs:22 | `blame_ended` | R | The fault, LUS9003, where a statement ends. |
| 37 | checker_report/src/blame.rs:120 | `blame` (`Refusal::Stuck`) | R | A `Refused` holding a wait is malformed. |
| 38 | checker_report/src/blame.rs:120 | `blame` (`Stop::Waits`) | B | At the definition's end LUS2002. Otherwise it passes the wait up. |
| 39 | checker_search/src/driver.rs:241 | `quietly` | F | A wait on an unknown the attempt made dies with it, checked by `on.index() < older`. Other waits pass up. |
| 40 | checker_search/src/driver.rs:788 | `written` (`Escape::Waits`) | K | `Written::Waits` to the hole's keeper. A wait on its own hole is refused. |
| 41 | checker_search/src/driver.rs:788 | `written` (`Stop::Waits`) | O+ | A proof refused for a wait is not written. The driver asks the decider of the head instead. |
| 42 | checker_state/src/checker.rs:563 | `wrong` | R | A `Refused` holding a wait is malformed. |
| 43 | checker_state/src/checker.rs:701 | `waits` | R | The maker. |
| 44 | checker_state/src/checker.rs:707 | `from` | R | `Refusal::Stuck` to `Stop::Waits`. |
| 45 | checker_state/src/checker.rs:1053 | `failing` | P | It keeps the attempt and passes the wait up. No keeper stands above it (§2). |
| 46 | checker_state/src/checker.rs:1139 | `stop_ends` | P | It gives the attempt up and hands the wait on. |
| 47 | checker_theories/src/decided.rs:644 | `closed_goal` | K | `Answer::Waits`. A wait on its own hole is `NotMine`. Waits 1: as 35. |
| 48 | checker_tokens/src/call/called.rs:394 | `left_out` | O+ | A binder whose class waits is left out as a `Binder`. The stages read its type again where its statement ends (`ValueOpen`). |
| 49 | checker_tokens/src/call/called.rs:510 | `one_token` | O+ | Not given last. The search asks it where its statement ends. |
| 50 | checker_tokens/src/call/proof_casts.rs:368 | `decided_goal` | K | A hole the stages decide. |
| 51 | checker_tokens/src/call.rs:270 | `asked_empty` | F | Notes nothing now. The search reads the type where it runs, and waits. |
| 52 | checker_tokens/src/call.rs:348 | `requests` | K | `Left::ToItsStatementEnd`. |
| 53 | checker_tokens/src/in_front.rs:335 | `taken_apart` | F | The rule reads it again where the statement is written. The way taken waits. |
| 54 | checker_tokens/src/moves/cases.rs:147 | `under_each_case` | K | Through the door of a loop's head, and up. Waits 1: it hands the unknown to the door, which keeps the part and reads again. |
| 55 | checker_tokens/src/moves/sliced.rs:210 | `edge_of_token` | O− | An edge not decided yet is cut. |
| 56 | checker_tokens/src/moves/sliced.rs:820 | `gathered_whole` | K | `Taken::Waits`. |
| 57 | checker_tokens/src/moves/sliced.rs:1210 | `forgotten_at` | F | Forgetting a cell that turns out empty loses nothing. |
| 58 | checker_tokens/src/moves.rs:311 | `part_taken` | K | `Taken::Waits`. |
| 59 | checker_tokens/src/moves.rs:382 | `part_compared` | K | It tries the proof below, and waits where that does not prove it. |
| 60 | checker_tokens/src/search/address.rs:567 | `compare` | K | Kept as a doubt. The request waits where no token answers. Where another token answers first, the wait is dropped: an order. |
| 61 | checker_tokens/src/search/contradiction.rs:126 | `contradicts_where_paths_meet` | B | No contradiction where paths meet. The text does not say whether the decision is pressed there. |
| 62 | checker_tokens/src/search/motives.rs:62 | `motive_read_off` | O− | The motive is constant. The text does not settle it (§3). |
| 63 | checker_tokens/src/search/relation.rs:542 | `proved` | K | Kept while the others are asked. |
| 64 | checker_tokens/src/search/request.rs:533 | `same_part` | B | Opened where paths meet. The text does not say whether the decision is pressed there. |
| 65 | checker_tokens/src/search/request.rs:554 | `decided` | K | It is asked whether the two are apart. Proved apart, the wait does not matter. Waits 1: it holds the unknown and passes it up where the two are not proved apart: no answer is read past it. |
| 66 | checker_tokens/src/search/stage.rs:51 | `token` | P | To the driver of stages. |
| 67 | checker_tokens/src/search.rs:65 | `search_call` | F | Answered in turn with the rest, where its own search waits. |
| 68 | checker_tokens/src/search.rs:277 | `shared` | K | `deferred`. |
| 69 | checker_tokens/src/search.rs:390 | `answered` | K | The keeper of a request of a call. |
| 70 | checker_tokens/src/search.rs:624 | `found` | K | The keeper of a request of a statement. |
| 71 | checker_tokens/src/search.rs:694 | `now_or_waits` | K | Passed up on the claim's unknown. Waits 1: it reads the unknown to wait on the claim's. |
| 72 | checker_tokens/src/search.rs:728 | `find_among` | B | A claim read. |
| 73 | checker_tokens/src/waits/stages.rs:106 | `stages` | K | The one keeper of a stage. |
| 74 | checker_tokens/src/waits/stages.rs:193 | `staged` | P | To `stages`. |
| 75 | checker_tokens/src/waits/stages.rs:431 | `propositions_with_unknowns` | B | A statement's end. What stays open is said where the definition ends. |
| 76 | checker_tokens/src/waits/stages.rs:500 | `answer_all` | B | A statement's end. The hypotheses are tried in order, and one whose fit waits does not fit. |
| 77 | checker_tokens/src/waits/stages.rs:941 | `pressed` | K | The one driver that presses. Waits 1: it keeps the step and presses its unknown; the boundary is its argument. |
| 78 | checker_tokens/src/waits/stages.rs:1158 | `of` | F | The stages of a value read the type as it stands, and each gives way where it waits (`2b0ba4257`). |
| 79 | checker_tokens/src/waits/stages.rs:1368 | `one_value` | O+ | It gives way, and is offered again where its statement ends. Waits 1: it answers "no one value" now, and the unknown is offered again where its statement ends (`Later::StatementEnds`). |
| 80 | checker_tokens/src/waits/waiting.rs:729 | `blocking` | F | The text: a claim blocks at an address not proved apart, whatever its type may come to. |

**The counts.** As corrected by Waits 1, where eight rows changed kind
(each says why in its row).

| Kind | Places | Rows |
|---|---|---|
| K | 27 | 15, 16, 19, 24, 27, 28, 29, 32, 33, 35, 40, 47, 50, 52, 54, 56, 58, 59, 60, 63, 65, 68, 69, 70, 71, 73, 77 |
| P | 7 | 5, 6, 18, 45, 46, 66, 74 |
| F | 14 | 1, 2, 14, 17, 23, 31, 34, 39, 51, 53, 57, 67, 78, 80 |
| B | 8 | 4, 25, 38, 61, 64, 72, 75, 76 |
| O+ | 6 | 11, 20, 41, 48, 49, 79 |
| O− | 12 | 3, 7, 8, 9, 10, 12, 13, 21, 22, 26, 55, 62 |
| R | 6 | 30, 36, 37, 42, 43, 44 |

Of the 15 F, 4 check their reason with a lookup: 39 (an index), 23
(a part failed), 65 (proved apart) and 2 (both arms do the same). 8 rest
on "the way taken waits", which nothing checks: 14, 17, 31, 34, 51, 53,
67 and 78. That claim is true only while the way taken reads the same
unknown.

**The five readers with no reason** (`failing.md`, Readers of a value as
it stands with no reason yet):

| Reader | Kind | Why |
|---|---|---|
| `rules_conversion`, `types/constructors.rs`, `fields_of` | O− | An unknown declared type is `Wrong::FieldCount` where the former takes parameters. A later solution could give a function type. |
| `rules_conversion`, `comparison/questions.rs`, `occurs_as` | O− | An unknown is no occurrence. A solution may make it one. The text does not settle it (§3, as for 13). |
| `rules_use_count`, `replay/compiled.rs`, `waits_on_constant` | F if the replay runs where the block ends | Nothing more is solved there. I did not check where each replay runs. |
| `checker_state`, `roles.rs`, `played_call` | O− | An unknown is no call of a role's member. A solution may make it one. |
| `checker_tokens`, `moves/mend/pieces.rs`, `record_of_cell` | O− | An unknown record type gives no mend. |

**What the 80 do not cover.**

- **The carried waits.** 12 enums carry a wait of their own (`keeps_wait`:
  `Down`, `NotBelow`, `Solving`, `AtLast`, two `Answer`s, `Unproved`,
  `Outcome`, `Opened`, `Written`, `Taken`, `Found`). 103 lines make or
  read their wait variant, 21 of them in `checker_search/src/driver.rs`
  and 18 in `checker_asking/src/unify.rs`. A reader that turns one into
  an answer is in no count.
- **The rules.** `Refusal::Stuck` and `Escape::Waits` appear 95 times in
  the rules' crates: conversion 37, typing 30, use count 18, layout 3,
  rules 6, writer 1. The checker's tidy does not read them. A raw reader
  of a head there is the `as_it_stands` rule's, with 106 marks.
- **The probes.** The walk asks first through 53 calls of `waits_on`, and
  through about 10 probes of its own (`verdict_waits`, `split_waits`,
  `sort_waits`, `fits_wait`, `numeric_waits`, `kind_waits`,
  `held_waits`, `code_waits`, `an_operand_waits`, `walk_waits`). It keeps
  a step by 16 calls of `postpone`. Each probe is a second reader of what
  its rule reads.
- **`Stopping`.** 1,442 functions of the checker's crates return it: the
  walk 569, the tokens 402, asking 179, theories 119, propositions 63,
  goals 42, state 32, search 31, report 5. Any of them can pass a wait
  up, since `?` turns a rule's `Refusal::Stuck` into `Stop::Waits`.

## 2. The 26 fixes against the kinds

The classes are `history.md`'s. The places are the files each diff
touched, named as they are now.

**Answered where they should wait (17).**

| Fix | Where | What it was |
|---|---|---|
| `1c6d69858` | tokens, `address` (now `search/address.rs`, row 60) | O at a place that names a wait: an address read "in doubt". |
| `142148927` | tokens, `address`, `request`, `facts` | O: "not known inside a loop" read in `prove`. |
| `61a41f511` | tokens, `request`, `address`, `facts` | O: the same reading, kept elsewhere. Removed. |
| `ba537df42` | tokens, `sliced` (rows 55 to 57 stand there) | O: pieces whose parts read an unknown read as no. |
| `aef584d45` | checker, `places`, `decide` (rows 15, 17) | O: an unknown head read as "no", and `GoalHead::Waits` mapped to `Undecided`. |
| `207b952e2` | tokens, `called`, `stages` (row 48) | O: a tracked binder whose class waited was made a binder. |
| `25e95fc68` | asking, `token_requests` | K on the wrong question: a request searched where it should wait for its statement. |
| `56ba7294a` | asking, `token_requests`; tokens | K on the wrong question: the same for an unknown in another argument. |
| `9e8f389db` | tokens, `waiting`; checker, `steps` | K on the wrong unknown: kept on one binder, though its answer reads several. |
| `56b16f537` | count `action`, typing `keys` | A raw head read as "no", below the checker. |
| `f9e870a42` | typing (5 files), writer, rules | The same, in eleven rules. |
| `c55114841` | tokens, `proof_casts` | The same, by `weak_head` in the checker. |
| `044cbccc6` | writer, `applied` | The same. |
| `3d83c708b` | count, conversion `kinds` | An obligation dropped where its kind waited. |
| `8a2211fb4` | values, `evaluate` | The machine unfolded a call on an unknown and kept the result. |
| `94190b484` | conversion, `walk` | An arm read as "the same case again", so "no value". |
| `c2d34010b` | checker, `loops`, `steps` | No ask first. The wait was kept by nothing (LUS9003). |

So 6 were O at a place that names a wait. 7 read a value as it stands
below the checker or by a raw head. 3 kept the wait on the wrong
question or the wrong unknown. 1 was a missing ask, the same as the
unkept below.

**Passed up past the last keeper (8).**

| Fix | Where the wait was dropped | What the fix added |
|---|---|---|
| `45ed64e2a` | the rule of a type written asked that its own type is a sort, with no step | `Step::Type` and the probe `sort_waits` |
| `bbdea1e1f` | the rule of a `match` fit the indices past the heads the walk asked | the probe `fits_wait` (row 16) |
| `7a4db8465` | a binding by a pattern read the head alone; the rows read past it, in `statement()` | the probe `split_waits` |
| `5865608b7` | the head of `constant e`'s type asked at once, with no step | an obligation of the count |
| `f855f02ea` | a loop inside a loop read an address bare | a read through `where_it_stands` (row 24) |
| `04ba6503c` | what a statement decides for the rest of its block passed its wait up | the door `decided_for_the_block`, pressed |
| `3caccb6ff` | `failing` gave the attempt up on a wait | `failing` keeps the attempt and passes the wait up (row 45) |
| `78b570d28` | a walk woken by a stage at an end was taken up by no one | the end runs its stages and what they woke until nothing wakes |

**What the 8 have in common.**

- In 5 (`45ed64e2a`, `bbdea1e1f`, `7a4db8465`, `5865608b7`, `f855f02ea`)
  a probe read less than the rule it guarded, or nothing was asked first.
  The rule then met the unknown after it had begun. `steps.rs` says why
  that cannot be kept: "a step waits before its rule begins, never inside
  it".
- The place that dropped the wait was the same each time: a `?` on the
  rule, inside the walk of a part. Nothing between that `?` and the
  statement's door keeps a wait. `check_against` and `infer_meeting`
  only `blame` it, which passes it up until the definition is finishing.
  `failing` passes it up. So it reached `blame_ended`.
- `c2d34010b` has the same shape. `history.md` classes it as `wait`.
- In 1 (`04ba6503c`) a reading the text puts at a boundary had no press.
- In 2 the keeping machinery itself was wrong: the attempt (`3caccb6ff`)
  and the drain at an end (`78b570d28`). The second is no wait passed up.
  It is work kept and never taken up, found later as another error.

**The one reverse (`2b0ba4257`).** `ValueOpen::of` passed a wait up where
the text has the stages read the type as it stands. It is now row 78, F.

## 3. What the text says

**A step waits.** `syntax.md`, Application, Unification: "What reads an
unknown not fixed yet waits for it, and is read once it is fixed, as
where it stands; what still waits on it when the definition ends says
nothing of its own." This is the rule for every reader. It covers the K
rows. It also says the O rows are wrong unless another sentence makes
them an exception. `syntax.md`, Lambdas, says the same of a lambda
("waits for it, as any step waits on an unknown"). `values.md`,
Literals: "A literal whose type is an unknown waits for the end of its
definition".

**Read as it stands.**

- `values.md`, The carried type: "A step that takes a value apart where
  it stands cannot wait". `syntax.md`, Where paths meet, Cycles: such a
  step "does not wait on a part of a loop's head: it keeps it". These
  are rows 24 and 54.
- `tokens.md`, A request that waits: "A request whose type is not known
  yet holds so whatever its type may come to". This is row 80.
- `tokens.md`, Where the search runs: "A binder left out whose type is
  not known where the search runs ... is a request only once its type is
  a token's". This covers rows 48 and 49 (O+), and rows 34 and 51, where
  the search waits.
- `syntax.md`, Unification: a statement's own reading of what it decides
  for the rest of its block, at its end.

**The boundaries where a default is given or a wait is pressed.**

- **A statement's end.** `syntax.md`, Defaults: "A default is put in
  where nothing in the call's statement fixes the binder, once the
  tokens and hypotheses of the statement are found." `syntax.md`, A
  proposition left out: the hypotheses that unify answer in order, and
  "the next is tried". `tokens.md`, Where the search runs: a request
  that mentions an unknown waits for the end of its statement. Rows 75,
  76 and the forces-wait mark `statement_ends`.
- **What a statement decides for the rest of its block.** `syntax.md`,
  Unification: whether a local has a cell, how a binding by a pattern
  takes its value apart, where a write reaches, read where the statement
  ends; what a loop carries, where it begins. An unknown open there is
  LUS2002. These are the 5 marks of `decided_for_the_block`.
- **A claim read.** `tokens.md`, A request that waits: a later request
  "presses it where it stands". Row 72.
- **Where paths meet.** `tokens.md`, A request that waits: "a request on
  it that waits is pressed the same way". `values.md`, The carried type,
  for the decision of a loop's head. Rows 19, 25, and the 6 marks of
  `paths_meet`.
- **A definition's end.** `syntax.md`, Unification: "An equation still
  waiting when the definition ends is LUS2002 for the oldest unknown
  left." `values.md`, Literals: the literals are decided first, then the
  table of instances. Row 38.
- **A part that failed.** `errors.md`, What a run reports: what needs
  more of a failed part than the type it declares "rests on it and is
  not checked". Row 23, and `a_part_failed` in rows 36 and 38.

**Places whose kind the text does not settle.**

- **Rows 13 and 62, and `occurs_as`.** `syntax.md`, `match`, Refinement:
  "its occurrences in the expected type, as written, are read as the
  constructor", and "An occurrence is a name, a path or a value that
  waits". The text does not say whether an unknown is "a value that
  waits".
- **Row 26.** `syntax.md`, What is left out, gives the stages in order:
  decided holes, the table, a fact, a hypothesis, then the default. It
  does not say whether a stage that cannot read its question yet gives
  way to the next, or waits.
- **Rows 61 and 64.** `syntax.md`, Where paths meet, keeps a part "the
  same on every path, by conversion and by Decided equality", and "the
  order in which the paths are met changes nothing". `tokens.md` presses
  a request there. Neither says whether a decision that waits is pressed
  there, or read as "not proved".
- **Row 7.** `tokens.md`, The table of instances, puts an instance in
  the table at its declaration. It does not say what a head that waits
  there is.

## 4. The moves

**What the sources say.**

- **Lean 4** (read). Some 65 places throw a postponement (`tryPostpone`
  27, `tryPostponeIfMVar` 12, `tryPostponeIfNoneOrMVar` 18,
  `tryPostponeIfHasMVars` 5, `throwPostpone` 3). About 6 catch it:
  `elabUsingElabFnsAux`, `observing` (restores and rethrows),
  `resumePostponed`, and 3 in `Do/Basic.lean`. A thrower asks the context
  (`mayPostpone`). When postponing is off, the same code reads the
  expression as it stands. The loop (`synthesizeSyntheticMVars`) turns
  postponing off at a stage of its own, then gives the defaults, then
  reports what is stuck. So no reader decides what a wait means: it
  throws, or the loop has said "as it stands now". A postponement that
  escapes every catch is printed as "internal exception postpone"
  (`CoreM.lean:648`). That is our LUS9003, with no static guarantee.
- **Agda** (read). `patternViolation` has 107 uses, `catchPatternErr` 22,
  `catchConstraint` 16, `noConstraints` 27, `ifBlocked` 43,
  `abortIfBlocked` 27, `postponeTypeCheckingProblem` 12, and
  `ignoreBlocking`, the named reading as it stands, 130. `BlockT` and
  `runBlocked` give a blocked result as `Either Blocker a`. About 14
  readers then turn it into an answer, each at its own site
  (`fromRight (const True)`, `(Right True ==)`). So Agda also lets a
  reader answer for a wait, but through one door, with the `Either` in
  view. `MonadBlock` is a class, and `TCM` is an instance, so the type
  refuses nothing. An uncaught `PatternErr` is
  `panic "uncaught pattern violation"` (`Errors.hs:177`).
- **Idris 2** (read). `delayOnFailure` takes a predicate on the error
  that says which errors mean "wait". It has 12 callers. `retryDelayed'`
  runs again with an error mode.
- **rustc** (read in part). `structurally_resolve_type` has 38 calls in
  10 files. Each names a place where a type "must be known at this
  point", and says E0282 there (`fn_ctxt/_impl.rs:1605`). There are 7
  `deferred_*` lists, and an obligation holds `stalled_on`. The rest of
  the checker reads `is_ty_var()` (29 uses) and takes a path of its own.
- **Norell and Coquand** (read, pp. 1 to 12). Conversion returns its
  unsolved constraints as a value of every judgement (`⇝ C`), never as
  an exception. A term that waits is replaced by a guarded constant that
  computes only once its guard is empty. Checking ends with "yes, no, or
  it might be correct if the meta-variables are instantiated" (§5.1). A
  postponed check is then part of the term, and cannot be lost.
- **The elaboration zoo**, `06-first-class-poly` (read). Postponed checks
  are numbered. `checkEverything` walks every number at the end and
  infers what is still unchecked, as it stands. Nothing is lost because
  the end walks the table.

**What this says of the aim.**

- "Read in one module, by named ways": every source has a few named
  catchers. None has 80 places that each decide. Agda's `runBlocked`
  sites are the nearest to ours, and they are 14.
- "Refused where it is passed up, by type": no source does it. Lean,
  Agda and Idris find an escaped wait at run time, as we do. rustc
  refuses at the place by an error of the program, because it never
  postpones a check.
- Where our design differs: Lean throws and restores. Our steps keep
  their work, so a wait must be met before a rule writes. That is why
  the probes exist, and why the 5 unkept happened.

**Can Rust's types carry it?**

- An error type with no wait in it is easy to write:
  `enum Ended { Reported, Refusal(Refused) }`, with `Ending<T>`,
  `From<Ended> for Stop`, and no `From<Stop> for Ended`. A `?` from
  `Stopping` into `Ending` then does not compile (E0277). The earlier
  model (`close-waits.md`) showed that.
- The question is where to put it. The statement's door was tried, and
  refuted (`close-verify-waits.md`). The end of a statement drains and
  runs the stages, each `Stopping`. The readers of what a statement
  decides run inside parts. A whole statement part cannot be kept: the
  unknowns made inside it die with the attempt.
- **The part is the right line.** A step that waits is postponed and
  returns `Ok` with a placeholder (`steps.rs`, `postpone`). So a wait
  never leaves the walk of a part on purpose. Every part goes through one
  door, `infer_meeting` or `check_against` (`walk/entries.rs`), which
  already blames what leaves it. If that door returns `Ending`, a wait
  that leaves a part is refused there, named. The compiler then lists
  every reader that matched a part's wait, since `Ended` has no such
  variant. That costs 2 signatures and no new attempt. Callers still
  compile, through `From<Ended> for Stop`.
- **One prerequisite.** `part_ends` drains what woke during the part. A
  walk taken up there that waits passes its wait out through
  `take_up_alone` (`outcome.map_err(blame)?`) and `drain_since`. At the
  part's door it would be named at the wrong part. So a woken step must
  answer at its own place first (move 3).
- **What types cannot carry.** The rule after a probe cannot be typed
  "cannot wait". The rules return `Refusal`, which holds `Stuck`, and
  unification solves and then may wait in one pass. To make it "cannot
  wait", either each rule runs in an attempt it gives up on a wait, or
  each rule reads before it writes. The first costs a mark: "a mark costs
  the depth of the walk" (`rules_typing/src/kernel/layer.rs:39`), so an
  attempt for each rule is O(the depth) for each step. That is against
  "the cost follows what is written". The second is refused by
  unification, which interleaves. So the probe stays a second reader.
  The part's door only names where one read less.
- **The whole checker typed.** That means 1,442 functions, and every rule
  called with `?` read through a way. It is not proposed. Beyond the part
  and the drains, its gain is the answering readers, and no type refuses
  them: a reader that answers "no" for a wait has an `Ok` either way.

**The moves**, in the order they can land. Each is whole by itself.

| Move | What it changes | Number it moves | Size | What it leaves |
|---|---|---|---|---|
| 0. A `Refused` holds no wait | `Refused` holds a refusal type with no `Stuck` (`Wrong` or `Differs`). The three arms that say "never a wait" go. | Marks of `waits` 80 → 77 (rows 30, 37, 42). | `checker_state/checker.rs`, `checker_report/blame.rs`, `checker_asking/unify.rs`, and 10 calls of `.refusal()`. Build and tidy. No verdict changes. | Nothing of this kind. |
| 1. The ways | One module of the state, `waited.rs`, beside `Reading`. Its ways: `kept` (K), `none_where_made_since(mark)` (F, checked by the index), `none_on(hole)`, `none_where_failed` (F, checked by `a_part_failed`), `read_again_by(Reader)` (F, the way taken named), `answered_at(Boundary)` (B), `owed(Later)` (O+, the later check named), and `answered_now` (O−). A place calls a way and no longer matches `Stop::Waits`. A way whose reason it can check and finds false passes the wait up. A new tidy rule lists `answered_now`. | Places that name a wait 77 → about 12: 8 ways and 4 representation (maker, `From`, `blame`, `blame_ended`). `answered_now`: 12, and the 4 readers with no reason join it. | One file of about 200 lines. 74 places in about 45 files of 8 crates. The quick run of every program, since a checked reason can now pass a wait up. | The 12 O− rows, now counted: the order design starts there. The 8 "the way taken waits" claims, named and not checked. |
| 2. The woken step answers at its place | Each step taken up where it woke says a wait at its own place, as the part's door does, and does not pass it into the drain: the walk's (`take_up_alone`), the askers' and the stages' (`taken_up`), each said by the drain that takes it up, by one function (`blame.rs`, `wait_said`). `drain_since`'s `take_up` returns an error with no wait, generic, so the state's `unknowns.rs` names no `waited` and no module cycle grows. So do `drain_since`, `part_ends`, `drain` and `drained`, and the drains of the askers (`woken.rs`) and the stages (`stages.rs`). | `Stop::Waits` leaving a drain: 3 drains → 0. | 11 signatures in 4 files (`unknowns.rs`, `walk/steps.rs`, `checker_asking/woken.rs`, `waits/stages.rs`), `wait_said` in `blame.rs`, and 6 callers that handed a drain on as a `Stopping`. The quick run of every program. | A program whose woken walk faulted now says LUS9003 at the walk's place. No accepted program changes: none faults today. |
| 3. A part's door holds no wait | `Ended` and `Ending`. `infer_meeting` and `check_against` return `Ending<Typed>`. At the door, a wait is LUS2002 where the definition is finishing, nothing where a part failed, and otherwise LUS9003 named at the part, with the step. | `blame_ended` sites 5, plus 1 door. Of the 8 unkept: 5 named at their part; `3caccb6ff` refused where `failing`'s value is walked as a part; `7a4db8465` is move 4's and `78b570d28` move 5's. | 3 signatures in `walk/entries.rs` (`infer` with the two). rustc listed 22 places, each a caller that handed the part's result on as a `Stopping`, and no reader that matched a part's wait: rows 5, 6 and 18 are not among them. `failing` keeps its arm for a wait while the three custom walks under it (`labels::label`, the `walk` closure of a binding, `infer_function`) return `Stopping`. The quick run of every program, then the folders of the readers flagged. Needs move 2. | The probes. A rule that reads past its probe still faults, now at its part. The custom walks, until each goes through the door. |
| 4. The statement's door holds no wait | `statement()` and the chain at a statement's end (`ended`, the stages, `chooses`, `take_up_chosen`, `paths::close`, `members_end`) return `Ending`. `blame_ended` loses its wait arm. | Counted, not landed: rustc flags 57 places, of which 35 are the walk of a statement form itself (below, Waits 4's count). Kept on branch `refactor/waits-statement`. | Not landed. The 6 readers at a statement's end are a press each; the 35 are not presses or steps but walks to type in turn. | The 35 walks: each goes through a door of its own, as a part does (move 3), before `blame_ended` can lose its arm. |
| 5. Nothing woken is left | Where a definition ends, each step not `Done` that is left in a queue of what is woken, or kept on an unknown made in the definition that has its value, is a fault named at its place (`unknowns::woken_left`, read in `statement_end/ends.rs`). An entry of a kind is not read: its kind may be the least so far, and what reads it is owed to the block's end, which a driver of the rules cannot tell from a final kind. This is the zoo's `checkEverything`, used as a check. | Woken steps left: found at the end, today 0 known. A walk left in its queue is found (checked by leaving every woken walk there). | One function in `unknowns.rs` and its call in `statement_end/ends.rs`. O(the woken, and the unknowns of the definition with their steps). The quick run of every program. | It finds a lost step. It does not take it up. A wake lost on a final kind (`failing.md`). |
| 6. The carried waits are counted | The tidy's `waits` rule also reads the wait variant of the 12 enums of `keeps_wait`. | 103 lines enter the count; 110 by the time it was written, in 66 items: keep 9, pass 41, answer 16 (4 now, which join the order's design). | `tidy/src/questions.rs`, and the marks. No code of the compiler. | Their readers, counted. |

**Waits 4's count.** The signatures of move 4 changed, with `blame_ended`
taking an error that holds no wait (`Ended`) and the saying of an unkept
wait moved into `wait_said`. rustc then flags 57 places at the first
layer:

- **16 hand-ons.** An `Ending` handed to a caller that takes a
  `Stopping`, or a callee that cannot wait: `new_name` (4), `not_built`
  and `error_found_by` (3), the outcome and the rules' end in
  `statement_ends` (2), `Settled::named`, and in the stages `woken`, a
  report, `Open::at` (a `Wrong` only), `unanswered`, `settle_hypotheses`
  and `answered_where_it_stands`.
- **6 readers at a statement's end, a press each (B).** The text names
  the boundary (`language/syntax.md`, Unification: where a statement
  ends). `places::cells::end` and `root_module::left` (`paths::close`),
  `member_end` (`members_end`), `role_owed` and `root_module::typed` of
  `main` (`statement_ends`), and the stages' `answer_all`, which reads
  `head_of` of a proposition's type.
- **35 inside the statement's walk.** Each is the walk of a statement
  form, or a rule called in one, handing its `Stopping` to the door:
  the binding's declared type (`written_type`, `written_typed`,
  `Declaring::answer`), `module_bound`, `name_bound`, `bind` (2),
  `case_on` and `writes::write` (`blocks/statement.rs`), `binder_cells`
  (`blocks/block.rs`), in `definitions/statement.rs` `module_pattern`,
  `stands_for`, `blamed`, `declare_external`, `crossing::declared`,
  `untyped` of a walk's outcome (4) and a walk's stop returned (5: the
  attributes, a declaration, `declaration_converts`, `define_ahead`),
  the entry of a loop (3, `loops/entry.rs`), `bind_unnamed` (2) and
  `bind_walked` (2), the scrutinee's `part_apart`, `call_with` in a
  tree's row, and the walk of a cycle again (2, `walked_again.rs`). None
  stands at a boundary. Typing one opens the layer under it: this is
  the whole checker typed, which this design does not propose.

So the statement's door is not the next line. A wait leaves a statement
unkept only through these 35 walks, outside every part. The line is
the part's door (move 3), reached by each walk of a statement form: a
form walked as a part (`Typing::part`, `entries.rs`), as the three
custom walks under `failing` would be. Then the 6 presses close the
statement's end, and `blame_ended` loses its wait arm.

**Which of the 26 the moves would have refused or found.**

- Refused by type: `7a4db8465` (move 4), and `3caccb6ff` where the value
  is walked as a part (move 3), not under the three custom walks.
- Found as a fault named at its part, not at the statement's end:
  `45ed64e2a`, `bbdea1e1f`, `5865608b7`, `f855f02ea`, `04ba6503c` and
  `c2d34010b` (move 3).
- Found at its place: `78b570d28` (move 5).
- Made visible as `answered_now`, not refused: the 6 O fixes at a place
  that names a wait, and `2b0ba4257` as `read_again_by`.
- Not reached: the 7 raw readers below the checker (the `as_it_stands`
  rule's) and the 3 that chose the wrong unknown or question.

**The 17 O rows, plainly**, for the order design. Each answers now where
a later solution could answer otherwise:

- **No later check (12).** 3 `hole`, 7 `state_instance`,
  8 `number_expected`, 9 `check_inferred`, 10 `warn_defaults` (a warning
  only), 12 `decided_unless_carried`, 13 `decided_if_read`, 21 and 22
  (termination probes), 26 `from_table`, 55 `edge_of_token`,
  62 `motive_read_off`. Add 4 of the 5 readers with no reason.
- **A later check (5).** 11, 20 (only where a column waited too), 41, 48
  and 49.
- **Where the answer follows the order of the work.** In 8, 9 and 26 the
  first reader fixes the unknown or takes the answer. In 60 the wait is
  dropped where another token answers first.
- **Lean's answer.** The thrower waits, and only the loop, at a stage of
  its own, says "read as it stands now". Here that is: each O− row waits
  (K), and its reading as it stands moves to the boundary the text names
  (B). Where the text names none (rows 7, 13, 26, 62), the text decides
  first.

## 5. What I did not read, and what could make this wrong

**Not read.**

- The 103 lines of the carried waits, beyond counting them.
- The 95 waits in the rules' crates. The 53 `waits_on` calls one by one.
- Each probe against the reads of its rule. I read 5 by their fixes.
- Whether a keeper above a part catches a part's wait on purpose. I found
  none in the walk's K rows (15 and 16 catch inside a form). Move 3's
  type change lists them. If there are some, move 3 turns a wait they
  keep into a fault, and the quick run shows it.
- Where each replay of the count runs. The kind of `waits_on_constant`
  rests on it.
- The O+ checks were read from their reasons and the lines around them.
  I did not follow each to the stage that re-reads.
- From the sources: GHC beyond `Tc/Solver.hs`'s top level. The checkout
  holds only `Tc/Solver`, `Tc/Errors.hs` and a few files; that GHC's
  expected types read an inference hole only once filled I recall, not
  read. Lean's command level beyond `CoreM.lean:648`. The papers of
  de Moura et al. (1505.04324) and Mazzoli and Abel, which
  `close-waits.md` read. Agda's papers past Norell and Coquand.
- The prior designs, `close-waits.md` and `close-verify-waits.md`. I read
  them in full. This design keeps their finding: a statement part cannot
  be kept, since the unknowns made inside it die with it. It moves the
  line to the part, where nothing is kept and a wait is only named.

**What could make it wrong.**

- **The kinds are readings.** An F row whose way taken does not read the
  same unknown is an O. That is 8 rows. Move 1's `read_again_by` names
  the reader, so a review can check each claim.
- **Some K rows answer in part.** Row 60 drops its wait where another
  token answers. Row 20's wait is pressed only where a column also
  waited. Row 24 passes other waits up, to the fault.
- **A legitimate wait out of a part.** `close-verify-waits.md` says
  `statements_and_value` carries a block value's wait up. I read it: it
  reaches `blame_ended` with no keeper between. If some path does keep
  it, move 3 refuses a kept wait.
- **Cost.** Move 3 adds no attempt. Move 1 adds a lookup for each checked
  way. Move 5 is O(the steps kept) once for each definition. If the
  "right structure" is the rule as its own probe, its cost rests on a
  mark in O(1), which the typing layer does not have
  (`layer.rs:39`). This design does not settle that.
- **The text.** Rows 7, 13, 26, 61, 62 and 64 wait on a reading of the
  text, not of the code.

## Left 2: a walk of a statement form goes through a door

Counted again on `fb7fb687a`, since the branch of Waits 4's count is
gone. The two `statement` walks (`blocks/statement.rs`,
`definitions/statement.rs`) typed to return `Ending`: rustc flags 29
places, 2 callers that hand the walk to `ended` and 27 inside. Of the
27, 17 are walks of a form or rules called in one, and 10 hand on an
error said (`new_name`, `error_found_by`, `not_built`), which is
`Stop::Reported` and no wait.

**The door.** `form_walked` (`walk/entries.rs`) runs a form's walk with
its own `Stopping`, and turns what leaves it into `Ended` at the form's
node: a wait is said there (`wait_said`), a refusal and a report pass on
to the statement's root as before. So no error changes its line, and a
wait is said nearer its place. A part's door does more: it opens a
record of events and drains at its end. A statement form has no record
of its own and takes nothing woken at its end beyond what its statement
end takes, so its door is the saying alone.

**The layer under.** Five walks of different kinds through the door:
`module_bound`, `name_bound`, `bind` (a value alone, a loop among them),
the binding by a pattern (`scrutinee_walked` to `case_on`) and `write`.
Each opens 0 places beneath it, since the door keeps the walk's own
type inside. "Typing one opens the layer under it" was true of typing
the walk itself; a door at its call is the line, as for a part.

**A statement of a definition** is one form, walked through one door at
the part it walks first: its value, or its declared type.

**The end of a statement.** `blame_ended` takes `Ended` and has no arm
for a wait; `wait_said` is the one place a wait no place kept is said.
The chain that runs after a statement's walk keeps `Stopping` and says
its wait by `wait_said` at 7 places (`failing.md`, A wait said where a
statement ends). They are not presses yet.
