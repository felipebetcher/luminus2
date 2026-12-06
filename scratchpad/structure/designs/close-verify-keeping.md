# Verification of `close-keeping.md`

## 7. Verdict: closed with changes

The mark-and-count design is sound. Every count and run I repeated came out the same: 25 lists, the scopes, 49/30, the certificate in three homes, 47 items made `pub`, and the `Levels` model. But it does not keep every rule as strongly as the lists do. Module marks and per-rule pooling let a mark move or widen with no change to the count. Deleting `LAYERS` leaves `HANDED_CODE` without its reach. `TABLES` loses its second look. The group wall as written refuses today's cli. The refusal of every ratchet over `tools/structure` is half right and half timid.

Changes, one line each:
1. Count module marks (`//!`) in a row of their own. Allow them only for rules that are keyed by module today (`AS_IT_STANDS_MODULES`, `RAW_CONSTRUCTOR_NUMBERS`, `ORIGIN_READERS`).
2. A mark excuses the matches inside the span of the item directly below it, whatever that item is (a macro call or an `impl` included). This replaces today's 15 places keyed as "the module".
3. Count `decides`, `asks` and `mentions_role` per argument (question or role) and group, not per rule.
4. Replace `LAYERS` by a derived set: the types a driver reaches from the facade, meaning re-exports plus the return types of the facade's `pub fn`s.
5. `TABLES` (and `CONSTANTS`) become counted marks, not doc lines. Scan every `Map`/`Set`/`Keyed` field of the checker group, not 11 named structs.
6. Keep the scope of `ORIGIN_READERS` derived from "depends on the reduced form", not from groups.
7. Restate the wall: run → base, syntax and source freely, rules and checker only through facades. Then `luminus_cli → luminus_names` (`check.rs:63`) must go through `luminus_checker`. Say whether dev-dependencies are walled.
8. List the opt-ins in `rules.rs`, not only in each `lib.rs`. A crate with no marks can drop its opt-in today with no count changing.
9. Rename the proposed view: `LevelsKept` already names `luminus_levels::recorded::LevelsKept`, which conversion imports (`layer.rs:13, 80`).
10. `luminus_checker_tokens` becomes `luminus_token_search`, as `close-walk.md` decided.
11. Add a phase-close ratchet on three measures over the fact base, pinned and raised only by an edit.

## 1. The claims

1. 25 consts, with the counts given: **holds**. I reran `count.py`, and the output is identical.
2. 6 scope strings and 7 inline scopes: **holds** (`structure.rs:2479, 3547, 3570, 3931, 4170, 4578-4588, 5390`).
3. 49 in the rules and 30 in the checker; 11 crates: **holds**. My count by crate: conversion 18, typing 19, count 8, rules 2, writer 2; checker 11, asking 8, search 4, tokens 7.
4. rustc's tidy: **holds** (`style.rs:16-17`, `ui_tests.rs:12-15`). One correction: `issues.txt` is itself a list keyed by path that may only shrink. rustc's own ratchet keeps paths.
5. rustc's per-crate scope: **holds** (`cargo.rs:1380`, `rustc_data_structures/src/lib.rs:12`). But rustc's scope is opt-out: every compiler crate is covered by default. The closing turns it into opt-in.
6. The certificate's imports: **holds** (`luminus_work/src/certificate.rs:65-66`).
7. Certificate in `luminus_terms`: **holds**. I reran `propose.py` on all three assignments, and the outputs are identical to the closing's. `luminus_decide` names only `reach` and `Reach` of the rules (`search.rs:609, 833`), so the edge from decide to the rules goes.
8. 47 items made `pub`, 39 of them in `reading`: **holds** (reran with the patched copy). The patch only splits at the first space.
9. The work between the reads touches only the block in work: **holds**. `work()` and `state()` both come from `below` (`luminus_work/src/for_rules.rs:31-49`). `sort_written` also reads `state().region()`, which is still `below`.
10. The cli is the only crate outside the checker that depends on decide, and only its tests use it: **holds** (`tests/depth.rs`, `tests/structure.rs`).

Not among the claims, and **wrong**: "16 uses in 6 files" for conversion's `AsItStands`. The facade re-exports it (`luminus_rules/src/lib.rs:49`), and the checker matches on it (`luminus_checker_asking/src/heads.rs:112, 538-578`). There is also a third `AsItStands`, `shapes::Stands::AsItStands`. The rename stands, but it reaches the facade and the checker.

## 2. Models and runs

`levels.rs` compiles with `rustc --edition 2024` and prints `ok 24`. It models the real borrow shape of `fact`, `path_named` and `rests_on_unstated` (`level.rs:72-97, 204-226`). It does not model `sort_written`'s loop over `state().region().parts(found)` while writing `kept`. That loop is also a disjoint borrow, so it would compile too. The closing ran no compiler program, and needed none.

## Eight lists at random (seed 20261206)

| List | After | As strong? | A break that passes after and fails today |
|---|---|---|---|
| `LAYERS` | "gone with the chain" | **No** | `HANDED_CODE`'s test uses it for reach (`structure.rs:4612`). Take a view type the facade returns but does not `pub use`, and give it `pub fn f(&mut self, g: impl FnMut(..))`. Today the test refuses it, because `Converting` is in `LAYERS`. After, nothing scans it. |
| `DECIDERS` | patterns kept, places become marks | **Partly** | (a) 15 places are "X.rs the module", for example `convert.rs` for `type_of_waiting(` and `checker.rs` for `Leaves for `. As `//!` marks, they excuse every function the file will ever hold. (b) The count is per rule, so one site can leave question A and another join question B with the total unchanged. |
| `AS_IT_STANDS_MODULES` | module marks | **No, through the count** | Replace three item marks in a typing module with one module mark, then add two new item marks in the rules group. The count is unchanged. Remove the three item marks alone and the count falls, so it reads as progress while the excuse widens. |
| `TABLES` | `///` opens "Keeps:"/"No answer:" | **No** | A new checker table with `/// Keeps: nothing.` needs no edit of any reviewed file. Today it needs an entry in `structure.rs`. The 11 struct names the scan reads are themselves a list, and the chain's removal renames them. |
| `RAW_CONSTRUCTOR_NUMBERS` | 4 module marks | Yes | It is keyed by file today too. A swap is visible in the code diff alone. |
| `RANKS` | `///` of `Ranks` | Yes | It is a reason, not a rule. |
| `READ_THE_REDUCED_FORM` | the group wall | **Stronger** for a new checker crate. Equal on transitivity, since both check only direct dependencies. | But the wall as written refuses today's `luminus_cli → luminus_names`, so move 2 does not pass by itself. |
| `ORIGIN_READERS` | 3 marks | **Partly** | Its scope today is derived from the dependency on the reduced form (`structure.rs:4135-4142`). The closing gives no scope. If the scope is by group, a new source-group crate that reads `.origin()` escapes. |

**Moving a mark without changing the count.** Within one rule and group:
- a swap (drop a legitimate place, add another);
- a move between questions;
- a module mark that replaces item marks (the count even goes down);
- a mark above an `impl` (undefined);
- dropping an opt-in or changing a group, for a crate that has no marks.

The swap is visible in the code diff, as it was in the list's diff. The others are not seen. Changes 1-3 and 8 close them.

## 3. Where the design breaks in the real code

1. `HANDED_CODE` after `LAYERS` is deleted (above): change 4.
2. Today's 15 "the module" places in `DECIDERS`: change 2.
3. The wall against the 24 manifests. All edges pass except run → non-facade: cli → names, syntax and reduced, and the dev-dependency on decide. Change 7.

No program changes its verdict. That holds: the tidy reads no compiler path.

## 4. Fixes refused

The closing claims none, and I agree. I sampled `57a7b37c0`, `830ea9ac7` and `6c4707962` (a2/a1, second readers). None touched a list, and none matched a pattern that existed then. `ad1d9d937` only reworded a reason. A change of tooling is not a fix of the compiler.

## 5. Cost

I agree. The tidy is O(bytes) over the text and needs no build of the 21 crates. The view is three references per question, with no allocation, no `dyn` and no `RefCell`. Nothing was measured, but `fact` makes the view once, where it read two `Option`s before.

## 6. Open points

- **False matches when `DECIDERS` widens: closed.** The checker group adds `luminus_names` (0 hits) and `luminus_decide`: 2 hits, both `.is_whole(` on a rational (`bounded.rs:87`, `search.rs:357`). Narrow the pattern, or mark the two sites. Names adds 0 hits to the other checker-scoped tests (`Err(_)`, `Value::sort(`, wait enums).
- **The 13 raw readers going to `Settled`:** they are rightly kept apart as fixes.
- **Missing from the list:** the `WALK_ORDER` mark must check the edges between modules by text. The closing does not say how. close-walk used the fact base for its DAG.

## The ratchet: half right, half timid

Right: the tidy, run on every commit, must not wait for the nightly fact base. Timid:
- "A legitimate rule would be refused" is answered by the closing's own mechanism, a pin raised by an edit with a reason.
- Root `CLAUDE.md` says "A count past what a change should cost is the finding".
- The fact base costs about 15 s and 1.8 GB to index (`tools/structure/CLAUDE.md`). That is fine once, at phase close.

Pin per crate:
- the module cycles of the crates the designs make DAGs (the checker's walk);
- the size of the item knot outside conversion;
- the `pub` items no other crate names (`public_items.tsv`).

Conversion's knot can be pinned at its size, not refused.

## Crate names against the other files

The table agrees with conversion.md (`luminus_layout`, `luminus_block_in_work`), with search.md (`luminus_proof_goals`, `luminus_decided_theories`, `luminus_library_propositions`) and with typing staying one crate. It conflicts with `close-walk.md:5,127`, which names the tokens crate `luminus_token_search`. The closing keeps `luminus_checker_tokens`, which also breaks its own rule that the group is not part of a name. The same holds, less sharply, for `luminus_checker_state`, `luminus_checker_report` and `luminus_checker_asking`.

Working files: `/tmp/luminus-design/close-verify-keeping/`.
