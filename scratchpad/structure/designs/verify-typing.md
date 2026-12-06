# Verification of `typing.md`

## Verdict

The knot cut holds exactly: dropping `Quote::restrict → give_entry` leaves 39 (`forms`) + 30 (`quote`), and the edge is a static call-graph artifact, since `restrict` only ever passes `Showing::of_type`. The wall at `typed.rs` holds in part. The 21 rows are right, but 2 of them are writes (`brackets.rs:666`, `forms.rs:2389`), and the makers stay `pub(crate)`, so 36 files can still mint a `Typed`. The count's tiers hold as run, but the 18-module cycle is held by more than the 153 pairs listed, and `Replaying` needs about twice the methods shown. The four-crate split is wrong on its own evidence. It opens the seals of `GoesOn`/`Parts`/`Closing`/`SplitKind`/`Way` (28 `Sealed` impls move out), it exposes `filled`, and it leaves `owed` → `shown` → `read_at` going upward. "The writer has no maker door, so the compiler keeps it" becomes false. Unknown: the run-time cost. At `opt-level = 1` with incremental and 256 codegen units, calls between modules are mostly not inlined today either, so the split may cost nothing there.

## 1. The claims

1. **Holds.** `knotcut.py` gives 103 before, then 39 `forms` + 30 `quote` (+3 `holds`, +2 `termination`, both unchanged).
2. **Holds.** `quote.rs:1631` passes `of_type`. `writer/writes.rs:219` is the only non-test `nothing()`. `luminus_rules/tests/rules.rs` has 17 more calls.
3. **Partly.** The fields are `pub(crate)` (`typed.rs:107-163`), and the only literal is `typed.rs:219`. The facts give 13 rows for `Typed` and 8 for `Made`, in 6 files (binders, brackets, declarations, entries, forms, writes). But `brackets.rs:666` (`typed.made.logged = …`) and `forms.rs:2389` (`typed.made.frame = …`) write. `writes.rs:404` reads the `value` cache. So the after needs two setters, and "36 files → 1" is true only of field writes, not of who mints.
4. **Holds.** There is no `typed` in `for_rules.rs`. `inferred` (`:231`) only reclassifies an existing `Typed`. `check_term` returns one the driver made.
5. **Holds.** `Driver`, `Reads`, `Layer`, `Nesting`, `Parts`, `GoesOn`, `SplitKind`, `Closing` and `Way` name no door. No test exists. Note that `Driver::check` hands out `&mut Typing` whole, so condition 1 (no `pub` inherent maker) is what carries the wall.
6. **Partly.** No manifest test checks rule crates (`structure.rs:4086` checks syntax only). But `luminus_checker → luminus_levels` is sanctioned by `architecture.md:28`, so it does not "already break" a rule that is written anywhere.
7. **Holds as run** (854/50/273/159, 2 up, both `log`). The tiering is partly tautological: "data" is defined as not naming `Counting`.
8. **Holds**, at `replay.rs:416-430` and `:654-658`.
9. **Partly.** I reproduced 63 upward pairs and 58 refused impls, but only 35 are `InAttempt`, not 36. The classes add to 61, not 63: there are 16 door pairs (12 methods), not 13, and 10 `Closed`/`Decided` pairs, not 11. See §2 for the larger problem.
10. **Holds.** In `path_index.rs` 120-607 and 719-800, every `check.` call is a log view (`log_*`, `logged*`, `record_*`). `binders.rs:1237` → `main_entered` (`main_type.rs:96`).

## 2. The numbers

Outputs are in `/tmp/luminus-design/verify-typing/`.

- **The repo's `propose.py` cannot read this assignment.** It ignores the `@file:lo-hi` lines (19 lines "match no item"; 1,400 items move, not 1,569; 52 refused). The design used `scripts/propose_ranges.py`, a copy that adds range assignment and hard-codes `HERE`. With that copy my output is identical to `split_v4.md`.
- **`split_v4.txt` is not the table's target.** It puts `writer::applied` in forms, `writes`/`proof`/`layer` in finished, and `rule_stands` in rules: it has no writer crate. Measured as the table states it (`split_table.txt`, writer its own crate), `upward2.py` gives 31 pairs, not 63, because the 32 `Writing` pairs vanish.
- **The design quotes `upward2.py` (63) and never the tool's exact cut.** `propose_ranges` reports a minimum cut of 102 pairs for v4 and 66 for the table's assignment. `typing → forms` is 46 there against 20 in `upward2`, because `upward2` drops module-level `use` owners: `forms` → `cell_views::ViewPart`, `cells::CutPart`.
- **Count modules.** `modscc.py` on `count_modules_target.txt` is still 18 modules. Edges the design's §3 list misses:
  - `vocabulary → log_storage` (7);
  - `replay::* → constant` (28), `→ logging` (18), `→ matching` (4), `→ actions` (2);
  - `replay::* → layer` is about 158, not 133;
  - `layer → setting` (1).

  The analyses call 25 distinct methods (`grep check\. replay/*.rs`): `state`, `held`, `record`, `parameter`, `next_binder`, `give`, `evaluating`, `demanded`, `judge_each`, `has_layout`, `layout_member`, `known_applied`, `applied_constructor`, `constant_whole`, `among` and others are not in `Replaying`. "0 cycles" is unproven.

## 3. The code after

- **4.1.** The before is real (`entries.rs:371-404`). The after compiles inside one crate. Across crates, `give_checked` needs `open_entry`, `filled`, `refined_as`, `recheck_at_end` and the whole of `read_where_it_stood`. `filled` writes an entry with no check, which is a new door worse than a maker. It also misses `owed.rs:356` (kernel), which calls `shown` → `read_at` → driver at the block's end. A better cut keeps `filled` private and turns the upward calls into one stated need:
  ```rust
  // kernel
  pub trait ChecksTerms { fn shown<'s>(check: &mut Typing<'s>, v: Term, e: Environment, t: Value) -> Rule<Option<Unknown>>; }
  pub(crate) fn give_checked<C: ChecksTerms>(&mut self, u: Unknown, v: Inferable) -> Result<(), Refusal>
  ```
  With one impl (in finished) the dispatch is static. `owed` takes the same `C`.
- **4.2.** This is right, but it needs `set_logged` and `set_frame` (or `frame` computed in `typed`). As it stands it is only different for minting: `Typing::typed` stays callable from 36 files.
- **4.3.** It compiles: one impl, static dispatch. The trait list is half written (§2).
- **4.5.** "One **sealed** kernel trait" implemented in `luminus_forms` cannot be written: a sealed trait's impls must be in its crate. The same holds for today's `waiting::sealed::Sealed` (`waiting.rs:342`, `pub(crate) mod`). 28 `impl Sealed` sit in modules that move out (cells 8, binders 4, matching 4, join 3, …). They would all have to become `pub`, which unseals `GoesOn`, the very seal `luminus_typing/CLAUDE.md` names. Associated `Part`/`Next` types do cover the varied signatures (`Typed`, `Motive`, `Option<Value>`, `BranchPart`).

## 4. The cost

I agree that moves 1-8 touch no hot path. The new accessors on `Typed<C>` are generic, so callers instantiate them. For move 9, the profile is `opt-level = 1` with incremental (`compiler/Cargo.toml:52`). Non-`#[inline]` functions are already not inlined across codegen units, and `forms.rs` → `typed.rs` already crosses one. So the crate boundary likely adds little. The gate is the seal, not instructions. Not measured.

## 5. What it leaves out

- `copies.md` #1 (the meaning of path events, read in two places). Moving the index into the count puts the two copies side by side, but they stay two. The design says so in §9, unsettled.
- `copies.md` #8 (`compiled.rs` re-reads `EnterConstant`/`EnterSubject` because the `Analysis` hooks do not pass the standing entered). The redesign of `Analysis` is exactly where this would be fixed, and it is not.
- `copies.md` #2 (`escaped` in the writer and in the checker).
- `history.md`: the writer has the highest fix density (3.6 per thousand lines). The design removes `Writing` but says nothing of the writer's defects. Nor does it address the co-change of `checker/writes.rs` with `count/replay.rs` (events written in one place, given their meaning in another).

## 6. Against the others

- **`contexts.md`.** It removes the chain, `CHAIN` and all five `for_rules.rs`, and allows needs-traits only for `Driver`/`Nesting`/`Aside`/`Reads`. Typing keeps the chain (6 → 5 links), adds 3 doors, and adds `Replaying`, a one-impl needs-trait that contexts would write as a view. Typing's whole wall (conditions 1-4) is phrased in door traits. Under contexts it must be restated as the visibility of view methods. The target can be written with views, but §3's wall section and the facade's "exports no door" must be rewritten.
- **`checker.md:38,192`** moves all of `path_index.rs` to the count. Typing keeps about 370 lines in the checker. These two must be settled together.
- **`conversion.md:66`** puts `luminus_layout` under count (`replay::compiled` names `layout::Laying`) and renames `luminus_work` to `luminus_block_in_work`. Typing's count dependencies list neither.
- **`surroundings.md`** moves `structure.rs` lists into `luminus_tidy`. Typing adds two new tests to `structure.rs`.

## 7. Where it is too timid, and the four-crate question

The division by concept (kernel, cells, forms, finished) is right as **modules**. With the writer separate, only 31 pairs go up, mostly door forwarders and `decided::Closed`. As **crates** it is wrong, not merely cautious:

- It trades guarantees the types give today for tests: the makers, `filled`, and the five sealed step traits.
- It leaves `owed → shown` going upward.
- It falsifies the design's own reason for keeping the writer a crate.

The bolder and sound cut:
- Do moves 1-8, and lay out typing as `kernel/`, `cells/`, `forms/`, `finished/` directories in one crate now.
- Enforce module order with the fact base: `tools/structure` resolves method calls, which refutes §8's "a text test cannot see it", though only outside `cargo test`.
- Make the kernel → finished edges stated needs (`ChecksTerms` above).
- Reopen crates only if the makers can be carried by a type, for example a `Maker<'_>` token only the kernel mints and lends into rule code. That is untested here.
