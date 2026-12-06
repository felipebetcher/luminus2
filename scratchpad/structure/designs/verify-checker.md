# Verification of `checker.md`

## Verdict

1. "The walk stays one crate" survives, but not for the reason given. `Walking` and the 716 items that reach it are not the reason: those counts only say where the context type lives. The reason is the recursion through `check_against`, plus the statement-in-work machinery (`sequence`, `meetings`, `ends`) that every form writes into.
2. The DAG claim fails for the design's own target. With `expression.rs` split as the target says, the eight concept groups form one cycle of 144 item edges and 10 mutual pairs, not 6 pairs and 16 edges. `WALK_ORDER` is also written upside down: `walk` names the forms 128 times.
3. The five-part split of `CheckerState` holds in rough count: 395 of 518 functions, read from the fields. It does not hold in its assignment. 28 methods touch fields of a part other than the one the name table gives them. The design's own example, `declared.constructors`, reads `names` and `program`.
4. The cost section is right: no hot path changes.
5. Still unknown: whether the dispatch should be behind a door of function pointers, as the search design accepts for its own recursion. Nobody measured what that door would cost.

## 1. The claims

1. Knot of 279, cut by six edges: **holds**. `function_cycles.tsv` gives 279 items and cut weight 13 (exact). `function_cuts.tsv` lists the six edges, 3+2+2+2+2+2 places. The knot spans 33 files.
2. 716 of 948 reach `Walking`: **holds** (`free.py`: 232 free). It proves less than it is used for (§6).
3. 435 of 709: **holds** (`walking.py`: `[709, 435, 525]`).
4. 518 / 406 / 282: **partly**. The script reproduces. By fields read through the bodies (`verify-checker/scripts/fields_by_method.py`), it is 395 one-part functions, 90 two-part, 21 three-part and 10 four-part. The table maps methods by name, and 28 are mapped wrong (§3).
5. **Partly.** The struct starts at `checker.rs:791`, but it has 33 fields (796–873), not 34. `statement()` at `:1662` takes `&self` and returns a `Copy`. But `Here` is not a `Copy` read: `statement_facts` is a mutable `StatementFacts`, and 10 functions call `&mut` methods mapped to `here`.
6. **Holds.** See `checker.rs:1526-1545`. `Where::place(&CheckerState)` is at `:2370`, and `place` reads `statement_index` only (`:956`).
7. **Partly.** These are not thin wrappers. `check_against` and `infer_meeting` do four things: `stand_at`, `Typing::part`, `nested`, and `part_ends` with its mark (`expression.rs:143-193`). Those brackets are the walk's interface.
8. **Wrong by one.** `grep` finds 20 files, not 21.
9. **Holds for the script, wrong for the target.** `groups4.py` gives 6 pairs and 16 edges. But the script keeps all of `expression.rs` in `walk`, so edges into `Scrutinee`, `case_on`, `operand`, `project`, `unknown_name` and `lifted_member` are allowed. The target moves those items out. It also drops the 232 data items from the graph and folds `names` into `forms`.
10. **Holds.** Both reruns are byte-identical (`verify-checker/b_patterns.md`, `c_walk_state.md`).

## 2. The numbers

All three assignments reran identically under the unpatched `propose.py`.

My test of the target tree is `verify-checker/scripts/target_groups.py`. It applies the design's line ranges to `expression.rs` (lines 1111–1277 are assigned nowhere in the design; I put them in `walk`). It uses the design's overrides, drops `layer`, and excludes edges into `walk` and `sequence`. The result is one cycle over definitions, forms, loops, meetings, names, operators, patterns and places:

- with the data dropped: 144 edges and 10 mutual pairs, 37 edges on the smaller sides;
- with the data kept: 202 edges and 58 edges on the smaller sides.

The 16 moves of step 2 do not reach a DAG.

## 3. The code after

- **(a) `kind`.** The "before" is real (`rows.rs:672`). The "after" `check.declared.constructors(...)` does not work. `constructors` answers a block of another file from `self.names` and `self.program` (`checker.rs:1286-1297`), which the design puts in `Outside`. It must be a method of `Checker`, or `Declared` must hold a second copy of `names` and `program`.

  "The one function that needs two parts" is also false. These methods cross parts:
  - `may_write`: outside and said;
  - `declare_former` and `declare_constructor`: declared and the scope's `changes` trail;
  - eight `here` methods (`self_type`, `self_value`, `selves_at`, `name_self_*`, `surrounding_*`, `version_with`): they read `surroundings` and `surrounding`, which the design puts in `Scope`;
  - `take_again`, `walk_source_again`, `keep_source`, `renamed`, `clear_renamed` and `holds_found`: they write `cycles`.

  `held` is a memo of instance fields read by the search (`:823-827`). It is not scope.

  The `error` "after" compiles: `&self.here` and `&mut self.said` are disjoint fields. But `say` writes `logs.diagnostics`, so `Logs` must first lose that field.
- **(b)** This is only a rename of import paths. It is better, but the claimed guarantee does not follow (§1.9, §2).
- **(c)** Not code of this crate. It contradicts the typing design (§6).

## 4. The cost

I agree: no hot path changes. `check_against` keeps its direct call. Field projection through the same `Deref` chain costs the same as the accessor at `opt-level = 1`. Splitting `mark` and `back` across parts does the same stores.

## 5. What it leaves out

- **Copy 7 of `copies.md`.** The drain policy is written three times (`steps.rs:281`, `asking/woken.rs:66`, `tokens/stages.rs:59`). The design moves `drain` into `walk/steps.rs` and does not answer the copy. The search design does: one generic `drain_since`.
- **Copy 5.** The role's former is compared by hand in `expression.rs`. The copy is not addressed.
- **Classes of fixes in `history.md`.** The most common classes in `luminus_checker` are "unkept" (a wait passed up that no step keeps: `45ed64e2a`, `bbdea1e1f`, `04ba6503c`, `7a4db8465`, `78b570d28`) and "order". A module tree changes neither. `steps.rs`, `statements.rs` and `ends.rs` have the highest fix density in the crate, and the design only moves them.
- **The `writes.rs` ↔ `luminus_count/replay.rs` coupling.** The meaning of an event lives in no type. It is untouched.
- **Duplicated paths in the tree.** `waits.rs` is listed under both `walk/` and `loops/`, and there are two `block.rs` files. `crossing.rs` and `actions.rs`, which the search design sends here, are missing from the tree.

## 6. Against the others

- **`contexts.md`.** It deletes the chain, `Reaches` and `layer!`, and moves the root `Checker` up to `luminus_checker`. This design keeps `Checker` in `checker_state` and relies on "the same `Deref` chain" (§6). Its parts are `Said` and `Outside`; contexts names `saying`, `roles` and `instances` and keeps `index`. The target can be written with views: each of the five parts is a "kept" state. But the cross-part methods above become lenders. Its `Checker` and `error` must move to the root that contexts defines.
- **`typing.md`.** There, `path_index` lines 120–607 and 719–800 go to `luminus_count::paths`, the checker keeps `spent`, `asked` and `later`, and "the index stays in `CheckerState`". This design removes `index` and sends `spent` into the count. Both cannot hold.
- **`search.md`.** It routes its recursion through a door of two function pointers to split its crate. This design rejects the same door for the walk, without a count.
- **`conversion.md`.** It names a private struct `Walking` in `types/walk.rs`. That is one name used two ways.

## 7. Where it is too timid

The one-crate conclusion is argued from `Walking`. Removing the layer struct, as `contexts.md` does, would not change it.

I tested a bolder patterns crate that also takes `match_`, `match_on`, `case_on` and `Scrutinee` (`verify-checker/patterns_whole.md`). It still cycles, at 20 pairs. All 20 are the dispatch and `ends` naming patterns. Patterns in turn names 58 checker items besides `Walking`: `ends`, `meetings`, `writes`, `loops`, `labels`, `cells` and `call`.

So the honest reason for one crate is that every form writes into the shared statement in work. The bolder cut would be:

1. A crate for the statement in work (`sequence` with `meetings`), below the forms.
2. `check_against`'s call to `check_form` behind a function pointer set once, as search does.

That cut should be counted, with the instruction count of the test profile, before it is rejected. Inside the crate, the bolder module move is to split `CheckerState` by its fields, not by method names. That gives at least a sixth part: termination's `cycles` and the sources it keeps.
