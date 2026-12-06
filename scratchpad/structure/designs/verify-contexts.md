# Verification of `contexts.md` (views in place of the chain)

## Verdict

Views compile for every pattern I tried. That includes a rule that calls down and is called back through `Driver`, `nested`, `over_binders` and a setting, and a checker attempt around a bracket. In a model of `turn_steps` built as the dev profile builds it, views cost no instructions. The design must change in four places. Conversion's view needs `&mut` work, not `&`. The checkpoint belongs to the typing view, not to `Check`. `Attempt` is the whole of `CheckerLayer` and stays generic. Typing's reach does not shrink. Still unknown: whether the checker gains anything from views, since 716 of its 948 items take the whole root. Also unknown: the real instruction count, which no one has measured. Every other design assumes the chain, so none of their "callers unchanged" claims survive this one.

## 1. The claims

1. **Holds.** The five files hold 29+109+155+74+8 = 375 `fn`, in 1,873 lines.
2. **Holds.** There are 484 `evaluating(|` closures and 20 split-helper calls.
3. **Partly.** I get the same per-field counts. But `Work.work` and `Work.state` are each named by 2 modules only because everyone reaches them through `state_mut()`. The count measures names, not access.
4. **Holds as a number** (4 pairs; rerun identical, `verify-contexts/field_type.md`). **Misleading as an argument.** The assignment moves `impl Counting` verbatim. `field_type` calls only conversion, through `Deref`, so today it can become `impl Converting` with no views at all.
5. **Partly.** My query (`verify-contexts/pinned.py`) gives 173 (25/93/16/39), not 169. "Free to move" is also true today, by retargeting the impl to a lower ring.
6. **Could not check.** I did not load `knots.pickle`.
7. **Partly.** The reading of `local_type` holds (`shape.rs:955-957`). "Six dereferences" is wrong: `door.tsv` puts `Typing` at depth 7 from `Walking` and `Work` at depth 10.
8. **Holds**, within a line or two. It leaves out that `rustc_hir_typeck` itself keeps a `Deref` chain: `FnCtxt` → `TypeckRootCtxt` → `InferCtxt` (`fn_ctxt/mod.rs:214`, `typeck_root_ctxt.rs:75`). It also misses the real precedent for views. `InferCtxtInner` keeps its tables side by side and lends `TypeVariableTable { storage: &mut, undo_log: &mut }` per call, through `#[inline]` lenders (`rustc_infer/src/infer/mod.rs:211-222`, `type_variable.rs:87`).
9. **Holds.** One correction: rust-analyzer passes the whole `&mut InferenceContext`. That is a root with named fields, not views.
10. **Holds** (`records.rs:155`, 132-145 against 270-286, `Cargo.toml:52-53`). Neither fix needs views.

## 2. The numbers

`propose.py field_type.txt` gives the same result: 4 pairs and 1 refused impl. The designer used no patched tool.

## 3. The code after

**`turn_steps`.** The "before" is the real code, abridged. The "after" has the right shape, but `work: &'c Work` is wrong. Conversion writes `Work`:
- `stated_row` writes `rows_asked` (`known.rs:472,506`);
- `site_made` writes `sites_made` (`sites.rs:20`).

The field must be `&'c mut`. Hoisting `shortcuts` out of the loop is sound, since the limits do not change inside it.

**`projection`.** It compiles in my probe (`verify-contexts/borrows/rules.rs`), and the reordering is safe. But a lender method borrows the whole view. So holding `&mut self.kept.x` across `self.converting()` is refused (E0499, `borrows/lender.rs`), while building the view in place is accepted. The 20 helper calls today are a lower bound on this friction, not a measure of it. Expect a lender macro.

**`field_written`.** It is correct, but it takes the root, so it shows names and no boundary.

**Reach.** The `Typing` view must hold every lower part in order to lend lower views. So "fields a typing rule can write" stays at 29, not "those its view names". Only concepts that sit beside one another gain.

**Privacy.** `Check`'s private fields plus `pub(crate)` view fields refuse a driver that reaches `writer` (E0616, `borrows/refused.rs`). A view held across a bracket is refused too (E0499).

## 4. The cost

The model is in `verify-contexts/views/`. I built it with `rustc` alone, using `opt-level=1`, incremental and 256 units, as Cargo's dev profile does. I counted instructions retired over 10⁷ turns:

| | chain | views |
|---|---|---|
| as the code is | 127 per turn | 107 per turn |
| `#[inline]` on `work_for_rules{,_mut}` | 106 | 107 |

Incremental builds turn off rustc's automatic cross-crate inlining (`cross_crate_inline.rs:83-87`). The two forwarders in `luminus_work/src/for_rules.rs:152-157` have no `#[inline]`, so each `state_mut()` is a real call (12 call sites in the model loop). Views are therefore neutral. Today's gap closes with two attributes, and that can be measured on the real suites now. This is a model, not the compiler.

## 5. What it leaves out

**Checkpoint.** Code holding only `Writing` or `Typing` calls `checkpoint` and `rollback`: `writer/proof.rs` (7 calls), `writer/writes.rs` (11), `typing/entries.rs` (4). So it must be a method of the typing view, which holds every rules part. It cannot be `Check::checkpoint`. The flat mark must also keep by hand the order that nesting gave for free:
1. typing, then count;
2. the region rolled back together with conversion's memos;
3. the memos;
4. work last.

rustc has a simpler answer: one undo log shared by the side-by-side tables (`snapshot/mod.rs:48-69`).

**`Attempt`.** It must also carry `set_aside`/`bring_back` (`Parts`), `start_statement`, `computed_value` and `read_goal_head`. The 24 generic functions stay generic: `attempt`, `failing`, `where_it_stands` and the rest.

**Moves.** Step 2 needs `Work` split into writer, machine and the rest before conversion's view exists. A `&mut Work` cannot coexist with `&mut` to its `state`. Move that split into step 1.

**Copies.** Copies 3 (the goal-head loop) and 7 (`drain_since`) in `copies.md` are "a view of another shape". `HoldsConverting` and `Attempt` would make each one function, but the design does not claim them. Copy 4 (`holds_unknown` reached through the chain) is answered only implicitly. `field_setting!` is still open.

## 6. Against the others

- **conversion.md** keeps `Converting { below, … }` and routes layout through `ConvertingForRules`, which this design deletes.
- **typing.md** guards its makers against the `Deref` chain with door traits and a new `structure.rs` rule. It adds `Replaying: ConvertingLayer`, which this design deletes.
- **checker.md** keeps `Walking`, the `Deref` chain and the `CHAIN` test.
- **search.md** relies on "Deref coercion keeps every caller". It names a function-pointer door `Driver`, the same name as typing's `Driver`.
- **surroundings.md** derives `CHAIN` from the manifests.
- **base.md** has no conflict.

Every one of those targets can be written with views: each `&mut Layer` becomes a view or the root. But their "no caller changes" counts then fail, and the order of the moves must be agreed.

## 7. Where it is too timid

**The checker.** 716 of 948 items take the whole walk, so views there are names only. The bolder cut is rust-analyzer's: one root with a named field per concept, in the bottom crate, taken concretely by every checker crate. That removes `Attempt`'s generics, the 24 generic functions and `layer!`.

I tested its first step: moving the concept state types down (`verify-contexts/checker_state_down.md`). It leaves a 19-pair cycle, every pair a data type those states hold (`Fuel`, `Front`, `Head`, `Cell`, `Written`, …), and 10 refused impls. The closure of that data would have to move too. My iteration did not converge, so the result is open.

**The rules.** Use one undo log in place of a mark per part for each view. Write the lenders as rustc does, `#[inline]`.
