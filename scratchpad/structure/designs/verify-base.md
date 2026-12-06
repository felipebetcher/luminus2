# Verification of `base.md`

Read on `1aa94326d`. Working files: `/tmp/luminus-design/verify-base/`. I ran no cargo command. To check whether the design compiles and inlines, I compiled two small model files with `rustc` alone, in `verify-base/demo/`, at `-C opt-level=1` with incremental on, as the dev profile builds.

## Verdict

The crate verdict holds: every `propose.py` number reproduces, and the generic `ValueForm<Waiting, Unforced>` compiles. In the model it stays 8 bytes and keeps `Copy`, `Ord` and `Hash`, and a match by value may leave out the empty arms. Three claims must change. About 13 of the "about 40" raw readers are unlisted reads; the other 27 already have an entry or only construct a value. Only 97 of the 178 "lists that guard nothing" are one-variant views; the other 81 are decisions that need their full list. "Rocq's guarantee without its cost" is wrong. The cost claim holds only if `settled`, `Deref` and the kept decisions are marked `#[inline]`, because shared generics turn them into calls across crates. Still open: the contradiction with `surroundings.md` on whether `AS_IT_STANDS` grows or shrinks, and the 11 modules of conversion that the design calls "listed already" but that are not.

## 1. The claims

1. **Holds.** The enum is at `value.rs:121`, and the size assert is at `:143`.
2. **Holds.** `weak_head.rs:235`, the 15 views at `value.rs:230-574`, the forwarders at `weak_head.rs:275-376`. The macro in 4a leaves out the `unknown` and `suspended` views, which have 6 callers. The generic impl can keep them.
3. **Holds.** `structure.rs:3544-3566` scans 11 crates for the text `.as_it_stands()`, and no list scans `Value::` patterns.
4. **Partly.** The script reproduces 40 functions, 26 files and 281 lines. Of the 40:
   - 10 are listed by name in `AS_IT_STANDS`, `known` among them (`structure.rs:3297`);
   - 5 are in `shape.rs`, which is listed whole;
   - about 12 only construct a value or compare with one, for example `records.rs` `field_of` and `constant.rs` `subject_value`.

   About 13 are unlisted reads. The design's own example in 4b, `action.rs` `known`, is already listed, with a reason that covers its unknown arm. So the first point of section 9 is already settled.
5. **Partly.** 178 arms on 2,375 lines, and 61 arms on 747 lines in the four base crates, both reproduce. My script `view_arms.py` splits them: 97 sit in a match with one other arm (views), and 81 in a match with several (decisions). Examples: `ends.rs:404-415` and `operators.rs:299-311`. A decision has no `if let` form, so `_ => None` would drop a real guard.
6. **Holds.** 510 items, 131 to become `pub`, 2 pairs, 0 impls refused. The patched tool changes three things: it splits a line once (so paths may hold spaces), it keeps every item key of a path, and its folder is hard-coded. Three lines match no item: the fields of `ConstructorShape`.
7. **Holds.** `bymodule.py luminus_values` gives a knot of 21 in `value.rs` and 19 in `evaluate.rs`.
8. **Holds.** In `facts.sqlite`, `value` names `evaluate` through `ConstructorShape`, `is_whole` and the six methods of the `impl State`, and nothing else.
9. **Holds.** One cycle of 12 modules, a cut of 69 pairs, 3 impls refused.
10. **Holds, with small drift.** The rustc, Rocq, Lean, Agda and rust-analyzer lines are as cited. My counts: Rocq's `Unsafe` is 212 lines in 55 files, `ignoreBlocking` 130, `structurally_resolve_type` 54, `TyKind::Infer` 77.

## 2. The numbers

Rerun into `verify-base/evaluation_split.md` and `terms_modules.md`. They are identical. The original `propose.py` refuses the split file at line 11 (a path with spaces), so the patch is needed and does nothing else.

## 3. The code after

- **4a compiles,** checked on the model `demo/values.rs`. Three corrections:
  - **A match behind a reference must still list the waits.** `match **settled` through `Deref` fails with E0004: `Unknown(_)` and `Suspended(_)` are not covered (`demo/user.rs`, `--cfg behind`). Rust leaves out empty arms only for a place not behind a reference. Readers must keep `head()` by value.
  - **One conversion is missing.** `Settled::value()` still needs a widening from `ValueForm<Never, Never>` to `ValueForm<Flexible, Suspended>`, an 11-arm match. So two conversions remain (13 and 11 arms), only moved into values. The views shrink to about 150-170 lines, not 90.
  - **One parameter for all waits does not fit.** A single `Waits(Wait)` variant would close a third kind of wait by type, but it makes the value 12 bytes (`demo/onewait.rs` fails its assert). The design's two flat parameters are right on size. The price is that a new wait means a new parameter, or it slips into `SettledHead`.
- **The name `AsItStands` is already taken.** `luminus_conversion::convert::AsItStands` is an enum (`convert.rs:266`). Rename one of the two.
- **4b's "before" is real, but its premise is wrong** (see claim 4).
- **4c compiles** with split borrows, but it hides work. My script `region_coaccess.py` finds 17 functions that touch two or more parts. Among them:
  - `clear` touches 6 parts;
  - `collect` and `run_begins` touch 5 each;
  - `rollback`, `lift` and `enforce` touch 4 each.

  The script undercounts: it misses accesses through destructuring and `Index`. With each part's fields private to its module, those functions have to become part methods that take the other parts as arguments. For example, `lift` needs `in_force` and `refinements`, the trail, `locals` and `neutrals`, and `through` and `stuck`. The design shows none of this. The "9 fields written from about 800 lines" holds only after that rewrite. Moving `in_force` and `refinements` beside the trail changes nothing (`region_coaccess_undo.py`). So the seven parts are a fair cut.

## 4. The cost

At opt-level 1, `share-generics` is on. A generic method without `#[inline]` is then linked to the copy an upstream crate already made, not inlined. In the model:

- `as_it_stands`, the macro's views and `Deref` inline;
- `ValueForm::settled` and `type_by_its_form` stay calls (`demo/user.s`: `bl …settled`, `b …type_by_its_form`).

So the design's reason, "generic, so each crate compiles its own copy and can inline it", is false. Today the 13-arm match sits inside `Converting::settled`. After the change, every `settled_head` pays one call into values unless `settled` is `#[inline]`. `Deref` on `Settled` needs `#[inline]` for the same reason, since conversion makes the `WeakHead` copy. Small helper methods across modules of one crate did inline in my 256-unit incremental test (`demo/modules.rs`), so the region split costs nothing if its helpers stay small. The views get cheaper than today: today's `AsItStands` views are not `#[inline]`, and a non-generic call across crates stays a call.

## 5. What it leaves out

- **Conversion is not "listed by module already".** 11 of its modules use raw `Value::` patterns, on 145 lines, and are not in `AS_IT_STANDS_MODULES`: `known`, `mentions`, `judgment`, `walk`, `telescope`, `constructors`, `class`, `checked`, `unify`, `goals`, `level`. Step 5 is about 1,540 mention sites in all: 638 in conversion, 485 in values, 130 in typing, the rest above.
- **The evidence for the door.** `history.md` credits the opaque `Value` with 4 of 187 fixes, none after `044cbccc6`. The design does not say this.
- **Copy 4 of `copies.md`.** It lives in conversion, so it is not this design's to answer.
- **Undecided by the design.** `checker.md:209` asks whether `roles_read` belongs in the region's readings. `bytes.rs` and `luminus_cache` are both unused.

## 6. Against the others

- **`surroundings.md` contradicts it.** Surroundings says `AS_IT_STANDS` "shrinks to conversion once `Value` is opaque", and that no list keyed by a path survives. Base keeps `as_it_stands` public, widens the scan to 14 crates, and leans on the list in `structure.rs`. The owner must pick one. Markers beside the code (surroundings) carry base's per-site entries fine.
- **`conversion.md` contradicts it.** Conversion says "I do not narrow that boundary", but base rewrites conversion's 638 mentions. Conversion's new `luminus_layout` crate sits above values, so it must enter the scan, and `layout.rs` loses its module entry.
- **A name used two ways.** Conversion adds `comparison/readings.rs`, which holds `reads_since`. Base's `Readings` part also claims "reads since".
- **`contexts.md` is compatible.** Contexts' views are structs of `&mut` parts, and `Region` in seven fields is exactly what a view borrows. Nothing in base needs the `Deref` chain.

## 7. Where it is too timid, and where it is too bold

- **Too bold: the 178 lists.** The workspace states the rule in `Cargo.toml` ("a variant added does not compile until each reader says what it gives for it"). Keep the 81 decisions. Write only the 97 views as `if let`, and say in the lint comment that a view is the exception.
- **Too timid: the door.** The door adds names to a list. It decides nothing.
  - **Rocq.** `EConstr.kind` shows a solved unknown through its solution. `as_it_stands` shows `Unknown(f)` even when `f` is solved. That guarantee is `Settled`'s, at `Settled`'s cost, not "Rocq's guarantee without its cost".
  - **The bolder cut.** The 13 real raw readers above conversion move to `Settled` or `Blocking`, and `as_it_stands` keeps only the listed callers. That is what surroundings assumes.
- **Region.** The cut is sound. The bolder step is to write `lift`, `enforce`, `rollback` and `collect` as functions over the named parts they take. Then those 8 functions that span 3 or more parts state their reach in their signatures.
- **`bytes.rs`.** By "Only what was asked for exists", delete it until the cache reads it. Git keeps it.
