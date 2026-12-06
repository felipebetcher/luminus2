# Verification of `conversion.md`

## Verdict

The main conclusion holds: conversion is one recursion that the theory needs, and it stays one crate. The knot is in fact larger than the design says once calls through the walk's `Property` trait are counted: 352 items, not 255, and 319 after the layout cut, not 219. The layout cut itself holds, through two function pointers, with no cost on the inner loop. The figure of 623 pairs comes from how the trial was cut: 224 of those pairs are the `for_rules` facade, which was left in the remaining crate, and the concept-to-concept core is about 376 pairs. Three things must change: the certificate check belongs in `luminus_terms`, not in conversion; the 26 forwarding methods for layout clash with `contexts.md`; and a bolder cut exists, about 1,000 lines of stated-law checking in `reading.rs` that sit above the knot.

## 1. The claims

1. 26 files, 15,916 lines, touch no field: **holds** (the loop, run again). This is a literal grep. It does not count state that is reached through methods.
2. One cycle, cut 623, exact: **holds as a number, wrong as the design reads it**. Section 2 splits it as 169+106+43+47 = 365. The real cut has 13 edges (`verify-conversion/folders.md`): `luminus_conversion -> folders` is 129+64+14+6 = 213, plus 11 into layout. That is the facade `for_rules.rs` left in the remainder. With the facade in its own crate (`t1.txt`), the cut is 462. Of those, 63 pairs are `layer.rs` naming `Walking` and the comparison state, which is also a placement artefact. The core between concepts is 376 pairs, and it runs both ways (types->reduction 169 and reduction->types 171). So the conclusion survives, but the number does not measure the theory.
3. Sub-knots 102/26/6/4/3: **holds** (`subknots.py`, run again).
4. Knot 255 -> 219: **holds in the design's graph, partly in truth**. With the generic edges added (`verify-conversion/generic.py`: a type reaches its `Property` impl methods, 197 edges), the knot is 352 -> 319. Judgment goes from 5 to 37 items in the knot, class from 4 to 24, walk from 15 to 49. The layout cut still frees all of layout except `constructors_laid`, which the design already moves.
5. Dispatch at `equation.rs:321-322`, behind the memo at 283-292: **holds**. `computed_call` has one caller (`equation.rs:295`).
6. Only `equation`'s 2 names and `judgment`'s names go into layout: **holds** (sqlite query run again).
7. Hand-kept `made`: **holds** (`judgment.rs:386/388, 427/429, 455-460, 912/914`).
8. Certificate imports and users: **partly**. The users miss `luminus_decide/src/search.rs`, `checker_search/held.rs` and `decided.rs`, which reach it through `luminus_rules::reach`.
9. `Converting` is built once: **partly**. `for_rules.rs:588` is a second constructor (`ConvertingForRules::new`), and it would need the externals too.
10. `compared_step` calls the held steps: **holds** (`roles.py`). But "calls 24 times" (section 3) is wrong: `spine.rs` names them on 6 lines.

Also wrong: "files over 1,500 lines: 6". There are 5.

## 2. The numbers

Every assignment run again on the same facts (`eacc77d56`): folders 623, layout_a 34, arithmetic_above 38, judgment_above 25, class_above 69. All identical. No patched tool was used. The outputs are in `/tmp/luminus-design/verify-conversion/`.

## 3. The code after

**4.1 Externals.** The "before" is real. `(self.externals.layout)(self, member, runs)` compiles: the `fn` pointer is copied before `self` is reborrowed. A `for<'s> fn` coerces from `layout_call` if `'s` is late-bound. Layout reads no private field of `Converting` (grep of `self.<field>` in the three files), so free functions work. Two things are missing:

- `ConvertingForRules::new` must change too.
- The 26 forwarders contradict `contexts.md`, which deletes every `for_rules.rs`.

**4.2 Walk scope.** The "before" is real, and it compiles: `reach_of` can collect `inside` in the closure and read `judging` after the call. But `mem::take` empties `made` while `read` runs. `renamed_alike` (`walk.rs:1071-1087`) indexes `made[..opened]`, so a closure that walks would get a different answer. Nothing in the types forbids that. A better version needs no take and gives the closure no `self`:

```rust
pub(crate) fn walk_reading_made<P: Property<'s>, T>(&mut self, p: &mut P, t: Value,
    read: impl FnOnce(Rule<P::Answer>, &[(Local, Option<FieldPlace>)]) -> T) -> T {
    let from = self.walking.made.len();
    let found = self.walk(p, t);
    let answer = read(found, &self.walking.made[from..]);
    self.walking.made.truncate(from);
    answer
}
```

`reach_of` then calls `may_name_any` after the scope, on the `inside` it collected. It allocates that vector today as well.

**4.3 Levels.** This does not compile as written. In `level.rs:80-92`, the work between the two reads (`level_sites`, `rests_on_unstated`, `path_named`) takes `&mut self`. So `let Some(kept) = self.levels.kept() else …` cannot hold its borrow across that work. The early test is kept on purpose: it skips that work. The `Levels` type is still right. The claim "one read where there were two" is not.

## 4. The cost

I agree. The only caller of `computed_call` is `called_value`, behind the `called` memo (with `tunings` that turn the memo off, the call runs every time; that is a test setting). Only the `Layout` and `Rep` arms change: one indirect call. `Converting` grows by 16 bytes, once per check. A `&'static Externals` would cost 8. `turn_steps` and weak head are untouched. Under `contexts.md`, the pointers sit in `ConversionKept`, one more load on the same memo-miss path.

## 5. What it leaves out

- The `unwhole` and `owed` flags are left open (`built.rs:83`, `class.rs:978`, `kinds.rs:52,71`, `judgment.rs:1342`).
- `levels_aside` and the 484 closures that split `evaluating` are not addressed.
- The design does not say that its item graph misses generic dispatch, which the brief warned about. Every knot count in it is low by about 100 items.
- `history.md` and `copies.md` were not checked in depth.

## 6. Against the others

- **search.md** keeps `luminus_decide -> luminus_work` for `certificate::reach`. With the move into conversion, the untrusted solver would depend on conversion. Better: `certificate.rs` imports only `luminus_structures` and `luminus_terms::arithmetic`, where `Certificate` lives, and `luminus_terms` already depends on `luminus_structures`. So it goes to `luminus_terms::arithmetic::certificate`. That needs no new edge for anyone and puts the check beside its data.
- **contexts.md** removes the facades. The target can be written with views: `Computes = for<'c,'s> fn(&mut Converting<'c,'s>, …)`, and layout as a view of its own over the conversion view. Section 4.1's facade part then goes.
- **surroundings.md** renames these crates `luminus_rules_<concept>`, which clashes with `luminus_block_in_work`.
- **typing.md** and **count** point down to layout. That is consistent with the order.

## 7. Where it is too timid

- **The trial cut.** The folders were tried with the facade and the layer state left in the remainder. So the claim "one recursion" was never tested cleanly. My cleaner test still finds 376 pairs in both directions, so this changes no decision.
- **Above the knot** (`generic.py`, generic edges included, by construction no edge from the knot or below it into this set): 2,567 lines outside layout. The largest is `reading.rs` (975 lines): `stated_by_reading`, `stated_law`, `stated_signed_inverse`, `stated_fraction_function` and the functions with them. They check that a member computes the law it states, and their only caller is `luminus_rules/src/known.rs:665` through the facade. Then `known.rs` (385 lines) and the parts of `class.rs` that are not walks (310). These can leave with layout, as free functions over the view, into a crate above, say `luminus_declared` (layout, rep, stated laws). That would leave a conversion core of about 22,000 lines with no member of it above the recursion. `propose.py` cannot test this, because it moves methods only with their module. The measure is `generic.py`, and its line counts are approximate (each item runs to the next item's start).
- **Judgment above** (25 pairs) was rejected while layout (34 pairs) was cut. With generic edges, judgment is truly in the knot (37 items), so that rejection was right, but for a reason the design did not give.
