# The attempt, the checkpoint and the taking back, once the state is side by side

## 1. Bottom line

Closed as a design that holds. Each part keeps its own mark and its own trail, through one trait, `Part`. The one function that marks every part of a root destructures the root, so a part that is added cannot be forgotten. Each part's `back` is given that part alone, so the order between two parts cannot matter. The only real orders are two pairs, the block with its entries and the region with conversion's memos, and each pair is one part. An attempt is no longer a token. It is a bracket of the rules over a `Driver`, which marks the rules, then the driver, and takes back in the reverse order: `attempt`, `commit_if_ok`, `probe`, and `attempts` for a search that keeps several open. So none can be left open, and the stack of marks, `ended`, `checkpoints_given_up` and the `LeftOpen` check for an open checkpoint go. A shared undo log, as in rustc, and a persistent structure were both weighed and refused, with the reasons in §4 and §8.

## 2. The question

`contexts.md` turned the chain of marks into one flat `Check::checkpoint`. `verify-contexts.md` (part 5) found three problems with that:

- The writer and typing views take checkpoints, so `checkpoint` cannot be a method of `Check` alone.
- The flat mark would have to keep, by hand, the order that nesting gave.
- `Attempt` must carry what `CheckerLayer` carries.

The verifier pointed at rustc's shared log but did not test it here. Nobody had asked which parts' take-backs read each other, which is what decides whether an order exists at all.

## 3. What the code does today (read)

- **Rules.** `Typing::checkpoint` (`luminus_typing/src/layer.rs:117`) calls `Counting`, which calls `Converting`, which calls `Work`, through `CheckpointPart::checkpoint_mark`. It pushes `Marks` onto `checkpoints: Vec<Marks>` (`:75`) and hands out a token `Checkpoint{serial}`. `ended` (`:152`) drains the marks from that serial inward, so a dropped token is ended by the end around it. `statement_ends` refuses an open checkpoint (`luminus_rules/src/ends.rs:391`, `LeftOpen`). `statement_fails` gives up whatever is open (`:586`).
- **Order of take-back.** Typing's memos, recursion and owing come back first, then the count, then conversion, then work (`typing/layer.rs:209`, `count/layer.rs:308`, `conversion/layer.rs:460`, `work/layer.rs:506`).
  - Conversion first rolls the region back, passing its memos as `&mut dyn Follows`, then truncates those memos (`conversion/layer.rs:471-475`). The region lifts refinements and tells the memos, then clears cells (`luminus_values/src/value.rs:2857`).
  - Work gives back the entries through the writer (`entries.rs:228`, which calls `work.take_back`), then puts the writer where it stood.
  - `entries.settled()` and `owing.settled()` both read the attempt depth held in `Work`'s serials.
- **The region's trail serves two masters.** It records cells while a checkpoint is open, or while any refinement is in force (`noting`, `value.rs:2918`). `lift` reads its range since the refinement began to forget what read it (`value.rs:3450`). So the trail is an index for refinements as well as an undo log.
- **Checker.** `begin_attempt` (`luminus_checker_state/src/checker.rs:2301`) first calls `told`, then the rules' `checkpoint`, then `CheckerLayer::mark`. The `layer!` macro chains `OwnFields` from Walking down through Tokens, Searching and Asking to `CheckerState`.
  - `give_up` (`:2325`) syncs `unknowns`, takes back the checker's layers, then the rules, then truncates `places` to the writer's members and calls `keep_met_made_before`.
  - `failing` calls `attempt_is_a_part()` as a separate step after it begins (`:2199`).
  - `attempts` lends a stack that it ends on return (`:2238`).
- **A token held in a struct.** `Judged` keeps `stood: Checkpoint` across the driver's reads and rolls back to it before freezing (`ends.rs:287, 708, 759`).
- **How each part comes back.** Every layer destructures its own fields. Lengths are truncated. About 25 tables keep a `Trail` or `TrailedMap`, each with its own count of open marks (`luminus_structures/src/trailed.rs`). Three things are copied whole: `Comparisons`, `Walking` (`conversion/layer.rs:450-452`) and `StateMark`.
- **Counted.** I ran `lldb` breakpoints with ignore counts on `luminus check --root std=library` over `tests/arithmetic/lexicographic.lus`, which includes the prelude (`close-attempts/run/count.lldb`):

  | What | Count |
  |---|---|
  | `Typing::checkpoint` | 29,499 |
  | commits | 16,075 |
  | rollbacks | 5,089 |
  | `Region::rollback` | 13,424 |
  | checker `begin_attempt` | 8,269, of which 5,770 are in `proof_casts::solved_beside` and 1,263 in `failing` |

  So 8,335 checkpoints were ended by an enclosing end or by the keeping-levels variant.
- **Fields marked per attempt.** The rules mark about 25 items: work 6 plus `StateMark` 6, conversion 7 plus a `RegionMark` of 11 that holds 21 lengths, count 3, typing 4. The checker marks 42: state 13, Asking 4, Searching 4, Tokens 6, Walking 15.

## 4. What others do

- **rustc**, read (`rustc_infer/src/infer/snapshot/{mod.rs,undo_log.rs}`, `infer/mod.rs:96-242`).
  - One `InferCtxtUndoLogs` holds an enum with one variant per table. Each table is lent as storage plus `&mut undo_log` (`with_log`, `mod.rs:211`), which is a view.
  - `rollback_to` pops entries in reverse order of writing, so the order is exact by construction.
  - `CombinedSnapshot` still keeps the region-constraints snapshot and the universe outside the log (`snapshot/mod.rs:13-18`), so rustc is itself a hybrid.
  - `commit_if_ok` and `probe` are closures (`:81`, `:101`).
  - Taken: brackets in place of tokens, `commit_if_ok` and `probe`, and a view that holds what it writes.
  - Left: the shared log (§8).
- **ena**, fetched from GitHub and read (`close-attempts/ena/undo_log.rs`): `UndoLogs<T>` and `Snapshots`, which share one log across crates through a generic parameter on every table. Left, because every view would then carry a log type parameter.
- **Lean 4**, read (`Meta/Basic.lean:651-848`).
  - `SavedState` is a persistent value, so save and restore are O(1). Every read and write of `mctx` pays O(log n) instead.
  - Saved states nest per monad, Core inside Meta inside Term, which is our chain.
  - `restore` keeps the caches except the instance cache.
  - Taken: what was read stays read is a deliberate exception, as ours are (`refined_reads`, `met`, steps spent).
  - Left: persistence for attempts.
- **Conchon and Filliâtre, "Semi-persistent data structures"** (2007 report, pages 1-3 read). When one backtracks only to ancestors, a persistent structure collapses into an undo stack. The real obligation is that only ancestors of the newest version are used. In Rust, borrowing gives that obligation for free: a view made before an attempt cannot be used after the attempt is taken back (§6, model).
  - Taken: attempts are last in, first out, so a trail is the right structure.
  - Left: their proof system.
- **Warren's trail (1983)** and **Baker's rerooting (1991)**: recalled, both cited in the code. The region reroots refinements because those are visited out of order (`restore`). Attempts never are.

## 5. The design

**A part.** It lives in `luminus_structures`, beside `Trail`:

```rust
pub trait Part { type Mark; fn mark(&mut self) -> Self::Mark;
                 fn keep(&mut self, mark: Self::Mark); fn back(&mut self, mark: Self::Mark); }
```

Each concept's state implements it, destructuring its own fields as today. A part keeps its own trail and its own count of the marks open on it. That count is not a copy of one global depth. An attempt opened through a narrow view marks only the parts that view holds, so two parts may be at different depths.

**The parts of the rules side by side** form one struct, `Check<'s>`, in `luminus_typing`. The writer has no state, and typing is the top crate of the rules that holds state. Its parts:

- `block: Block`, which is the writer with its entries;
- `region` and `conversion`, which `Values` lends as one part;
- `count`, `typing`, `levels`;
- `attempts`, the serials;
- `brackets`.

`Check::mark(kind)`, `keep` and `back(levels)` are the one gathering function. Each destructures `Check` or `CheckMark`. All are `pub` in `luminus_typing` and not re-exported by `luminus_rules`. No checker crate depends on `luminus_typing` (each `Cargo.toml`), so only the rules and `Judged` can reach them.

**The order** follows from data, not from a list kept by hand:

1. Every part's `back` is `&mut self` only, so the borrow checker proves it reads no other part. Order among such parts is free.
2. Two take-backs read another part: entries need the writer, and the region tells the memos. Each pair is one `Part` with one `back` that orders it inside (`Block`, `Values`).
3. "Settled when no attempt is open" uses each part's own count, so the reads of `Work`'s depth go.
4. Between the two roots the order is the reverse of the marks. The rules are marked first, so the driver is taken back first. Then one hook, `Driver::taken_back`, lets what the driver keeps beside the rules follow them (the checker's `places`).

**Brackets.** `Driver` today only lends the check. It gains the driver's own mark:

```rust
pub trait Driver<'s> {
    type Mark;
    fn check(&mut self) -> &mut Check<'s>;
    fn mark(&mut self) -> Self::Mark;
    fn keep(&mut self, mark: Self::Mark);
    fn back(&mut self, mark: Self::Mark);
    fn taken_back(&mut self) {}
}
pub enum Kind { Trial, Part }            // Part: was `attempt_is_a_part`, now an argument
pub enum End { Keep, GiveUp(Levels) }    // Levels::Kept: was `rollback_keeping_levels`
pub fn attempt<'s, D: Driver<'s>, T>(d: &mut D, kind: Kind, body: impl FnOnce(&mut D) -> (End, T)) -> T;
pub fn commit_if_ok<'s, D: Driver<'s>, T, E>(d: &mut D, body: impl FnOnce(&mut D) -> Result<T, E>) -> Result<T, E>;
pub fn probe<'s, D: Driver<'s>, T>(d: &mut D, body: impl FnOnce(&mut D) -> T) -> T;
pub fn attempts<'s, D: Driver<'s>, T>(d: &mut D, body: impl FnOnce(&mut D, &mut Stack<D::Mark>) -> (End, T)) -> T;
```

- **Who implements `Driver`.** The typing and writing views do, with `Mark = ()`. So does each checker view that opens attempts (tokens, search, asking, walk) and the checker root. Each marks the `&mut` parts it holds. A part it holds by `&` needs no mark, since the view cannot write to it.
- **A view that holds less than every rules part has no `check()`.** For example, conversion's view cannot open an attempt. The type refuses it.
- **`Stack`** has private fields. Only `attempts` makes one, and it ends whatever is left on return.
- **An attempt counts as a bracket.** So a statement that ends inside one is refused by the existing `ends_outside_brackets`, with `LeftOpen`.

**The checker's attempt on top of the rules'.**

- `CheckerLayer` splits in two:
  - its mark, keep and back become the checker views' `Driver` methods;
  - `set_aside`, `bring_back`, `start_statement`, `computed_value` and `read_goal_head` stay on a checker trait whose supertrait is `Driver`.
- The 17 generic functions bounded by `CheckerLayer` (16 in `checker.rs`) stay generic over that trait.
- `attempt`, `failing` and `attempts` decide `End` from their `Stop` exactly as `stopped` does today.

## 6. Before and after

**The writer** (`luminus_writer/src/writes.rs:177`). Before:

```rust
let trial = self.checkpoint();
let mentions = self.own_written();
let given = write(self).and_then(|term| self.give_written(unknown, term, mentions));
match given {
    Ok(()) => { self.commit(trial); Ok(Ok(())) }
    Err(Escape::Wrong(wrong)) => { self.rollback(trial); Err(wrong) }
    Err(escape) => { self.rollback(trial); Ok(Err(escape)) }
}
```

After (in the model, compiled):

```rust
let given = commit_if_ok(self, |writing| {
    let mentions = writing.own_written();
    write(writing).and_then(|term| writing.give_written(unknown, term, mentions))
});
match given { Ok(()) => Ok(Ok(())), Err(Escape::Wrong(w)) => Err(w), Err(e) => Ok(Err(e)) }
```

The other writer and typing sites become `commit_if_ok` or `probe` in the same way:

- `proof.rs:254`;
- `proof.rs:343`, which is `commit_if_ok`;
- `entries.rs:440`, which is `probe` returning `(read, captures)` so that `captures_kept` runs after;
- `entries.rs:491`, which is `attempt` with `End::GiveUp(Levels::Kept)` on `Ok`.

**The checker** (`checker.rs:2148`, `2301-2340`). Before: `begin_attempt` returns `Attempt{check: Checkpoint, state: L::Mark}`, and `keep`, `give_up` and `stopped` end it by hand. After:

```rust
impl<'s> Driver<'s> for Tokens<'_, 's> {
    type Mark = (<CheckerState<'s> as Part>::Mark, <TokensKept as Part>::Mark);
    fn check(&mut self) -> &mut Check<'s> { self.rules }
    fn mark(&mut self) -> Self::Mark { let Self { rules: _, state, tokens } = self; (state.mark(), tokens.mark()) }
    fn keep(&mut self, (s, t): Self::Mark) { self.state.keep(s); self.tokens.keep(t) }
    fn back(&mut self, (s, t): Self::Mark) { self.state.back(s); self.tokens.back(t) }
    fn taken_back(&mut self) { places_follow(self.rules, self.state) }
}
pub fn attempt<'s, D: Driver<'s>, T>(check: &mut D, body: impl FnOnce(&mut D) -> Stopping<Tried<T>>)
    -> Stopping<Tried<T>> {
    rules::attempt(check, Kind::Trial, |check| {
        let answer = body(check);
        let end = match &answer {
            Ok(Tried::Kept(_)) | Err(Stop::Reported) => End::Keep,
            _ => End::GiveUp(Levels::Back),
        };
        (end, answer)
    })
}
```

In the real code, `told` goes at the top of `mark`, and the `unknowns` sync at the top of `keep` and `back`, as today.

**The model** (`close-attempts/model/model.rs`, `rustc --edition 2024 -C opt-level=1`) compiles and runs. It covers:

- the writer view alive across `commit_if_ok`, which makes a conversion view inside the body;
- a given-up attempt of the tokens view;
- a search stack across a loop.

Six refusals were each compiled from `fail/`:

| File | Error | What it shows |
|---|---|---|
| `view_across_attempt` | E0499 | A conversion view made before `probe` and used after it is refused. This is semi-persistence's "only ancestors" condition. |
| `conversion_opens_attempt` | E0277 | `Converting` is not a `Driver`. |
| `part_added_unmarked` | E0027 | A field added to `Check` is not named in `mark`. |
| `stack_escapes` | E0521 | The stack cannot leave its closure. |
| `stack_made_outside` | E0451 | A `Stack` cannot be made outside `attempts`. |
| `checker_view_and_root` | E0499 | The tokens view is alive while the root opens an attempt. |

## 7. What the compiler refuses after that it accepts today

- **Programs: nothing.** No verdict on any program changes, and no text of `language/` is involved.
- **Code: these no longer compile:**
  - a dropped checkpoint;
  - a checkpoint from a view that lacks a part;
  - a part added and not marked;
  - a view used across an attempt that took back what it read.
- **`LeftOpen`** stays only for a bracket open at a statement's end, which now includes an attempt. Test `a_checkpoint_dropped_is_ended_by_the_end_around_it` (`luminus_rules/tests/rules.rs:843`) has no subject left.
- **`history.md`.** I read the diffs of the three fixes that touch attempts: `38a7891ca` (what a reading aside keeps), `3caccb6ff` (`failing` gave up on a wait) and `798482141` (a member ending inside an attempt). Each is a choice of what to keep, not a mark that was forgotten or misordered. The design would have refused none of them.

## 8. Cost

In the table, w = writes since the mark and p = parts marked. The rules have about 25 parts and the checker about 42.

| | mark | commit | take-back | per write | per read |
|---|---|---|---|---|---|
| today (chain) | O(p) + clones of `Comparisons`/`Walking` + push of `Marks` to a `Vec` | O(p) | O(p + w) | 1 push | O(1) |
| this design | O(p), mark on the bracket's frame | O(p) | O(p + w) | 1 push | O(1) |
| shared log (rustc) | O(1) + O(p′) | O(1) + O(p′) | O(w + p′) | 1 push of the largest variant | O(1) |
| persistent (Lean) | O(1) | O(1) | O(1) | O(log n) and an allocation | O(log n) |

Here p′ is the parts that cannot join a log. That is the region, whose trail `lift` reads as an index of what was written since a refinement began (`value.rs:3450`), so it must stay its own. It also covers the lengths of 21 arenas, which are hot appends, the scalars, and the two copies.

So the log saves only the trails of the small tables: about 25 words per attempt. Against the 29,499 + 8,269 attempts counted, that is under a million word copies per run. In exchange every view would carry a log, and the root crate would have to name an enum of every part's undo type. It would also not remove a single real order, since both real orders involve the region or the writer.

Persistence loses because attempts are last in, first out. A trail costs at most 2w per attempt. Persistence costs O(log n) on every write and every read, and the region forces and the memos are read millions of times.

This design adds no `dyn`, no allocation and no `RefCell`. The brackets are generic and monomorphized. It removes one `Vec` push of the marks per checkpoint, which is 29,499 in the run above. This is by reading: the model shows the shape, not the speed.

## 9. The moves in order

1. Add `Part`. Implement it for every existing mark. Join `Block` (writer and entries) and `Values` (region and conversion memos) as single calls. No behaviour changes.
2. Add `attempt`, `commit_if_ok`, `probe`, `attempts` and `Stack` over today's `Typing`, with `Driver` extended (`Mark = ()` for `Writing` and `Typing`). Convert the 18 writer calls and the 4 typing calls. `Kind` replaces `attempt_is_a_part`.
3. Move the checker onto the brackets. `CheckerLayer`'s mark, keep and back become `Driver` methods, plus `taken_back`. `begin_attempt`, `keep`, `give_up`, the checker's `Attempts` and the re-export of `Checkpoint` go.
4. Delete `Typing.checkpoints`, `ended`, `checkpoints_given_up`, `checkpoint_open` and its `LeftOpen` check. An attempt counts as a bracket. `Judged` holds a `CheckMark`.
5. With the flat `Check` (`contexts.md` step 3), the `CheckpointPart` chain becomes `Check::mark/keep/back`.
6. With the flat checker (`contexts.md` step 4), there is one `Driver` impl per checker view.

Each step builds and passes on its own.

## 10. What stays open

- **Copies.** Can `Comparisons` and `Walking` be marked by their lengths in place of being copied? They grow and shrink with the walk, last in, first out. The experiment, which takes about a day: on a branch, keep the clone and also mark the lengths. At every `back`, assert that the clone equals the prefix of the current vectors up to those lengths, and run `programs`. If it never fires, mark by length, which removes two allocations per checkpoint. If it fires, the copy stays and the assertion names the walk that pops below its mark.
- **The checker's `unknowns` sync and `Driver::taken_back`.** Can the sync before `back` move after the rules' take-back, leaving a single hook? Run the suite with the order swapped. If it is green, one hook remains. If not, the order stays as in §5.
- **The prototype session.** Where its conversion view lends the region without conversion's memos, `Values` must be lent whole wherever an attempt can see it.

## 11. Claims

1. Rules marks are chained and kept in a `Vec` with a token: `luminus_typing/src/layer.rs:75, 117-145, 152-161`.
2. The region's rollback tells conversion's memos before they are truncated: `luminus_conversion/src/layer.rs:471-475`, `luminus_values/src/value.rs:2857-2862`.
3. The region's trail is read by `lift` and kept while refinements are in force: `value.rs:3450`, `2918`.
4. Entries come back through the writer: `luminus_work/src/entries.rs:228-246`. Work reads the depth for `settled`: `luminus_work/src/layer.rs:521`.
5. The checker takes back its layers, then the rules, then `places`: `luminus_checker_state/src/checker.rs:2325-2340`.
6. An open checkpoint is refused at a statement's end: `luminus_rules/src/ends.rs:391-393`. `Judged` holds one: `ends.rs:287, 708, 759`.
7. Checker crates depend on `luminus_rules`, not `luminus_typing`: `grep luminus_ compiler/crates/luminus_checker*/Cargo.toml`.
8. rustc lends each table with the shared log, and keeps snapshots outside the log: `rustc_infer/src/infer/mod.rs:211-241`, `snapshot/mod.rs:13-18, 81, 101`.
9. Counts: `lldb -b -s /tmp/luminus-design/close-attempts/run/count.lldb -- compiler/target/debug/luminus check --root std=library lexicographic.lus` gives 29,499 / 16,075 / 5,089 / 13,424. `lldb.out` gives 8,269 checker attempts.
10. Model and refusals: `cd /tmp/luminus-design/close-attempts/model && rustc --edition 2024 model.rs && ./model`, then each `fail/*.rs`.

I read the code and sources named above. I counted only the attempts, the fields marked and the call sites. I did not count the writes per attempt.
