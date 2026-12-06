# One reading of the count's log

Working files: `/tmp/luminus-design/close-log/` (`rule5/` the programs run, `model/skeleton.rs` the model compiled with `rustc`, `papers/` what was fetched).

## 1. Bottom line

This is closed as a design that holds, with three parts. (a) "Where control gets" (on the path, control never gets here, what a branch left behind) is one fold, written once in the count and used by two drivers: the replay runs it forward, and the search's index runs it with a trail. Rule 5 enters the fold as an input that one function computes. (b) "Does a use spend this path" becomes one function that both call. (c) "Spent" and "live" stay two readers that cannot be one: the replay keeps a forward slot per local, and the index looks back over the uses of one local at a point inside a statement in work, with unknowns and attempts open. They are kept equal by a certificate. The index leaves each answer beside the event it was asked at, and the replay checks it there with one slot read. One program the compiler refuses today is accepted after, as the text says it must be (§7).

## 2. The question, and why it stayed open

Both rounds agreed to move the ~570 lines of `path_index.rs` that read the log into the count. Neither asked whether that ends the copy. It does not: after the move, the replay and the index still each decide what an event means. Of the 9 fixes to the index, 6 were where the two readings parted (`copies.md` §1). The first verifier asked two things that nobody answered. Is the replay's `never_returns` a function of the events alone, apart from rule 5? And what does a question cost if a replay answers it?

## 3. What the code does today (read)

- **The replay** (`luminus_count/src/replay.rs`). It runs only where every unknown is found, no attempt is open and every part is placed (`:697`). It stops at the first record still in work (`:730`). A class that waits ends it for good (`:788-796`, `engine.ended = true`). It has no undo. Its reach: `Function` keeps `never_returns` as it was (`:1055-1063`: "a function written where control never gets is never made"). Then `EndFunction`, `Branches`, `Branch`, `Unreached`, `JoinEnds`/`JoinCalled`, `EndBranch`, `EndBranches` (`:1068-1145`). Rule 5 is decided at each `Bind`, from the local's type (`:924-930`, `built`).
- **The count of uses** (`replay/uses.rs`). Each local has one slot (`:80-84`, `used`, `used_at`). `consume` (`:226-244`) refuses a slot, or a whole above it, that is already filled. A branch's trail is emptied where the branch ends. So the replay knows "spent" only at its frontier, and only going forward.
- **The index** (`luminus_checker_state/src/path_index.rs`). It is a copy of the same reach with an undo per event (`:337-465`), and it differs from the replay in three places:
  1. At `Function` it resets `never` to false (`:363-366`). The replay keeps the old value.
  2. `never_ending` is a set per record (`:139`, `:164`). The replay keeps one set.
  3. It does not read rule 5 at all. Its own header says so (`:34-38`).

  It reads in log order, with a skeleton per record joined at `Placed` (`:338-347`). It cuts by stamps (`:224-242`). It answers looking back over the uses of one local (`:641-712`). Its rule "a use spends this path" (`:695-709`) is a second statement of `consume`.
- **The view** (`luminus_count/src/logged.rs`) writes nothing. Its events stay fixed, except where a record is placed and a subject's kind.

**Rule 5 makes a live divergence.** I ran the built compiler on two programs that differ only in whether the token is named:

| program (`close-log/rule5/`) | today |
|---|---|
| `explicit.lus`: `.No { e: Exited = exit(effects = effects, status = 1); keep(e = e); }` then `puts(effects = effects, …)` | accepted |
| `rule5.lus`: the same, with the token found by the search | **LUS4018** at `puts`, "the token went here" at `exit` |
| `empty.lus`: `match e { }` in place of `keep(e = e)` (logs `Unreached`) | accepted |

The count accepts the path. The index refuses it, because it does not know the binding of `e` ended the path. `explicit_sanity.lus`, with no `Exited` bound, is refused, so the probe is sound.

**The verifier's question, answered.** The replay's `never_returns` is a function of the events plus one fact per binding: `built(type) == Never`. That fact needs the type of the local, which the `Bind` event does not carry (`log.rs:3383`). The rule logs `Unreached` only for the end of a path whose type it knows (`log.rs:3817-3824`).

## 4. What others do

- **rustc** (read: `rustc_mir_dataflow/src/framework/cursor.rs`, `impls/initialized.rs`, `rustc_borrowck/src/dataflow.rs`, `diagnostics/conflict_errors.rs:3815`).
  - The meaning is the `Analysis` transfer functions over one set of move paths. Every reader goes through `ResultsCursor`, which reapplies those same effects from the start of a block. That is one fold with many drivers. **Taken.**
  - rustc also has the second reader we have. `EverInitializedPlaces::init_reaches_location` "Mirrors the gen/kill structure of `EverInitializedPlaces`", kept equal only by that comment. `get_moved_indexes` searches back for the move that reached a point, but only to explain an error the fold already decided. **Taken as the warning.**
  - rustc's fold needs a fixpoint over a finished CFG. Here the log is a tree of paths that grows and is cut back. **Left.**
- **Idris 2** (read: `TTImp/Elab/Check.idr:147`, `Elab/App.idr:60`, `Elab/Case.idr:172`, `TTImp/Elab.idr:169`, `Interactive/ExprSearch.idr:811`).
  - The elaborator keeps a rough `linearUsed` set while it works. It is not path-sensitive and is used only to shape a case's type. `linearCheck` judges the finished term.
  - Its expression search runs that same judge on each candidate (`firstLinearOK`). So the search's answer is checked by the judge, not by a second account. **Taken:** check the proposal.
- **GHC, Linear Haskell** (read: `GHC/Tc/Utils/Monad.hs:1698-1725`, fetched from the GitHub mirror because gitlab.haskell.org refused the fetch; and the POPL 2018 paper note).
  - Usage is additive. `tcCollectingUsage` gathers a subterm's `UsageEnv`, which is then scaled and added at the binder. Note `[restoreLclEnv vs setLclEnv]` shows `tcl_usage` is an IORef outside backtracking. GHC never asks "spent here" while it works, because it has no resource search. **Left.**
- **Granule** (read: `Synthesis/Common.hs:166`, the Hughes–Orchard note) and **Cervesato, Hodas and Pfenning** (the note): the index is the "used" account, the replay's slots the input-output one. Nothing new to take.
- **Incremental dataflow** (Ryder and Paull, TOPLAS 1988, DOI 10.1145/42192.42193). Could not read: the ACM PDF returned a bot-check page, and Semantic Scholar returned 403. What I recall, unread: it updates after arbitrary edits to the graph. Ours are only an append and a cut back to a prefix. A trail of undo records, as in a backtracking solver, is exact for that and costs O(1) per event. The model in §8 checks this.

## 5. The design

### (a) One fold of where control gets: `luminus_count::paths::skeleton`

```rust
pub enum Step { Function, FunctionEnd, Branches, Branch, BranchEnd, BranchesEnd,
                Unreached, Binds { ends: bool }, JoinEnds(Local), JoinCalled(Local),
                Placed { inner_never: bool } }
pub struct Skeleton { never: bool, functions: Vec<bool>, matches: Vec<MatchReach>,
                      function_never_returned: bool }
pub struct NeverEnding(Set<Local>);                // one per member: a Local is one across records
pub enum Undone { /* 8 cases, Copy, 12 bytes */ }
impl Skeleton {
    pub fn step(&mut self, joins: &mut NeverEnding, step: Step) -> Option<Undone>;
    pub fn undo(&mut self, joins: &mut NeverEnding, undone: Undone);
    pub fn never(&self) -> bool;
}
impl Step { pub fn of(event: &Event, ends: impl FnOnce(Local) -> bool) -> Option<Step>; }
pub fn binding_ends(rules: &mut Converting, local: Local) -> Rule<bool>;  // rule 5, once
```

- The meaning is the replay's: a function body inherits `never`. That removes index difference (1).
- `NeverEnding` is one set for the member, which removes difference (2).
- `binding_ends` is the one statement of rule 5. The replay calls it at `Bind`, as it does today. The index calls it on each `Bound` it reads, which removes difference (3).
- **The replay** holds one `Skeleton` and drops the `Undone`. It reads a placed record inline.
- **The index** holds a `Skeleton` per record, pushes each `Undone` on its trail, and gives `Placed` the `never()` of the placed record's end.

The model shows that the two drivers agree, given the rule that a join point is called only inside its scope (§8).

**What the index records about rule 5.** Where `built` waits on an unknown at read time, the index reads the binding as not ending, as the replay does on `Err` (`replay.rs:924`). It also keeps the first such event (`unsure: Option<u32>`). At the next question, if that type has been found, it cuts back to that event and reads again. So its reading stays a function of the log and of the types found, with nothing stale left behind ("An answer keeps what it depended on").

### (b) One relation of spending: `paths::spends`

```rust
/// A use that read `read` spends the asked `path` where one holds the other,
/// a part below counting only where it is held once.
pub fn spends(read: &[(u32, Value, Option<Class>)], path: &[u32], whole: bool,
              held_once: impl FnMut(&[(u32, Value, Option<Class>)]) -> Rule<bool>) -> Rule<bool>;
```

The index's `spent_after` (`:695-709`) calls it, and so does the certificate check below. The replay's `consume` is the same relation over its slot tree (a whole above, `used_below`). Its doc points to `spends`, and the certificate holds the two equal.

### (c) The certificate: whoever searches leaves evidence

The index's questions (`spent`, `spent_before`, `spent_through_field`, `opened_into_names`, `on_the_path`, `bound_at`) become methods of a view in the count:

```rust
pub struct PathsView<'a> { log: &'a Log, index: &'a mut Index, answers: &'a mut Answers,
                           rules: &'a mut ConvertingView<'a> }
impl PathsView<'_> {
    pub fn spent(&mut self, local: Local, path: &[u32], read: Through,
                 before: Option<Order>, standing: Option<u32>) -> Rule<Option<Spot>>;
    pub fn on_the_path(&mut self, at: u32, standing: Option<u32>) -> bool;
    pub fn bound_at(&mut self, local: Local) -> Option<Order>;
    pub fn opened_into_names(&mut self, local: Local, standing: Option<u32>) -> bool;
    pub fn mark_later(&mut self, later: &Later);   // open_at_later
}
struct Answers { at: Vec<u32 /*bit per event*/>, list: Vec<Answer> }   // cut with the log
struct Answer { point: u32, stamp: u32, local: Local, path: Range<u32>, spent: Option<u32 /*event*/> }
```

- Each answer from `spent*` is written to `Answers` at its point: the last event before where the search stands, or the `Part` of the part it fills where it stands at a mark. A bit is set at that event. A rollback cuts the bits and the list with the log, by the same stamps.
- The replay tests the bit after each event it reads. Where the bit is set, it resolves the asked place as a use would there (`resolve`, read-only `find` in place of `locate`). It then compares the answer with the slot, counting only uses whose event has a stamp at most the answer's. This needs `Node` to keep its use's event (+4 bytes per slot).
- A difference is LUS9xxx, "the search's reading of the path and the count's parted", with both places. It is said where the difference starts, not as a later LUS4018 or LUS4001 at a token.

**Who makes what.** The count makes `Index`, `Answers` and `Skeleton`, and they live beside the log in `Count`, since they are cut with it. The checker keeps `StandingAt` (a setting), `Point`, `OnThePath` for `Check`/`Judged`, and `later()`, which calls `mark_later`. This settles `typing.md` against `checker.md`: the questions go to the count, as `checker.md` says, and no index stays in `CheckerState`.

**Why not one reader.** The replay cannot run where the search asks:
- Its analyses read classes and types, and a wait ends it for good (`:788-796`), while the search asks with unknowns open.
- It has no undo, while the search asks inside attempts.
- It reads records where they are placed and stops at the first open one (`:730`), while the search stands inside the open record and asks at past points (`StandingAt`).

An analysis of the engine fed the log as it grows (`copies.md`, option 2) would need all three. A replay per question costs the statement's events, with class queries, where the index costs the uses of one local.

## 6. Before and after

**`path_index.rs:363-367` and `replay.rs:1055-1063`.** Before, two meanings:
```rust
// index                                   // replay
LoggedEvent::Function => {                 paths.functions.push(Frame {
    reach.functions.push(reach.never);         never_returns: paths.never_returns, ..});
    reach.never = false;                   // never_returns kept: the body inherits it
```
After, both drivers call `skeleton.step(joins, Step::Function)`: the replay through `Step::of(&events[index], …)`, the index through `Step::of` of the event it reads.

**`replay.rs:924-930` and the index's `Bound`.** Before, the replay asks `self.built(type_)` inline, and the index has nothing. After:
```rust
let ends = paths::binding_ends(rules, local)?;          // both
skeleton.step(joins, Step::Binds { ends });
```

**`path_index.rs:695-709` and `asked` (`:801-807`).** Before, the index states its own spending and returns a bare answer. After:
```rust
if paths::spends(&read, path, whole && !before_binding, |read| self.held_once(local, read))? {
    self.answers.write(point, stamp, local, path, Some(event));
    return Ok(Some(place));
}
```

## 7. What the compiler refuses after that it accepts today

**A fix, kept apart.** `rule5.lus` is accepted after. The text: "A path that holds a value of a type with no constructor that can be built … has ended" (`theory.md:239-241`). And "The end of a path whose hypotheses contradict … leaves no token" (`tokens.md:165-168`), where a value in scope of such a type is a contradiction (`proofs.md:64-65`). It wants its own test, `tests/tokens/a_path_a_binding_ends_leaves_its_token.lus`.

**Newly refused.** Any program where the index and the replay give different answers that do not change the verdict today. After, that is LUS9xxx, a refusal that names a defect of the compiler. I know of none. The model finds none once join points are scoped, and the two latent differences (1) and (2) only touch code that control never reaches. Which programs these are is the experiment in §10.

**History** (`history.md` rows):
- **Prevented by the shared fold:** `ee1884c27` (the index read no reach), `2ed7fde87` (`Placed` read as nothing).
- **Prevented by `spends`:** `06307e358` (a prefix only).
- **Refused at their cause by the certificate:** `fb86556bc` (a field before its record was opened), `a721aece3` (a dead branch checked only at a mark), `f128cd92f` (an end logged after its branch).
- **Untouched:** the 7 "held twice or dropped" fixes (`7cfe937a6`, `da6d3703b`, `3d6c566fa`, `aebe2c208`, …). They are about how loops and meetings carry tokens, not about reading the path.

## 8. Cost

- **The model** (`model/skeleton.rs`, `rustc -O`, run). On 20,000 random well-formed logs (273,478 events of the member), the inline driver and the per-record driver agree on `never` at every event. Undo restores the exact state after every step (asserted). `Option<Undone>` is 12 bytes, with no allocation.
  - With a `never_ending` set per record, or with join points called outside their scope, 533 and then 19 logs differed. That is why the set is shared and why scoping is a stated rule.
- **A question** costs the same as today: O(uses of the local × (fields read + open `match`es + records around × log of ranges))—the same algorithm, moved.
- **Reading** is O(1) per event, as today. One new memoised `built` per binding read is the query the replay already pays per binding (`built.rs`: "kept in the memo").
- **The replay** gets one returned `Undone` (12 bytes, dropped) per reach event, and one bit test per event read. A slot gets 4 bytes.
- **The certificate** costs one `Answer` per answered `spent*` (about 20 bytes plus the path, in one arena `Vec`), and one slot read with `resolve` where checked. It adds no `dyn` call and no `RefCell`, and it allocates only in the answer arena, amortised.
- I counted none of this on the suite. The instruction count of the programs' run before and after move 3 is the measure.

## 9. The moves in order

1. **The fix alone.** Add `binding_ends`. The index reads rule 5 with `unsure`, and the test is added. This changes the verdict of `rule5.lus` only.
2. **`paths::skeleton`** in the count. The replay's reach moves onto it, and its tests are unchanged. The index uses it through the view, with one `NeverEnding`.
3. **`paths::spends`.** The index calls it.
4. **Move the index** into `luminus_count::paths::index`, with its questions as `PathsView`. The 18 files that name it (six checker crates, the facade's structure test) keep their calls through a thin `checker_state` wrapper. `StandingAt` passes `standing`.
5. **`Answers`** and the replay's check, first under a `Tuning` that reports differences, as `Replayed` is compared (`luminus_work/src/run.rs:499`). Then make it always on once a suite run finds no difference.
6. **The replay borrows the log through a view.** `Count` splits into `Log` (events, stamps, owner, before, records, next, looked: read) and what the replay writes (`place`, `faults`, `owed`, `demanded`, `reasons`, `leans`). No `Replaying` trait is needed. I checked that none of `fault`, `owe`, `is_constant`, `lean`, `demanded`, `judge_whole`, `obligation_fault`, `holds_code`, `stuck_*`, `kind_value` or `record` touches the log: only `fault` and `obligation_fault` write `count.faults` and `count.place`. The `debug_assert` at `replay.rs:800` becomes the borrow. That this compiles is the check.

**The tiers of the count after, with no module cycle:**
1. vocabulary: `log/event.rs` (`Event`, `LoggedEvent`)
2. log storage: `log/store.rs` (`Log`), `logged.rs`
3. **`paths/`**: `skeleton.rs`, `spends.rs`, `index.rs`, `answers.rs`
4. `replay.rs` and `replay/*`: the engine over `Skeleton` plus positions and analyses, with the answers check in `replay/uses.rs`
5. `layer.rs` (`Counting`)
6. the logging rules
7. the door

`paths` reads only tiers 1–2 and conversion below.

## 10. What stays open, and the experiment

- **Whether the certificate refuses anything the suite accepts today.** Run move 5 under the reporting `Tuning` over the whole suite, once. Each difference it reports is a program for §7 and a defect of the fold or of the questions, fixed before the check is turned on. None means the check can be always on.
- **How often `built` waits at read time** and the index re-reads. Count the cuts made by `unsure` in the same run. More than a few per member would argue for logging rule 5 when the type is found.
- **Whether a call of a join point stands outside its scope** in any record placed elsewhere. A `debug_assert` in `step` (`JoinCalled` of a local not yet ended or declared), run over the suite, settles it.

## 11. Claims

1. The replay runs only with every unknown found and no attempt open: `replay.rs:697`.
2. A wait ends the replay for good: `replay.rs:788-796`.
3. The replay stops at the first open record: `replay.rs:730`.
4. Rule 5 is decided at `Bind` from the local's type: `replay.rs:924-930`. The index does not read it: `path_index.rs:34-38`.
5. `rule5.lus` is refused (LUS4018) and `explicit.lus` is accepted: `compiler/target/debug/luminus check --root std=library /tmp/luminus-design/close-log/rule5/{rule5,explicit}.lus`.
6. A function body inherits `never` in the replay (`replay.rs:1055-1063`) and is reset in the index (`path_index.rs:363-366`).
7. `never_ending` is kept per record in the index: `path_index.rs:139,164`.
8. The index's spending rule restates `consume`: `path_index.rs:695-709` against `uses.rs:226-244`.
9. The two drivers of one skeleton agree, and undo is exact, on 20,000 logs: `rustc -O model/skeleton.rs && ./skeleton`.
10. rustc keeps a second reader equal only by a comment: `rustc_mir_dataflow/src/impls/initialized.rs:606-609`, "Mirrors the gen/kill structure".

**Read and counted.** Read: `path_index.rs` whole, `logged.rs`, `replay.rs:1-420` and `:700-1180`, `uses.rs:1-120,216-260,358-420`, and the six fix messages. Counted only: the replay's calls (grep) and the 18 files naming the index.
