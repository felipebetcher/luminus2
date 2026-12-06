# What a kept answer rested on

## 1. Bottom line

The `walked` memo keeps an answer found while a premise was taken to hold (`owed`), and nothing else in the check refuses it. That is a defect at the keep, not at the hit. The hit dropping `owed` does no harm once no such answer is kept. I could not make a program show it on the built compiler (nine tries, below). The `types` memo keeping a type that read a least kind is not a defect: the type holds the kind's entry, never its least value. The design closes the rest with three changes. One journal of reads gets two more notes, `unfinished` and `assumed`, each made by the one reader of its fact, and every hit passes on what it rested on. `leaned` stays on the walk's stack, as rustc's cycle heads do. `logged` becomes a proof type, because it records an effect and not a read.

## 2. The question

Every memo of the check should say, by its type, which changeable facts it read. No reader should have to remember to set a flag. Round one (`/tmp/luminus-synthesis/state.md`, R1) put everything into one journal. Its verifier left four things open:

- what a hit passes on;
- where the depth of `leaned` lives;
- the four predicates behind the five writers of `unwhole`;
- what rollback does to `logged`.

The verifier also named two possible defects that nobody had checked, and two memos that nobody had read, `ran` and `Keyed`.

## 3. What the code does today

**The journal** (`luminus_values/src/value.rs:98-107`, `answers.rs`). Four kinds of fact are noted where they are read: an unknown met (`met`), a refinement or a step past a variable (`refined_reads`), and the position (`positional`, an atomic counter). `reads_since` (value.rs:3004) is the only maker of `Reads`. `Answers::keep` (answers.rs:262) takes a `Reads`. The memo's `Lasting` has one constant, `WAITING`. On a hit, `Region::answer` (value.rs:3029) notes again `under`, `positional`, `passed` and the unknowns. So a hit already passes on what it rested on, for these four kinds. On rollback, "what was read stays read" (value.rs:2887): `met` and `refined_reads` are not truncated. The counters `dependent` and `passed` are restored, but they serve the cells (`Since`), not the readings.

**The flags kept by hand** (`luminus_conversion`):

- `unwhole`. It is saved, cleared and OR'ed around each `walk_from` (walk.rs:676-679). It is written at walk.rs:728, class.rs:978, built.rs:83 and kinds.rs:52,71. It is read by `walk_from` (walk.rs:683, refuses to keep), `final_answer` (walk.rs:1150) and `answered` (layer.rs:362-371).
- `leaned`. It is the lowest index of `walking.inside` that an assumption used (walk.rs:738). It is reset when a walk leaves its depth (walk.rs:681-682, 749-750).
- `owed`. It is set only by `premise` under `comparing` (judgment.rs:1341-1343), which then answers "holds". It is read only by `final_answer`.

**The effect.** The `types` memo keeps a type only where the walk logged nothing (forms.rs:1964). `LoggedSoFar` is three lengths of the count's log (log.rs:1300-1310, 2632).

**The other memos, all read:**

- Conversion: `pairs`, `types`, `neutral_types` and `called` are `Stable`. `compared_heads` and `walked` are `Waiting` (memos.rs:30-60).
- Region: `through` is `Stable` and `stuck` is `Waiting`. `mentions` and `suspended` are `Memo`s of no answer, whose cells the trail takes back (value.rs:2160-2200).
- The checker's index of hypotheses: `Indexed` holds a `Stamp`, which is `read_under` alone (`luminus_checker_state/src/kept.rs:43-70`, `unify.rs:1150-1225, 1677`). Unknowns are handled by its own blockers (`stuck`, `waited`).
- `Keyed` no longer exists. Only the list `TABLES` in `luminus_cli/tests/structure.rs:5220-5330` names it. `held` and `ByLocalNamed` I read only through that list: "which no refinement gives".
- `CountMemos::ran` (count/action.rs:96-106, 260-282; kept at typing/verdict.rs:61-65). It is a trailed table keyed by `Term`. Its `Leans` range is read again at each use against the members' decisions, as an Agda `Blocked` value is. It reads nothing else that may change.
- `by_type` (action.rs:120-141) is a plain `Map` with a hand guard: it keeps nothing where the type waits.

## 4. What others do

- **Gundry, McBride and McKinna, "Type inference in context"** (MSFP 2010; downloaded, §4.1 read). A statement is *stable* if every increase of information preserves it. Stability is proved by induction on derivations: conjunction preserves it (Lemma 2). Taken: a read that is not stable taints every answer built on it, so the note must travel outward through nested readings and through hits. Left: their contexts have no refinement that ends.
- **Lean 4** (`reference/repos/lean4`, read). `ExprDefEq.lean:2511-2549`: a defeq answer goes to a *transient* cache where the terms hold metavariables or the configuration is nonstandard, and to a *permanent* cache otherwise. The configuration is part of the key (`configKey`). `Basic.lean:2691-2702`: the transient cache is emptied at each `checkpointDefEq`. It holds only inside one call, because its answers depend on that call's state. This is the depth-relative case. `CoreM.lean:237-330, 436-455, 1016-1050`: while a computation records its dependencies, a read of an option outside the recording API panics. The recorded dependencies are "not restored by `SavedState.restore`, so that dependencies observed on a rolled-back path are kept". Taken: the mode of a question is part of the question; the one reader notes the read; notes survive rollback. Left: the panic at run time, since here a type can do the same work at compile time.
- **rustc's search graph** (`rustc_type_ir/src/search_graph/mod.rs`, read). Cycle heads are keyed by `StackDepth` and live in the stack entries (347-353). `update_parent_goal` (659-715) is "shared between actually evaluating goals and using existing global cache entries to make sure they have the same impact on the remaining evaluation". Only results with no heads reach the global cache, which "has to be completely unobservable" (11-13). `QuerySideEffect` (`rustc_middle/src/dep_graph/graph.rs:34-52`) stores the effects of a query to replay them on reuse. Taken: a hit passes on everything it rested on; depth-relative facts stay on the stack; an effect is not a read.
- **salsa** (`src/zalsa_local.rs:315-343, 445-469`, `durability.rs`, read). On a hit, `report_tracked_read` adds the memo's durability, `changed_at`, cycle heads and accumulated values to the active query. Taken: the same rule for hits. Left: revisions and durability. The check has no edits between runs; its "revisions" are refinements, solutions and moves of the position, which `Answers` already tracks.
- **Agda** (`Blockers.hs:74-79, 178-181`, read). `reduce` has no cache (`Reduce.hs`). What a result waits on travels inside the result (`Blocked'`). Taken: `ran` and the hypotheses already work this way and stay so.
- **Nominal Adapton** (Hammer et al., arXiv 1503.07792; downloaded, §2 read). Memoized inner computations "can only read and allocate references". Changes come from an outer layer. Taken: a walk that logs is outer-layer work and is not memoized, which is what `logged` encodes. The original Adapton paper (PLDI 2014) I did not get: its PDF link gave an empty file. I know it only from memory.

## 5. Verdicts on the two possible defects

**`walked` and `owed`: a defect, at the keep.** The comparing walk (`final_answer`, walk.rs:1131-1157) sets `Comparing(true)`. Under it, `premise` answers "holds" and sets `owed` (judgment.rs:1341-1343). Every nested `walk_from` then keeps its answer if `leaned >= depth && !unwhole` (walk.rs:681-689). `owed` is not tested. Only one judgment walk keeps: `one_value_walk`, with no facts and failing premises (judgment.rs:416-425, 1158-1160; the others set `keeps: false` at 384, 453 and 910). Outside a comparison, that walk fails at such a premise. Inside one, it keeps "holds". So a later `OneValue` question about the same value handle, outside a comparison, would read "holds". Conversion would then make two values one. The text says it must not: "any other has one where it has an instance of `OneValue` and the premises of the instance hold", and "conversion and the mend read none" of the facts (`language/proofs.md`, `OneValue`). Nothing resets `Comparing` inside the comparison (`Comparing(` is set only at walk.rs:1145). So a conversion nested in the comparing walk that asks `one_value_type` can also keep a `pairs` answer of "equal", and `pairs` is `Stable`.

The hit at walk.rs:663-673 drops `owed`. That would do no harm if no owed answer were kept. Every other kept `OneValue` answer comes from a walk with no facts and `Premises::Fail`, so it is final in any mode.

No program shows it yet. Values are not hash-consed (`Region::rigid`, value.rs:3910, pushes a new node), so the polluted key must be the very handle asked later. I tried nine programs under `/tmp/luminus-design/close-memos/owed/` (records whose recursive field meets the record at another argument; a token parameter asked by `one_token`; twin fields that share the argument handle). Each said LUS2001 where it should. The `tunings=all` net runs with `walked` off and finds no difference on the suite. So no program of the suite reaches the defect either.

One try, `twin2.lus`, instead **panicked** after 56 seconds: "a table holds fewer than 2^32 - 1 values" (`luminus_structures/src/id.rs:31`). It leaves out a token whose type is a recursive record. A bound must refuse, never panic. That is a separate defect for its owner.

**`types` and a least kind: not a defect.**

- Typing never branches on a least kind. `kind_read` refuses one as `Stuck` (kinds.rs:40-45).
- Where a function type's kind read something unfinished, `kind_of` makes a kind entry and returns `Kinded::Waits(unknown)` (count/log.rs:4126-4139). So the kept type names the entry, and its value is read wherever the type is used.
- Every class judgment that may read a least kind is an obligation of the count. It is judged under `answered` (log.rs:3989), and a walk that logged one is not kept (forms.rs:1964).
- The only readers of the dropped note are `walk_from`, `final_answer` and `answered`, all in conversion and the count. Typing sits above both, so no reading is open around a `types` hit to miss it.

**`ran`: not a defect** of what it rested on. It is keyed by `Term` alone, yet a body that runs reads only erased variables and keys from around it (`language/syntax.md:895-901`, LUS4004). Inside the check those are variables either way. Its blockers are read again at each use.

## 6. The design

Facts fall into four kinds, each with one home:

| fact | home | who notes it | a hit |
|---|---|---|---|
| refinement, unknown, position, passed (today) | region journal | the reader in `luminus_values` (today) | notes it again (today) |
| **unfinished**: a least kind, a `type` lacking constructors, a member declared ahead, a class not stated yet | region journal, a counter like `positional` | the one accessor of each fact, through a type `Least<T>` that cannot be read without noting | notes it again |
| **assumed**: a premise taken to hold under `comparing` | region journal, a counter | `premise`, the one place the assumption is made | never happens: no memo keeps it |
| **leaned**: a cycle assumption at stack depth *d* | `Walking::heads`, on the walk's stack | `walk_former`, its only writer | never happens: only answers with no outer head are kept |
| **logged**: an effect | the count's log | its pushers (today) | never happens: `keep` asks for a `Pure` |

```rust
// luminus_values/src/answers.rs
pub trait Lasting {
    const WAITING: bool;
    /// An answer that read a fact of the block in work that is only the least so far.
    const KEEPS_UNFINISHED: bool;           // no default: each memo decides
}
pub struct Stable;   // false, true   (as today)
pub struct Waiting;  // true,  true   (as today)
pub struct Final;    // true,  false  (`walked`, later `by_type`)
pub struct Reads { under, positional, passed, unknowns,
                   pub(crate) unfinished: bool, pub(crate) assumed: bool }
pub struct Kept<V> { answer, under, positional, passed, unknowns, unfinished: bool }

impl<K, V, L: Lasting> Answers<K, V, L> {
    pub fn keep(&mut self, key: K, answer: V, reads: Option<Reads>) {
        let Some(reads) = reads else { return };
        // An answer found under an assumption is not the answer of the question.
        if reads.assumed || (reads.unfinished && !L::KEEPS_UNFINISHED) { return; }
        ...
    }
}

// luminus_values/src/value.rs
pub struct Least<T>(T);                           // only the region makes one
impl<T> Least<T> { pub fn noted(self, region: &Region) -> T { region.read_unfinished(); self.0 } }
impl Region {
    pub(crate) fn read_unfinished(&self);         // AtomicU64, as read_position
    pub(crate) fn assume(&mut self);              // u64
    pub fn unfinished_since(&self, start: ReadingStart) -> bool;
    pub fn assumed_since(&self, start: ReadingStart) -> bool;
}

// luminus_conversion/src/walk.rs
pub struct Heads { lowest: usize }                // was `leaned`
impl Heads {
    fn lean_on(&mut self, at: usize);             // walk_former, at a cycle
    fn leave(&mut self, depth: usize) -> bool;    // true: the answer at `depth` leans on nothing further out
    fn alone<T>(check, f) -> (T, bool);           // final_answer: run with no head; did it lean?
}

// luminus_count/src/log.rs
pub struct Pure(());                              // only `logged_nothing_since` makes one
pub(crate) fn logged_nothing_since(&self, at: LoggedSoFar) -> Option<Pure>;
```

- **What a hit passes on.** Everything its entry carries, as salsa and rustc do. `assumed` and an outer head never reach an entry, so `walk_argument` never sees `rests` from a hit. That settles the verifier's dilemma.
- **Where the depth lives.** On the walk's stack. Whether an answer may be kept depends on the depth of the walk that keeps it, and only the driver knows that depth. A `Lasting` constant cannot say it.
- **The four predicates** stay four accessors. `kind_standing`, `former_whole`, the `Shape::Ahead` arm of `shape_of`, and the unstated-class arm of `stated_class` each return `Standing<T> = Final(T) | Least(Least<T>)`. They share one note because one event makes them all final (the block goes on), and all three readers consume it the same way.
- **Rollback.** Notes survive it, as `met` and Lean's `recordedDeps` do. `logged` stays a comparison of lengths. A counter would refuse after a given-up attempt, and an effect that was taken back is no effect.
- **Threads.** The region, the memos and the journal belong to one check (`Converting::new`, layer.rs:66-75). What crosses to another thread is the frozen block, which holds no `Reads` and no `Kept`. Nothing crosses.

## 7. Before and after

`walk_from` (walk.rs:656-690):

```rust
// before
let depth = self.walking.inside.len();
let before = std::mem::replace(&mut self.walking.unwhole, false);
let found = self.nested(|check| check.walk_shape(property, type_, shape));
let unwhole = std::mem::replace(&mut self.walking.unwhole, before);
self.walking.unwhole |= unwhole;
let answer = found?;
if self.walking.leaned >= depth {
    self.walking.leaned = usize::MAX;
    if !unwhole && let Some(kept) = property.kept(answer) { ... keep(.., reads) }
}
// after
let depth = self.walking.inside.len();
let answer = self.nested(|check| check.walk_shape(property, type_, shape))?;
if self.walking.heads.leave(depth) && let Some(kept) = property.kept(answer) {
    let reads = self.reads_since(start);          // `walked: Answers<_, Kept, Final>`
    self.conversion_memos.walked.keep((asked, type_), kept, reads);
}
```

`premise` (judgment.rs:1341) and `kind_of_class` (kinds.rs:48-57):

```rust
// before
if check.walking.comparing { check.walking.owed = true; return Ok(None); }
Kinding::Least(kind, _) => { self.walking.unwhole = true; Ok(kind) }
// after
if check.walking.comparing { check.state_mut().values().assume(); return Ok(None); }
Kinding::Least(least, _) => Ok(least.noted(self.state().region())),
```

`walk_inferred` (forms.rs:1950-1966):

```rust
// before
let logged = self.logged_so_far();
...
if typed.holding().is_none() && self.logged_so_far() == logged {
    let reads = self.reads_since(start);
    self.keep_type(key, typed.type_(), reads);
}
// after
if typed.holding().is_none() && let Some(pure) = self.logged_nothing_since(logged) {
    self.keep_type(key, typed.type_(), self.reads_since(start), pure);
}
```

`answered` and `final_answer` read `unfinished_since(start)`, `assumed_since(start)` and `Heads::alone`. The settings `Leaned`, `Unwhole` and `Owed` go.

## 8. What the compiler refuses after

- An answer found under `comparing` is kept by no memo. Today `walked` and `pairs` may keep one. That can only take back a wrong "one value" (proofs.md, `OneValue`). No program shows it yet.
- A hit of a memo that keeps unfinished answers now passes the note on. An outer `answered` then says `NotFinal` where a hit hides the read today, so the obligation is judged at the end of the block on final facts. This brings shortcut-on closer to shortcut-off, which the net already holds equal on the suite.

From `history.md`, the design would have made these fixes unwritable:

- `fde874d3e`: `keep_type` asks for a `Pure`.
- `3d83c708b`: a least kind cannot be read without its note.
- `56b16f537`: `by_type` as `Answers<_, bool, Final>`, which hangs on what it waits on, in place of a hand guard.
- `134bb1e44`: already the journal's.

## 9. Cost

These figures are counted from the code, not measured.

- Each note is one increment. `unfinished` is an atomic increment like `positional`, since `former_whole` reads through `&self`.
- `reads_since` gains two comparisons, and `Region::answer` one branch.
- `Entry` gains one `bool` and `Kept` one, which fit the padding beside `positional` and `passed`.
- No allocation, no `dyn` call and no `RefCell`. The hand save and restore at walk.rs:676-679 goes, along with three settings.
- Hits lost: answers found in comparing walks, and `walked` answers whose nested hits now carry `unfinished`. Measure them as memo hits on the library before and after. They should fall only there.

## 10. The moves in order

1. **Fix**: no memo keeps an answer found under `comparing`. Add `assumed` to the journal and refuse it in `keep`. Run `tunings=all`.
2. Add `unfinished` and `Least<T>`. Port the five writers and the three readers. Remove `Unwhole` and `Owed`. Give `walked` the `Final` lasting.
3. `Heads` in place of `leaned`, with its two resets.
4. `Pure` for `types`.
5. `by_type` under `Answers<_, bool, Final>`.
6. `Stamp` made from `Reads` (after experiment 3 below).

Each move is whole: it builds, keeps every test, and is checked by the `tunings=all` net.

## 11. What stays open

1. **A program for the `owed` defect.** Add a debug counter at walk.rs:683 for keeps with `owed` set. Run `judgments/`, `traits/` and `memory/` plus the library. A program that counts above zero, shrunk, is the test, with LUS2001 where today it is accepted. If no program counts, the fix still stands: today's code shows the keep is wrong.
2. **Whether `pairs`, `types` and `neutral_types` should refuse `unfinished`.** `single_type` reads a class through `kind_of_class` (convert.rs:3721-3735), so "equal as proofs" may rest on a least kind. Set `KEEPS_UNFINISHED = false` on each and run `tunings=all`. A verdict that changes is a defect, with its program.
3. **Whether `Stamp` should refuse `passed`.** Make it from `Reads` and run with `Shortcuts::kept` off against on.
4. **The panic of `twin2.lus`.** Its owner should find the bound that grows without refusing.

## 12. Claims

1. `walk_from` keeps on `leaned >= depth && !unwhole`, with no test of `owed`: walk.rs:681-689.
2. Under `comparing`, `premise` sets `owed` and answers "holds": judgment.rs:1341-1343.
3. Only `one_value_walk` keeps (`keeps: true`, no facts, `Premises::Fail`): judgment.rs:416-425, 1158-1160; `keeps: false` at 384, 453 and 910.
4. `Comparing(true)` is set at walk.rs:1145 only, and never set back to false inside: `grep -rn "Comparing(" luminus_conversion/src`.
5. A hit re-notes `under`, `positional`, `passed` and the unknowns, and nothing else: value.rs:3029-3041, answers.rs `Kept`.
6. Readings survive rollback: value.rs:2887-2895 ("What was read stays read").
7. `kind_read` refuses a least kind, and `kind_of` turns an unfinished kind into an entry: kinds.rs:40-45, count/log.rs:4126-4139.
8. `types` keeps only where nothing was logged, compared by lengths: forms.rs:1964, log.rs:1300-1310, 2632.
9. Region values are not hash-consed: value.rs:3910-3912.
10. Lean keys defeq by mode and empties the transient cache per call (ExprDefEq.lean:2511-2549, Basic.lean:2691-2702). A rustc cache hit has "the same impact" as an evaluation (search_graph/mod.rs:659-662). salsa reports a hit's dependencies to the active query (zalsa_local.rs:315-343).

I read the code and sources cited above. The hit losses and costs in §9 are counted from the code, not measured. The nine programs and the panic were run on `compiler/target/debug/luminus`.
