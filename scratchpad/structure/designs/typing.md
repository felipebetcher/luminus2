# The upper rules: typing, count, writer, the facade

## 1. Bottom line

The typing knot is one call. `Quote::restrict` calls `give_entry`, and `give_entry` reaches the driver of a finished term on its other branch. If that function is split in two, the knot of 103 items becomes two single recursions: the driver's walk (39 items) and quote's (30). `Typed` is walled at the crate (27,981 lines) when it could be walled at `typed.rs` (919 lines): 21 field reads in 6 files stand in the way. The count has no cycle at the grain of items (data 854 → layer 50 → rules 273 → door 159, 2 upward pairs). Its module cycle comes from three things: the replay's analyses take the whole `&mut Counting`, `Count` holds the replay engine, and `log.rs` mixes three tiers. A typing split into four crates by concept (kernel, cells, forms, finished) is 63 named pairs away from acyclic, and the wall to the checker survives it under four conditions. It costs 58 impls the language refuses, and the makers then become nameable by every rule crate, guarded by a test rather than the compiler. So it comes last, and only if an instruction count clears it.

## 2. What is there today (read: the files named; counted: the rest)

| Concept | Where (lines) | To the knot |
|---|---|---|
| Kernel of typing: `Typed`, `Made`, the makers (`typed`, `take`, `here`, `expected`) | `typed.rs` 919 | 2 in knot (`stated`, `write_back`), the rest below |
| Steps a driver advances: `InAttempt`, `Waiting`, `Next`, `GoesOn`, `Parts`, owed, brackets | `in_attempt.rs` 104, `waiting.rs` 383, `parts.rs` 286, `owed.rs` 382, `brackets.rs` 697 | below / beside |
| Layer state | `layer.rs` 363, `memos.rs` 99 | below |
| Open entries | `entries.rs` 635 | 6 in knot: the branch that checks |
| Scope of a sequence (`Names`, `Sequence`, `Binding`) | `forms.rs` 126–870, 1275–1762 | below |
| Small rules (`fits`, `is_sort`, `sort`, `mention`, `fields`) | `forms.rs` 870–1250, 1762–1843 | below |
| Driver of a finished term (`infer`, `check_term`, `walk_*`, `statements`) | `forms.rs` 1844–3471 | 39 in knot |
| Read-back: shape, quote, what is written beside a node | `shape.rs` 2,068, `quote.rs` 2,269, `writes.rs` 476 | quote 30 in knot |
| Rules of the calculus | `binders.rs` 1,268, `call.rs` 1,674, `join.rs` 758, `matching.rs` 2,544, `equality.rs`, `decided.rs`, `numbers.rs`, `proposition.rs`, `verdict.rs`, `keys.rs`, `declarations.rs` 886, `main_type.rs` 412 | matching 17, numbers 1, rest below |
| Termination, what may not end | `termination.rs` 1,490, `holds.rs` 884 | below |
| Memory cells | `cells.rs` 2,785, `cell_views.rs` 361, `divided.rs` 297, `tags.rs` 195, `known.rs` 100 | 5 in knot (`list`, `array`: the driver calls them, and they call `stated`) |
| Proposer's search | `search.rs` 240 | below |
| Count: event vocabulary and storage | `log.rs` 1–1884, `here.rs` 637, `action.rs` 1–108, `memos.rs` | no knot |
| Count: what the rules log | `log.rs` 1885–4369 (2,485 lines of `impl Counting`) | no knot |
| Count: replay engine and analyses | `replay.rs` 1–636, `replay/*` 2,691 | no knot |
| Count: settle, actions, constants, looks | `replay.rs` 637–1531, `action.rs`, `constant.rs`, `looks.rs` | no knot |
| Writer (holds nothing) | `writes.rs` 1,129, `proof.rs` 873, `applied.rs` 536, `rule_stands.rs` 1,181 | — |
| Rules top: admission, ends, copies, crossing, positivity, known names | `luminus_rules` 7,830 | — |
| Doors (one trait per layer, not re-exported) | `for_rules.rs`: typing 432, count 630, conversion 592, work 173, writer 46 | — |

**The knot, measured.** Run `typing/scripts/knotcut.py luminus_typing "Quote::restrict=>give_entry"`, which drops exactly one edge. The SCC of 103 becomes 39 (`forms` only) plus 30 (`quote` only). Every other cross-module edge in the knot points down: the driver calls into rules → `stated` → `write_back` → `stated_value` → `quote_naming`. The way back up is `quote::restrict` → `give_entry`, plus `entries::{read_at, operand_read}` → the driver.

**Cells are not beside.** The trial `typing/cells.md` gives a 75-pair cycle. Its sources are the driver (`infer_literal`, `infer_cut` and the like), `call::Function::ends` → `known::instruction`, and `main_type` → cells. `binders.rs:1237` asks `main_entered`, and that reads the cells. So cells sit above the kernel and below the rules of functions.

## 3. The target

### The wall: what holds and what it needs

The question was whether a maker can be `pub` in a core crate, left out of the facade's re-exports, so that the checker still cannot reach it. Yes, under four conditions:

1. **No maker is a `pub` inherent method or a `pub` field.** Method resolution needs neither a dependency nor a `use`. A `pub fn typed` on `Typing` could be called as `checker.typed(..)` through the deref chain. So makers are methods of a door trait, or free functions in a module the facade does not re-export. Today: `TypingForRules`, which offers no maker. `typed` stays `pub(crate)`.
2. **No re-exported trait has a door trait as a supertrait or in a `where`.** A generic bound elaborates supertraits: if the facade exported `trait CellRules: TypingForRules`, then `fn f<T: CellRules>` could call the makers. Today none does: `Driver`, `Reads`, `Layer`, `Nesting`, `Parts`, `GoesOn` and `SplitKind` name no door. Nothing checks this. Add it to `structure.rs`.
3. **No crate or module is re-exported whole if it holds a door.** `pub use luminus_values::enumerations` is safe. `pub use luminus_typing as typing` would not be.
4. **No checker crate depends on a rule crate except `luminus_rules`.** Today this is not tested. `luminus_checker → luminus_levels` already breaks it (`LeastRanks::new`, `definition.rs:281`). Add the manifest check the way `the_checker_reads_no_syntax_tree` does it (`structure.rs:4086`).

What does **not** hold: between rule crates, a `pub` door can be named by any crate that depends on the kernel. So once typing is several crates, "only `luminus_typing` code can call `typed`" becomes "only listed crates name the maker door", and that is guarded by a test, not by the compiler. That is the main argument for doing the typing split last.

### Crates

| Crate | Concept | Modules | Lines | Depends on |
|---|---|---|---|---|
| `luminus_count` | the log of the count, its one replay, and the readings of it | `vocabulary/`, `log.rs`, `replay/`, `layer.rs`, `logging/`, `settle.rs`, `actions.rs`, `constants.rs`, `looks.rs`, `logged.rs`, `paths.rs` (new), `for_rules.rs` | ~12,600 | conversion, work, values, terms, structures |
| `luminus_typing` (kernel) | `Typed` and its makers, the steps, the scope's names, the entries filled, read-back, termination | `typed.rs`, `steps/`, `entries.rs`, `scope.rs`, `readback/`, `termination/`, `forms.rs` (small rules), `search.rs`, `for_rules.rs` | ~13,000 | count, … |
| `luminus_cells` | memory cells (`language/memory.md`) | `cells/{frame, fields, cut_and_mend}.rs`, `views.rs`, `divided.rs`, `tags.rs`, `known.rs` | ~3,700 | typing |
| `luminus_forms` | the rules of the calculus | `sequence.rs`, `binders.rs`, `call.rs`, `join.rs`, `matching.rs`, `equality.rs`, `decided.rs`, `declarations.rs`, `main_type.rs` | ~9,100 | cells, typing |
| `luminus_finished` | the driver of a finished term, and the check of a term given whole | `walk.rs`, `given.rs` | ~1,800 | forms, cells, typing |
| `luminus_writer` | what writes for a proposer. `Writing` is gone: its rules are functions over `&mut Typing` | `writes.rs`, `proof.rs`, `applied.rs`, `rule_stands.rs` | ~3,800 | finished, forms, typing |
| `luminus_rules` | admission and the facade | `admission/{check, ends, admitted}.rs`, `copies.rs`, `crossing.rs`, `positive.rs`, `termination.rs`, `declaring.rs`, `known.rs`, `lib.rs` | ~7,800 | all of the above |

`typing/split_v4.txt` measures this (`scripts/upward2.py`, order kernel → cells → forms → finished → writer → rules). It leaves 63 upward pairs, and each has its move:

- 13 are door methods of the flat `TypingForRules` that forward to other concepts (`frame`, `probe`, `check_term`, `decided_goal`, `read_at`, …). Each crate gets its own door.
- 32 name `Writing`. They go when the struct goes.
- 4 are `give_entry`/`shown`/`written_back` reaching the branch that checks. The split of §4.1 removes them.
- 11 are the reading of a closed goal (`decided::Closed`), and 1 is `bound_equations`. Both move into the kernel.

Writer stays a crate on purpose. It has no maker door, so the compiler keeps "the writer makes no `Typed`" true. The first round's verifier showed that merging it into rules opens `admit_block` to it.

### The count's tiers

The order is vocabulary → log storage → replay → layer → logging rules → door. `typing/count_modules_target.txt` with `scripts/modscc.py` shows what still holds the 18-module cycle after `log.rs` is split:

- replay/* → `Counting` and its rules: 133 pairs. The analyses take `&mut Counting` only for `count`, `fault`, `is_constant`, `stuck_*`, `holds_code`, `field_type`, `fitting`, `tagged` and `lean`, and for the conversion layer beneath.
- `Count` → `Engine`, `Copy`, `Demanded`: 8 pairs.
- `layer` → logging: 4 pairs (`member_inside_begins` and `_ends`, `logged_at`).
- `vocabulary` ↔ `here` through `Computes`: about 8 pairs.

### The facade

Today it re-exports 622 names, flat, from nine crates (typing 172, terms 115, work 93, conversion 68, values 63, rules 43, count 28, writer 23). The target groups them into `pub mod` by concept: `terms`, `values`, `conversion`, `count`, `typing`, `cells`, `forms`, `finished`, `proposing`, `blocks`, `check`. A driver's imports then say which concept it uses. It exports no door, no maker and no builder. It adds `count::PathsRead` (below).

### The path index

Lines 120–607 and 719–800 of `path_index.rs` (about 570 lines) read the log and nothing else. They call `log_kept_through`, `log_length`, `log_stamp`, `logged_in`, `record_placed`, `record_first`, `record_within`, `record_writing`, `record_counted` and `logged_before`, all of them the count's own read-only view. So they become `luminus_count::paths`, over `&Counting`, beside `logged.rs`, whose top already describes this index. The checker keeps the asking half (`spent`, `spent_after`, `asked`, `later`, `OnThePath`, `StandingAt`, `Point`), about 370 lines, which uses `Stopping`, `held` and `Later`. The index stays in `CheckerState`: only a search asks it.

## 4. Before and after

### 4.1 The knot: `luminus_typing/src/entries.rs:371`

Before, one function with two jobs:

```rust
pub(crate) fn give_entry(&mut self, unknown: Unknown, value: Inferable, showing: Showing<'_>) -> Result<(), Refusal> {
    let (type_, environment, refined) = self.open_entry(unknown, value.term())?;
    let shown = match showing.0 {
        Shows::Nothing => {
            self.refined_as(refined, |check| check.checked_given(unknown, value, type_, environment))?;
            return self.read_where_it_stood(unknown, value.term(), type_, (environment, refined));
        }
        Shows::Part(part) => part.made.environment == environment && part.type_ == type_
            && self.state().region().encloses(part.made.refined, refined),
        Shows::Type(shown) => shown == type_,
    };
    ...
```

After. The kernel fills an entry, and the driver checks a value no rule typed:

```rust
// luminus_typing (kernel), entries.rs: no walk, no driver
pub enum Shown<'a> { Part(&'a Typed), Type(Value) }
pub(crate) fn fill_entry(&mut self, unknown: Unknown, value: Inferable, shown: Shown<'_>) -> Result<(), Refusal> {
    let (type_, environment, refined) = self.open_entry(unknown, value.term())?;
    let fits = match shown {
        Shown::Part(part) => part.shows(type_, environment, refined, self.state().region()),
        Shown::Type(shown) => shown == type_,
    };
    if !fits { return Err(Wrong::Given(Given::Type).into()); }
    self.filled(unknown, value);
    Ok(())
}
// luminus_finished, given.rs: the one caller with nothing shown (writer/writes.rs:219)
pub fn give_checked(check: &mut Typing<'_>, unknown: Unknown, value: Inferable) -> Result<(), Refusal> { ... }
```

`quote::restrict` (`quote.rs:1631`) calls `fill_entry`. The type now says what `Showing::Nothing` used to say at run time: the kernel cannot check a term.

### 4.2 The wall of `Typed`: `typed.rs:106`

Before, the fields are `pub(crate) term`, `type_`, `made`, `value`, and `Made`'s eight fields are `pub(crate)` too. Readers outside `typed.rs` include `entries.rs:393` (`part.made.environment`, `part.type_`, `part.made.refined`), `declarations.rs` (`made.attempt`, `term`) and `forms.rs` (`made.depth`, `made.frame`).

After, the fields are private to `typed.rs`. Each of the 21 reads becomes a method that says what is asked, for example `Typed::shows(type_, environment, refined, region) -> bool` in place of `entries.rs:393–395`. Where a field could be written changes from 36 files to 1. No program changes.

### 4.3 The count's replay: `luminus_count/src/replay.rs:414`, `replay/uses.rs:308`

Before, every hook takes the layer:

```rust
trait Analysis<'s> {
    fn left(&mut self, check: &mut Counting<'s>, paths: &Paths, events: &[Event], entered: Entered) -> Rule<()> { Ok(()) }
    ...
}
// uses.rs:324
&& check.leaves_a_part(whole, field)? { check.fault(FaultKind::PartLeft, None, None); }
```

After, the replay says what it needs, as `rustc_pattern_analysis` does over `PatCx`:

```rust
// replay/context.rs: below the layer
pub(crate) trait Replaying<'s>: ConvertingLayer<'s> {
    fn log(&self) -> &Count;
    fn fault(&mut self, kind: FaultKind, local: Option<Local>, other: Option<Spot>);
    fn is_constant(&mut self, binder: u32) -> bool;
    fn holds_code(&mut self, type_: Value) -> Rule<bool>;
    // stuck_where_paths_meet, field_type, fitting, tagged, kind_value, lean, leaves_a_part
}
trait Analysis<'s, C: Replaying<'s>> {
    fn left(&mut self, check: &mut C, paths: &Paths, events: &[Event], entered: Entered) -> Rule<()> { Ok(()) }
}
// rules tier: impl<'s> Replaying<'s> for Counting<'s> { ... }  (one impl)
```

There is one impl, so this compiles to the same calls (static dispatch, one instance). The engine and the copies move from `Count` to `Counting`.

### 4.4 Admission: `luminus_rules/src/admitted.rs:435`

`pub(crate) fn admit_block`, `held_shape` (`:463`), `admit_shape` (`:497`), `Check.ended` (`check.rs:29`) and `Ended`'s fields (`ends.rs:75–90`) become `pub(in crate::admission)`, with `check.rs`, `ends.rs` and `admitted.rs` under `admission/`. Today the only callers are `ends.rs:787` and `:841`.

### 4.5 A step, if typing is split: `forms.rs:435`

`impl InAttempt<Binding> { pub fn answer(..) }` is an inherent impl of a kernel type. Rust refuses it in `luminus_forms`. 23 of the 36 such impls are `answer`. They become one sealed kernel trait, `Answer { type Part; type Next; fn answer(step: InAttempt<Self>, check, part) -> Rule<Self::Next>; }`, with `impl<S: Answer> InAttempt<S> { pub fn answer(..) }` in the kernel, so the driver's call `step.answer(check, part)` does not change. The other 13 become associated functions of their step type. This follows the pattern `Parts`, `Closing` and `GoesOn` already use.

## 5. What gets better, in counts

| Measure | Today | After | How |
|---|---|---|---|
| Typing knot | 103 items | 0 beyond two self-recursions (39, 30) | `knotcut.py` |
| Files that can write `Typed`/`Made` | 36 (27,981 lines) | 1 (919) | `names` table, field reads |
| Count module cycle | 18 of 20 | 0 (claimed; the 153 pairs holding it are listed in §3) | `modscc.py` |
| Count items going up the tiers | 2 | 0 | `tiers.py` |
| Largest file | `log.rs` 4,369; `forms.rs` 3,524 | `cells.rs` 2,785 (split in 3), `matching.rs` 2,544 | `wc -l` |
| Deref chain links | 6 (Work…Writing, Check) | 5 | `check.rs:93` |
| Door lines with duplicated signatures | 1,873 | − 46 (writer). With the typing split, +3 doors | `wc -l` |
| Code that can mint `Admitted` | 19 `pub(crate)` items of rules | 3 files | grep |
| Checker's reading of the log | 939 lines in checker_state | ~370; ~570 in count | line ranges above |
| Typing as crates (last move) | 1 crate, 28k | 4 crates: 13.0k / 3.7k / 9.1k / 1.8k; 0 cycles after the 63 pairs; 58 impls to rewrite; 129 items behind doors | `split_v4.md` |

## 6. What it costs to run

The moves 1–8 below change no hot path. A private field read becomes a method in the same crate. `Replaying` has one impl and is static. Splitting a function in two adds no call on any path that exists today. Not measured, read.

The typing split (move 9) does touch a hot path. `typed`, `take`, `here`, `expected` and `asked_at` run for every part. Today cells and forms call them inside one crate. After the split those are calls across a crate, which are not inlined unless the functions are marked `#[inline]`. The count of instructions on the program suite, before and after, decides it. I did not run it.

## 7. The moves in order

1. Split `give_entry` into `fill_entry` and `give_checked`, and `shown` and `written_back` the same way. Check: `knots.py` shows the typing knot at 39 and 30.
2. Make the fields of `Typed` and `Made` private to `typed.rs`: 21 reads become methods.
3. Fold `admission/` under `pub(in crate::admission)`.
4. Route `LeastRanks` through the facade. Add the manifest test and the supertrait test (conditions 2 and 4).
5. Split `forms.rs` into `scope.rs`, `forms.rs`, `sequence.rs` and `finished.rs`. Move `Callee`, `argument_ends`, `decided::Closed` and `bound_equations` down, and `known::instruction` into `call.rs`.
6. Count: split `log.rs` into `vocabulary/`, `log.rs` and `logging/`. Move `Computes` to `here`. Move the engine and the copies to the layer. Add `Replaying`. Check: `modscc.py` finds no cycle.
7. Move the path index's reading to `luminus_count::paths` (with the checker designer).
8. Remove `Writing`: the writer's methods become functions, the `CHAIN` row and `WritingForRules` go. Group the facade into concept modules.
9. Split typing into four crates: `Answer` for the steps, functions in place of the 21 `impl Typing` blocks, a door for each crate, `#[inline]` makers. Gated on the instruction count.

## 8. What I rejected

- Splitting typing by layer of modules: 26-pair cycle, 79 refusals (`proposal_typing_layers.md`).
- Cells alone as a crate: a 75-pair cycle, because the driver and `main_type` sit inside typing.
- Merging writer into rules: it would reach `admit_block`.
- Merging writer into typing: it would reach `typed`. Kept as a crate without its struct.
- Typing's rules as extension traits: every signature written twice. Free functions are the same with one signature.
- A module-order test inside one crate: a method call through `self` names no path, so a text test cannot see it. Only crates enforce order.

## 9. What I could not settle

- Whether move 9 pays. That needs the instruction count of the suite with and without `#[inline]` makers, and rustc's rebuild instructions after touching `cells.rs`.
- Whether the replay and `paths.rs` can share one reading of "where control never gets". They read the same events (`LoggedEvent::Unreached`, `JoinEnds`). That needs a reading of `replay.rs` near 1,055 against `path_index.rs:566`.
- `luminus_decide` depends on `luminus_terms` directly, so it can name `TermBuilder`. That belongs to the decide area.
- The 153 count pairs and the 63 typing pairs come from `names`/`uses`. Calls through traits are not in them, so a few may be missing.

## 10. Claims

1. The typing knot splits into 39 + 30 when only `Quote::restrict → give_entry` is dropped. `python3 /tmp/luminus-design/typing/scripts/knotcut.py luminus_typing "Quote::restrict=>give_entry"`
2. `quote.rs:1631` calls `give_entry` with `Showing::of_type`. Only `writer/writes.rs:219` passes `Showing::nothing()` outside tests. `grep -rn "give_entry" compiler/crates --include=*.rs`
3. `Typed`'s fields are `pub(crate)`, and the only struct literal of `Typed` is in `typed.rs`. Fields read outside it: 13 pairs for `Typed` and 8 for `Made`, in 6 files. `typed.rs:106–122` and the `names` query in the scripts.
4. `TypingForRules` offers no `typed`. `grep -o "^    fn [a-z_]*" luminus_typing/src/for_rules.rs`
5. No exported trait has a door supertrait (`brackets.rs:688`, `ends.rs:1001`, `work/layer.rs:366,419`), and nothing tests for it.
6. No test checks the checker's manifests against rule crates. `luminus_checker` depends on `luminus_levels`. `structure.rs:4086` checks syntax only, and the `dependencies` table shows the rest.
7. The count at item tiers: data 854, layer 50, rules 273, door 159, upward 2. `python3 typing/scripts/tiers.py luminus_count "layer::Counting" layer`
8. The replay's hooks take `&mut Counting` (`replay.rs:418–524`). `Count` holds the engine (`replay.rs:654–658`).
9. `split_v4.txt` leaves 63 upward pairs, in the classes of §3, and propose gives 58 refused impls (36 `InAttempt`). `typing/split_v4.md` and `scripts/upward2.py`.
10. `path_index.rs:224–243` and `719–800` reach the checker only for the count's log view. `binders.rs:1237` asks `main_entered`, which reads the cells (`main_type.rs:96`).

I read: the files cited by line. I only counted: the per-file tables, the pair classes, and the line totals of the target crates, which I added up from ranges and which could be off by a few hundred.
