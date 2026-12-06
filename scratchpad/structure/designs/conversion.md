# Conversion and the work beneath it: the target structure

## 1. Bottom line

Most of the knot is real recursion, not something the layer struct makes up. Weak head, its steps, conversion, the reading of a type, and linear arithmetic call each other because the theory defines them that way. Tried as four crates, they form one cycle with a cut of 623 pairs, so they stay one crate. Inside it they become four folders by concept, and no file is longer than about 1,400 lines. Layout and `rep` (2,546 lines) are different: they hang on the knot by one dispatch (`computed_call`). They become `luminus_layout`, a crate above conversion, which the core reaches through one stated need (`Externals`, two function pointers). With that cut the knot drops from 255 to 219 items. `luminus_work` is cut in the right place but carries a stray module and a name that says nothing. The certificate check moves to arithmetic, `run.rs` splits in two, and the crate becomes `luminus_block_in_work`.

## 2. What is there today

I read all of `layer.rs`, the module header of every file, `walk.rs:194-760`, `judgment.rs:279-505`, `equation.rs:195-420`, `layout.rs:615-640` and `1060-1180`, `kinds.rs:40-78`, `level.rs:75-100`, and the `Work` struct. The rest I only counted.

| Concept | Files (lines) | Lines | Knot items | Writes `Converting` state? |
|---|---|---|---|---|
| Reduction: weak head and the steps a rule that compares takes | weak_head 376, spine 275, computation 897, cast 379, proposition 104, checked 265, calls 67, addresses 510, equation 1337, floats 140 | 4,350 | 46 | no (equation: one memo) |
| Comparison: the conversion machine, blocked pairs, unification, levels | convert 4869, undecided 494, unify 379, values_of 129, level 455 | 6,326 | 63 | yes: `comparisons`, `comparing`, levels |
| Types as conversion reads them | telescope 582, constructors 408, walk 1405, built 185, class 1051, kinds 109, judgment 1572, mentions 653, goals 343, equality 1629, known 722 | 8,659 | 66 | `walking` (walk, judgment, and the flags in built/class/kinds) |
| Arithmetic: the one reader of numbers and propositions, atom keys | reading 4832, atom_keys 563, arithmetic 178, numbers 108 | 5,681 | 49 | no |
| Layout and `rep` | layout 1803, layout_node 205, rep 538 | 2,546 | 31 | no |
| The layer | layer 502, memos 166, sites 23, for_rules 592, lib 50 | 1,333 | 0 | owns it |

Totals: 28,895 lines and 255 knot items, both of which match the brief.

Three facts decide the design:

- **The struct is a namespace for most of the crate.** 26 files with 15,916 lines (55%) read or write no field of `Converting` (grep for `.conversion_memos|.comparisons|.comparing|.walking|.keeping|levels_refused|.kept()`). They are methods of `Converting` only so they can call `weak_head`, `evaluating` and each other. The brief reads this correctly.
- **The recursion under the namespace is still real.** I tested the four concept groups as crates (`conversion/folders.txt`). They form one cycle whose exact cut is 623 pairs: types to reduction 169, types to comparison 106, reduction to comparison 43, plus reduction and comparison into arithmetic, 47. Each direction is a rule of the language:
  - Cast-Reflexivity and the rows of `Equal` compute by conversion of types (CIC^obs).
  - A rule of computation fires by comparing its left side (`computation.rs:665` `calls_one` to `convert.rs:954` `written_compared`). Agda's non-linear rewriting matches the same way, with `equalTerm`.
  - Conversion has eta for types of one value (`judgment.rs:416` `one_value_walk`) and proof irrelevance (`class_of`).
  - Numbers are compared by their linear forms (`convert.rs:1092` `turn_steps` to `reading.rs` `linear_one`), whose atoms are compared by conversion.

  Lean's kernel (`type_checker.cpp`), Rocq's kernel library and Agda's `TypeChecking` keep this recursion in one library, split into modules.
- **The two edges that halve the knot are entries, not seams.** `run` to `machine` (`convert.rs:982`) is the one door into the conversion machine. `called_value` to `computed_call` (`equation.rs:263`) is the one door into the built-in externals. Of the 17 cut edges, 11 are a wrapper calling its body through `nested`, the stack guard (`laid` to `laid_here`, `walk` to `walk_from`, `value_form` to `value_form_here`). The cut finds where each recursion enters, not where a concept ends.

### Sub-knots, once the two edges are removed

- **102 items**: weak head, steps, `Equal` rows, walk, telescope. This is the core and stays as it is.
- **26 items**: the number reader (`read_number` with `reading.rs` and `atom_keys.rs`). This is the arithmetic folder.
- **6 items**: `laid*`, layout's own recursion over a type. This goes with `luminus_layout`.
- **4 items**: `proved_closed`/`refuted_closed`.
- **3 items**: `sides_*` in `convert.rs`.

The last two are inner recursions on nested data and need no change. Only one joining edge should become a stated need: `computed_call` to `layout_call`/`rep_call`. The others are the theory.

### `luminus_work`

`luminus_work` (3,879 lines, no knot) is the ground state of one check:

- the block being written: `builder.rs` `Writer`, `entries.rs`;
- what the check is given: `stated.rs` rows, `rules_in_force.rs`, the index of the rules of computation;
- its bounds and its answers: `run.rs`;
- the layer: `layer.rs` `Work`;
- one stray: `certificate.rs` (422 lines), a pure check of an arithmetic certificate. It names only `luminus_terms::arithmetic` and `luminus_structures` (`certificate.rs:65-66`), and its readers are `reading.rs:186`, `typing/decided.rs:48` and the rules' re-export.

Every crate that uses work also uses conversion. The wall still pays: `Work`'s fields and `Writer` are private (only the rules write a term). So the cut is right.

`luminus_values` gives conversion 454 items. Most are `value` (265) and `evaluate` (75): the representation and its machine, read by its one interpreter. I do not narrow that boundary (section 8).

## 3. The target

| Crate | Concept | Lines | Depends on |
|---|---|---|---|
| `luminus_block_in_work` (was `luminus_work`) | One check's ground: the block being written and its unknowns, what the check is given, its bounds, and what a rule answers | ~3,460 | values, levels, terms, structures |
| `luminus_conversion` | Definitional equality: weak head, conversion, the reading of types it needs, the one reader of arithmetic | ~26,770 | block_in_work, values, levels, terms, structures |
| `luminus_layout` (new) | `layout(T)` and `rep(T, v)` as computed externals, and how a value crosses to C | ~2,600 | conversion, block_in_work, values, terms, structures |

The order of the rules becomes: block_in_work, conversion, layout, count, typing, writer, rules. `luminus_count` already names `layout::Laying` (in `replay::compiled`) and typing names `tag_bytes`, so both point down to `luminus_layout`.

```
luminus_conversion/src/
  lib.rs  layer.rs  memos.rs  sites.rs  for_rules.rs
  reduction/   weak_head.rs  spine.rs  rules_of_computation.rs (computation.rs)
               externals.rs (equation.rs + the Externals need)  floats.rs
               steps/ cast.rs  case_on_proof.rs (proposition.rs)  checked.rs  calls.rs
                      addresses.rs  held.rs (convert.rs 3929-4166: held_call,
                      operands_step, repeated_step, opened_neutral, which
                      spine::compared_step calls 24 times)
  comparison/  machine.rs (convert.rs 1-1365: Step, Turn, Rest*, run, machine, resume)
               arguments.rs  equalities.rs  waiting.rs  spines.rs  heads.rs  opened.rs
               one_value.rs  readings.rs (convert.rs 3469-3666: reads_since, different,
               the one maker of `No`)  undecided.rs  unify.rs  values_of.rs  levels.rs
  types/       telescope.rs  constructors.rs (+ constructors_laid, ConstructorsLaid,
               Waiting, from layout.rs)  walk.rs  built.rs  class.rs  kinds.rs
               judgment.rs  mentions.rs  goals.rs  equality_rows.rs (equality.rs)
               known.rs (+ layout_member)
  arithmetic/  reader.rs  propositions.rs  polynomials.rs  quotients.rs  fractions.rs
               depth.rs  held.rs  (reading.rs, split along its own ** sections)
               atom_keys.rs  layers.rs (arithmetic.rs)  numeric.rs (numbers.rs)
               certificate.rs (from luminus_work)

luminus_layout/src/
  lib.rs  rule.rs  records.rs  crossing.rs (layout.rs 1692-: CType)  nodes.rs (layout_node.rs)
  rep.rs  for_rules.rs (the facade of layout, as conversion's)

luminus_block_in_work/src/
  lib.rs  layer.rs  writer.rs (builder.rs: it holds `Writer`)  entries.rs
  rows.rs (stated.rs)  rules_in_force.rs  refusal.rs (run.rs: Wrong, Refusal, Rule,
  FaultKind, Given)  limits.rs (run.rs: Limits, Budget, Tuning, Shortcuts, Woken,
  Replayed, Collection)  for_rules.rs
```

The folder names are the concepts of `architecture.md`. Each folder gets a `CLAUDE.md` of a few lines naming what goes wrong there. In `comparison/`, for example: a rule that answers a difference begins its reading through `readings.rs`.

## 4. Before and after

### 4.1 The one stated need: externals (`equation.rs:314-322`)

Before:

```rust
    fn computed_call(
        &mut self,
        member: crate::value::RigidNode,
        runs: &[crate::value::Arguments],
        call: Option<Value>,
    ) -> Result<Option<Value>, Wrong> {
        match self.known_name(member.global()) {
            Some(Known::Layout) => return self.layout_call(member, runs),
            Some(Known::Rep { .. }) => return self.rep_call(member, runs),
```

After, in `luminus_conversion/src/reduction/externals.rs`:

```rust
/// A declared function whose call a crate above conversion computes,
/// given with the check (`Converting::new`) by whoever builds it.
pub type Computes = for<'s> fn(
    &mut Converting<'s>, RigidNode, &[Arguments],
) -> Result<Option<Value>, Wrong>;

/// The externals conversion opens and does not define: `layout(T)` and
/// `rep(T, v)` (`luminus_layout`).
#[derive(Clone, Copy)]
pub struct Externals { pub layout: Computes, pub rep: Computes }

    // computed_call
        match self.known_name(member.global()) {
            Some(Known::Layout) => return (self.externals.layout)(self, member, runs),
            Some(Known::Rep { .. }) => return (self.externals.rep)(self, member, runs),
```

In `luminus_layout/src/lib.rs`:

```rust
pub const EXTERNALS: Externals = Externals { layout: rule::layout_call, rep: rep::rep_call };
```

`luminus_writer/src/layer.rs:33` becomes `Converting::new(work, keeping, luminus_layout::EXTERNALS)`.

The language refuses an inherent impl of `Converting` outside its crate (4 impls in `conversion/layout_a.md`). So layout's methods become free functions over `&mut Converting<'s>`, as `layout_call` is above. What they call of conversion goes through `ConvertingForRules`: 26 methods today `pub(crate)`, such as `weak_head`, `telescope_of`, `closed_integer`, `needs_tag` and `known_name`. They are not made `pub`, because a `pub` inherent method of `Converting` would reach the driver through `Deref`. The facade is not re-exported by `luminus_rules`, so the wall keeps its meaning.

### 4.2 The walk owns its stacks (`judgment.rs:416-431`, three more at 386, 444-470, 912)

Before:

```rust
    pub(crate) fn one_value_walk(&mut self, type_: Value) -> Rule<bool> {
        let mut read = Vec::new();
        let mut judging = Judging { judgment: Judgment::OneValue, /* … */ keeps: true };
        let made = self.walking.made.len();
        let found = self.walk(&mut judging, type_);
        self.walking.made.truncate(made);
        Ok(found?.is_none())
    }
```

After: the fields of `Walking` are private to `types/walk.rs`. The walk offers the one scope that hands out what it made and takes it back. It allocates nothing, unlike a returned `Vec`, because `one_value_walk` sits under conversion's eta.

```rust
    /// A walk whose caller reads the variables it made, which end with it.
    pub(crate) fn walk_reading_made<P: Property<'s>, T>(
        &mut self, property: &mut P, type_: Value,
        read: impl FnOnce(&mut Self, Rule<P::Answer>, &[(Local, Option<FieldPlace>)]) -> T,
    ) -> T {
        let from = self.walking.made.len();
        let found = self.walk(property, type_);
        let made = std::mem::take(&mut self.walking.made);  // O(1), put back below
        let answer = read(self, found, &made[from..]);
        self.walking.made = made;
        self.walking.made.truncate(from);
        answer
    }

    pub(crate) fn one_value_walk(&mut self, type_: Value) -> Rule<bool> {
        let mut judging = Judging::of(Judgment::OneValue, &[], true);
        self.walk_reading_made(&mut judging, type_, |_, found, _| Ok(found?.is_none()))
    }
```

This removes 4 hand-kept pairs and 10 of the 14 writes of `walking` outside `walk.rs`. The other 4 are the `unwhole`/`owed` flags (built 83, class 978, kinds 52 and 71, judgment 1342), which I leave open (section 9).

### 4.3 Levels as a type of their own (`layer.rs:37-50`, `113-120`, `480-484`; `level.rs:80-97`)

Before: `Converting` holds `keeping: Option<Box<Keeping>>` and `levels_refused: u32`. The doc comment says the refusals are "counted by `level.rs` alone", and nothing enforces it. `level.rs` asks `if !self.keeps_facts() { return Ok(true) }` and then `match self.kept() { Some(..), None => Ok(true) }`, which is the same question twice, in 5 functions.

After, in `comparison/levels.rs`:

```rust
/// The facts about levels a check keeps, and the refusals counted since.
pub(crate) struct Levels<'s> { keeping: Option<Box<Keeping<'s>>>, refused: u32 }
pub(crate) struct LevelsMark { facts: Option<luminus_levels::Mark>, refused: u32 }

impl<'s> Levels<'s> {
    pub(crate) fn mark(&self) -> LevelsMark { /* … */ }
    pub(crate) fn back(&mut self, mark: LevelsMark, keep_facts: bool) { /* … */ }
}
```

`Converting { below, externals, memos, comparison, walking, levels }`. The checkpoint calls `self.levels.mark()` and `back`, so `layer.rs` names no field of levels. Each `level.rs` function opens with `let Some(kept) = self.levels.kept() else { return Ok(true) };`, one read where there were two. The type now does what the comment promised. `Comparisons` and `comparing` become `comparison: comparison::State` the same way, private to `machine.rs`, with `levels_aside` read through one method.

## 5. What gets better, in counts

| Measure | Today | After | How |
|---|---|---|---|
| Knot of conversion | 255 items | 219 (+6 inside layout) | `scripts/after.py` with `computed_call>layout_call`, `computed_call>rep_call` removed |
| Lines in the conversion crate | 28,895 | ~26,770 | minus 2,546, plus 422 |
| Largest file in conversion | 4,869 (`convert.rs`), 4,832 (`reading.rs`) | ~1,400 (`machine.rs`) | split along existing `**` sections; line ranges from `grep -n fn` |
| Files over 1,500 lines | 6 | 0 (layout's 1,803 splits in three) | wc |
| Pairs from conversion into layout | 34 (one module of a cycle) | 0 named. 2 calls through `Externals` | `conversion/layout_a.md`. 21 judgment pairs leave with `constructors_laid`/`layout_member`. 11 facade pairs leave with layout's own facade |
| Lines that are methods of `Converting` without reading its state | 15,916 | 15,916 | unchanged: they stay methods, now grouped by concept |
| Writes of `walking` outside `walk.rs` | 14 lines in 5 files | 4 lines in 4 files | grep `walking\.` |
| Hand-kept set-and-put-back pairs in conversion | 4 (`made`) + 2 (`comparing`, `convert.rs:986/996`, `1101/1203`) | 0 of these 6 | the `made` scope; `comparing` becomes a `Setting` private to `machine.rs` |
| `keeps_facts()` then `kept()` | 5 | 0 | `level.rs` |
| What `luminus_work` holds off its concept | 422 lines | 0 | `certificate.rs` moves |

Module cycles inside conversion stay: 36 of 37 modules today, and four folders in one cycle after. I measured that cycle (623 pairs) and kept it on purpose, because it is the theory's own recursion.

## 6. What it costs to run

- **Externals.** One indirect call through a `fn` pointer in place of a direct call, in `computed_call` only for `layout` and `rep`. That point is behind the `called` memo (`equation.rs:283-292`), so it runs once per call shape. There is no allocation, no `dyn` vtable and no `RefCell`. It adds one load and one indirect branch per memo miss. I did not measure instructions, because the brief allows no run.
- **Layout through the facade.** Trait methods with a body that forwards, on a concrete type, are statically dispatched. No cost.
- **`walk_reading_made`.** It is generic and monomorphized. The `mem::take` and put-back are O(1) and allocate nothing. The answer and the order of `made` are unchanged.
- **`Levels` and `comparison::State`.** Same fields, same layout, same checkpoint work.
- **File and folder moves.** None.

No conversion loop and no weak head changes.

## 7. The moves in order

Each move builds and passes by itself.

1. `luminus_work`: move `certificate.rs` into conversion's `arithmetic/`, then re-export it from `luminus_rules` as today. Mechanical.
2. Rename `luminus_work` to `luminus_block_in_work`, `builder.rs` to `writer.rs`, `stated.rs` to `rows.rs`, and split `run.rs` into `refusal.rs` and `limits.rs`. Mechanical. Update `architecture.md`.
3. Conversion folders: move files into `reduction/`, `comparison/`, `types/` and `arithmetic/` with no code change, and move the four held steps from `convert.rs` into `reduction/steps/held.rs`. Mechanical.
4. Split `convert.rs` and `reading.rs` along their `**` sections. Mechanical, `pub(super)` where needed.
5. Move `constructors_laid`, `ConstructorsLaid` and `Waiting` to `types/constructors.rs`, and `layout_member` to `known.rs`. Small.
6. `Levels`, `comparison::State`, and private `Walking` with `walk_reading_made`. Local redesign, one per commit.
7. Add `Externals`. `computed_call` calls through it, and the writer passes a table that still points at conversion's own `layout_call`/`rep_call`. Behaviour is unchanged.
8. Make `luminus_layout`: move the three modules, turn their impls into free functions over `&mut Converting`, add 26 forwarding methods to `ConvertingForRules`, point `EXTERNALS` at the new crate, and repoint count, typing and rules.

## 8. What I rejected

- **Reduction, comparison and types as separate crates over a context trait (rustc's `Interner`).** The cut is 623 pairs. Weak head is called from 80+ items, and the theory defines them mutually.
- **Arithmetic as a crate above.** The cycle is 38 pairs (`arithmetic_above.md`), and `linear_one` runs on every numeric pair conversion compares. A hook there sits on the hot path.
- **Judgments above.** The cycle is 25 pairs (`judgment_above.md`). `OneValue` serves eta and `Depth` serves the reader, and it is one text.
- **Class above.** The cycle is 69 pairs (`class_above.md`). Proof irrelevance needs it in conversion.
- **A generic parameter on `Converting` for externals.** It spreads to five layers. A `fn` pointer costs the same at the one call site.
- **Merging work into conversion.** It loses the wall around `Writer` and `Work`, and nothing reaches work without conversion anyway.
- **Narrowing the 454 items from values.** Conversion is the one interpreter of the representation. A view layer would be a second copy on the hot path.
- **One journal for `leaned`/`unwhole`/`owed` (round 1, R1).** The verification refuted it: `leaned` depends on depth.

## 9. What I could not settle

- **The flags `unwhole` and `owed`.** Can the walk set `unwhole` itself where `shape_of` meets an own `type` declared ahead (built 83, class 978)? `kinds.rs:52,71` notes a different fact (a kind least so far). What would settle it: read each `Property::leaf`, and run the program tests with the walk setting it, `tunings=all`.
- **Compilation.** Whether the 26 forwarding methods and the free functions compile without borrow conflicts in layout's recursion (`laid` takes `&mut Laying` beside `&mut Converting`, which is fine today). What would settle it: step 8 on a branch.
- **The cost of the externals hook.** An instruction count of the program tests before and after step 7.
- **The split line ranges.** They are approximate, read from function line numbers rather than from reading every function.

## 10. Claims

1. 26 files with 15,916 lines touch no field of `Converting`: the for-loop with `grep -q "\.conversion_memos\|\.comparisons\|\.comparing\b\|\.walking\|\.keeping\|levels_refused\|\.kept()"` over `luminus_conversion/src/*.rs`.
2. The four concept groups form one cycle with an exact cut of 623 pairs: `python3 tools/structure/propose.py /tmp/luminus-design/conversion/folders.txt`.
3. Removing `called_value>computed_call` and `run>machine` leaves 102, 26, 6, 4 and 3 items, with the 26 being reading plus atom_keys and the 6 being `laid*`: `/tmp/luminus-design/conversion/scripts/subknots.py 'called_value>computed_call' 'run>machine'`.
4. Cutting only `computed_call` to `layout_call`/`rep_call` drops the knot to 219: `scripts/after.py 'computed_call>layout_call' 'computed_call>rep_call'`.
5. `computed_call` dispatches `Known::Layout` and `Known::Rep` to `layout_call` and `rep_call` at `equation.rs:321-322`, behind the `called` memo at `equation.rs:283-292`.
6. The only names from conversion into layout's modules outside the facade are `equation`'s 2 and `judgment`'s `constructors_laid`/`ConstructorsLaid`/`Waiting`/`layout_member`: the `sqlite3` query on `names` with `t.module in ('layout','layout_node','rep')`.
7. `judgment.rs:386/388`, `427/429`, `455` and `912/914` hand-keep `walking.made`.
8. `certificate.rs:65-66` imports only `luminus_structures` and `luminus_terms::arithmetic`, and its users are `reading.rs:186`, `typing/decided.rs:48` and `rules/lib.rs:150`.
9. `Converting` is built once, at `luminus_writer/src/layer.rs:33`.
10. `spine::compared_step` (`spine.rs:235`) calls `held_call`, `operands_step` and `repeated_step` in `convert.rs:3944-4050`, so weak-head steps live in the conversion file: `scripts/roles.py compared_step`.
