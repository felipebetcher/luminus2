# base: structures, terms, levels, values

Measured on `eacc77d56` (fact base) and the tree at `1aa94326d`. "Read" means I read the code; "counted" means a script or grep, with the caveat given.

## 1. Bottom line

The four crates are cut at the right places: no crate cycle, and the two item knots in `luminus_values` are a recursive data type (21 types) and a recursive evaluator (19 methods), which are knots by nature. A test split of `luminus_values` into values and evaluation leaves no cycle, but 131 items would have to become `pub`, and every crate above that names one half names the other. What is wrong is inside the files. `value.rs` mixes five concepts, and `Region` has 42 fields with seven owners. The forms of a value are written out three times (`Value`, `SettledHead`, and the 15 views of `AsItStands` with their 15 forwarders on `Settled`). About 40 functions above conversion read a value's variants with no listing. The design: one generic `ValueForm<Waiting, Unforced>`, written once with its views; `Value` a struct whose only door is `as_it_stands()`, which the existing test then lists at every site; `Region` made of seven parts, each private to its module; and one-variant views written as `if let`, which removes 178 lists that guard nothing.

## 2. What is there today

| Crate / file | Lines | Concept | Knot |
|---|---|---|---|
| `luminus_structures` (16 files) | 3,583 | Generic structures, each with its paper (map, memo, trail, persistent map, stack, ids, interning), plus exact numbers (`natural`, `integer`, 942 lines) | none; the module graph is acyclic (read off the item edges) |
| `luminus_terms/form.rs` | 3,994 | Five concepts: handles (`Term`, `Site`, `Member`, `ConstructorNumber`, 15-135, 1707-1776); declarations (137-470, 1777-2006); the catalog of what the rules compute (`Known`, `Primitive`, `Operation`, `Judgment`, 478-1706, about 1,230 lines); the reader's view `Form` (2007-2876); statements and cases (2877-3784); the `Read` trait (3785-3994) | none |
| `luminus_terms`, the other 10 files | 7,591 | Store (Zig `InternPool` layout), builder, frozen block, sharing, bytes, scope, the block's levels, `Inferable`, the arithmetic problem and its certificate | none; 8 of 11 modules in one module cycle |
| `luminus_levels` (7 files) | 2,512 | Universe levels as data: facts, ranks, variance, the check of what a block states | none |
| `luminus_values/value.rs` | 3,943 | Five concepts: `Value` and its views (121-575); handles and environments (576-822); nodes (952-2067); the `Region` and its maker `Values` (2137-2628, 2629-3939); the readings and refinements, inside `impl Region`. Also 6 methods of `evaluate::State` (823-951) | 21 types: `Value` and the nodes that hold values |
| `luminus_values/evaluate.rs` | 3,980 | `State`, the layer (497-1530: blocks, declarations, lookup); the machine (1531-2900); elimination (2937-3470); opening and waiting (3473-3980) | 19 methods: the machine's own recursion |
| `luminus_values`, the other 11 files | 4,689 | Collection, answers kept, numbers, floats, shapes, levels as values, term reads, holds, limits, enumerations | none |

The module cycle in `luminus_terms` is in the data, not in the files. A builder imports frozen blocks (`TermBuilder` → `Block`, 8 pairs). A frozen block is made from a builder (`block.rs:296`, `impl TermBuilder`). A `Form` holds `Inferable`, and `inferable()` classifies a term by its `Form` (24 pairs). I split `form.rs` into its six concepts and gave each target module a crate of its own in `propose.py` (`base/terms_modules.txt`). One cycle of 12 modules remains, with a cut of 69 pairs and 3 impls the language refuses. A module split leaves that cycle in place, and a crate cut would have to break it.

`value.rs` reaches up to `evaluate.rs` through three things only (read off the item edges): `ConstructorShape` and `is_whole`, which are facts of values defined in the evaluator, and two `impl State` blocks written in `value.rs` and `levels.rs`.

## 3. The target

**Crates: the same four.** Each one keeps its concept. The crate-level verdict rests on the tests below.

- `luminus_structures`: generic structures. Unchanged. Depends on nothing.
- `luminus_terms`: a core term and the frozen block. Depends on structures.
- `luminus_levels`: universe levels as data. Depends on terms and structures.
- `luminus_values`: values, their region, their evaluation, and the answers kept with what they read. Depends on the three crates below it.

**`luminus_values` split in two crates, tested and rejected** (`base/evaluation_split.txt`). Evaluation, numbers, floats, shapes, reads, holds and enumerations go to a new crate, and `ConstructorShape` and `is_whole` go down. The result: 510 items move. The two pairs of cycle left are the headers of the two `impl State` blocks, which the tool counts in their module, so they are an artifact of the tool. No impl is refused. But **131 items must become `pub`** (89 fields, 42 methods; 50 of them are `Region`'s), because the machine writes the region's cells itself. That writing is what a region is for. Every crate that would name the evaluation crate also names values, so the wall would narrow nobody's reach.

**Modules of `luminus_values` after** (lines are estimates from line ranges):

```
value.rs        Value, ValueForm and its views, Blocking            ~350
nodes.rs        handles, the node types, ConstructorShape, is_whole ~1,250
environment.rs  Environment, Frame, Arguments, Global, Mention        ~250
region.rs       Region (seven parts), Values, Cells, checkpoint      ~900
readings.rs     Readings: refinements, in force, met, reads since    ~800
answers.rs collect.rs levels.rs limits.rs reads.rs holds.rs          (as today)
evaluate/state.rs     State, marks, budgets                          ~600
evaluate/program.rs   blocks, declarations, lookup, mentions (+ the impl State from value.rs and levels.rs) ~1,150
evaluate/machine.rs   evaluate, turns, enter, resume, sequences      ~1,400
evaluate/eliminate.rs member, apply, project, taken                  ~550
evaluate/opening.rs   force, unfold, weak head, waits                ~500
numbers.rs floats.rs shape.rs enumerations.rs                        (as today)
```

**Modules of `luminus_terms` after:** `form.rs` becomes `handles.rs`, `declaration.rs`, `known.rs`, `form.rs` (the view, about 450 lines once its views are `if let`), `statements.rs` and `read.rs`. The `impl Read` blocks for `Block` and `TermBuilder` (`store.rs:860-935`) and `impl Imports` (`form.rs:3983-3994`) move beside their types. `lib.rs` re-exports the same names, so no other crate changes.

**Names.** `ValueForm<Waiting, Unforced>` is the forms of a value as a reader sees them, as `luminus_terms::Form` is for a term. `AsItStands` becomes `ValueForm<Flexible, Suspended>` and `SettledHead` becomes `ValueForm<Never, Never>`, kept as aliases. Two `Region` parts get new names: `Readings` and `Cells`.

## 4. Before and after

### 4a. One list of forms, its views written once

Before, there are three copies of one list. `value.rs:121` holds `Value`'s 13 variants. `weak_head.rs:235` holds `SettledHead`'s 11, with a 13-arm conversion at line 186 and an 11-arm one at line 259. `AsItStands` (`value.rs:230-574`, 345 lines) has 15 views, each a full `match`, and `Settled` (`weak_head.rs:275-376`) forwards each of them:

```rust
pub fn local(self) -> Option<Local> {            // value.rs:260, one of 15
    match self.0 {
        Value::Local(local) => Some(local),
        Value::Sort(..) | Value::FunctionType(_) | Value::Function(_) | Value::Rigid(_)
        | Value::TupleType(_) | Value::Tuple(_) | Value::Constructed(_) | Value::Unknown(_)
        | Value::Neutral(_) | Value::Suspended(_) | Value::Over(_) | Value::Literal(_) => None,
    }
}
// weak_head.rs:296
pub fn local(self) -> Option<Local> { self.value().as_it_stands().local() }
```

After:

```rust
// luminus_values/src/value.rs: the one list. A form added is one line; every
// exhaustive `match` on ValueForm fails to compile until it answers for it.
value_forms! {
    Sort(class: Option<Class>, level: Found) => sort_parts,
    FunctionType(closure: Closure) => function_type,
    Function(closure: Closure) => function,
    Rigid(rigid: Rigid) => rigid,
    TupleType(closure: Closure) => tuple_type,
    Tuple(tuple: Tuple) => tuple,
    Constructed(constructed: Constructed) => constructed,
    Local(local: Local) => local,
    Neutral(neutral: Neutral) => neutral,
    Over(over: Over) => over,
    Literal(literal: Literal) => literal,
}
// expands to: pub enum ValueForm<Waiting = Flexible, Unforced = Suspended> { Sort(..), …,
//   Unknown(Waiting), Suspended(Unforced) }, and for each line:
//   #[inline] pub fn local(self) -> Option<Local> { if let Self::Local(local) = self { Some(local) } else { None } }

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(transparent)]
pub struct Value(ValueForm);                       // the field is private to luminus_values
pub type AsItStands = ValueForm<Flexible, Suspended>;

impl Value {
    /// The one door to the form of a value outside this crate; each caller
    /// is listed with why (`structure.rs`, `AS_IT_STANDS`). O(1).
    #[inline] #[must_use]
    pub fn as_it_stands(self) -> AsItStands { self.0 }
}
impl From<AsItStands> for Value { #[inline] fn from(form: AsItStands) -> Self { Self(form) } }

impl<W, S> ValueForm<W, S> {
    /// A form with no wait at its head, or none: written once, for Settled. O(1).
    pub fn settled(self) -> Option<ValueForm<Never, Never>> { /* the one 13-arm match */ }
    pub fn type_by_its_form(self) -> bool { /* a decision: the full match stays */ }
    pub fn application(self, region: &Region) -> Option<RigidNode> { /* the full match stays */ }
}

// luminus_conversion/src/weak_head.rs
pub type SettledHead = ValueForm<Never, Never>;   // no Unknown arm: its type is empty
impl<O> Deref for Settled<O> { type Target = SettledHead; fn deref(&self) -> &SettledHead { &self.head } }
// the 15 forwarders, the 11-variant enum and its From are deleted; 67 call sites unchanged
```

The empty payload type already does this job in the code: `luminus_terms::Never` (`form.rs:137`) closes `Form<'t, Never>`'s unknown arm in the rules. Rust 1.82 and later lets a `match` leave out an arm whose payload type is empty. The workspace is on 1.100.

### 4b. A reader above conversion goes through the door

Before (`luminus_count/src/action.rs:162-219`), the read is raw, and no list names it:

```rust
match value {
    Value::Function(closure) => return Ok(self.ran_by(closure, members)),
    …
    Value::Unknown(_) | Value::Suspended(_) => return Ok(Verdict::NoTerm),
}
```

After, the same arms answer the same way, and the function becomes an entry of `AS_IT_STANDS` with its reason. It cannot compile any other way:

```rust
match value.as_it_stands() {
    AsItStands::Function(closure) => return Ok(self.ran_by(closure, members)),
    …
    AsItStands::Unknown(_) | AsItStands::Suspended(_) => return Ok(Verdict::NoTerm),
}
```

### 4c. `Region` by owner

Before (`value.rs:2137`): one struct of 42 fields. `checkpoint` (`value.rs:2790-2855`) destructures all 42 by hand so that a new field is not forgotten. The 9 fields of the readings can be written by anything in a file of 3,943 lines.

After:

```rust
// luminus_values/src/region.rs
pub struct Region {
    pub(crate) nodes: Nodes,          // nodes.rs: 15 tables, words, values
    levels: LevelTables,              // levels.rs: levels, level_keys, instance_keys, maxes, atoms
    pub(crate) answers: KeptAnswers,  // answers.rs: through, stuck, mentions, suspended
    term_reads: TermReadsKept,        // reads.rs: reads, read_entries
    cells: Cells,                     // region.rs: trail, checkpoints, dropped
    collection: Collection,           // collect.rs: young, written, collecting
    readings: Readings,               // readings.rs: 9 fields, all private to it
}
pub(crate) fn checkpoint(&mut self) -> RegionMark {
    let Self { nodes, levels, answers, term_reads: _, cells, collection, readings } = self;
    RegionMark { nodes: nodes.lengths(), levels: levels.lengths(), answers: answers.mark(),
                 cells: cells.mark(), collection: collection.mark(), readings: readings.mark() }
}
```

The guard stays: each part destructures its own fields in its own `mark`. The writers outside become methods: `evaluate` notes `met` through `Readings::met` (three sites), and `collect` moves `passed_cells` through `Readings::moved`. Today's docs already say `met` "is written in one place", and now the type holds that.

## 5. What gets better, in counts

| Measure | Today | After | How |
|---|---|---|---|
| Copies of the list of a value's forms | 3 (`Value`, `SettledHead`, the views) | 1 | read |
| View code for values (`AsItStands` + `Settled` forwarders + `SettledHead` + its two conversions) | about 490 lines | about 90 | line ranges in 4a |
| Functions above conversion that read variants raw and are not listed | about 40 in 26 files (281 pattern lines) | 0: rustc refuses them | script over the 14 crates above values; constructions on an arm line can inflate it |
| Crates the `AS_IT_STANDS` scan covers | 11 | every crate above values (14) | `structure.rs:3546` |
| One-variant variant lists in the workspace (`None` or `false`) | 178 arms, 2,375 list lines | 0 lists | `base/variant_lists.py` (duplicates.py's rule) |
| … of them in these four crates | 61 arms, 747 lines | 0 | same |
| `Region` fields writable from one file | 42, from a 3,943-line file | readings' 9 from about 800 lines | read |
| Largest file in `luminus_values` / `luminus_terms` | 3,980 / 3,994 | about 1,400 / about 1,250 | estimates |
| Crate cycles, crate count | 0, 4 | 0, 4 | |

## 6. What it costs to run

No hot path changes. `Value` stays 8 bytes (`value.rs:144` asserts it; `#[repr(transparent)]` keeps it). `as_it_stands` is `#[inline]` and returns the field, and the `ValueForm` methods are generic, so each crate that calls them compiles its own copy and can inline it. The owner's measure (`/tmp/luminus-design/valuedemo`, opt-level 1) shows a match through such an accessor in another crate compiles to the same instructions as a match on the open enum. An `if let` view tests the same tag as a full `match`. The parts of `Region` are fields at fixed offsets, with no new pointer. `Deref` on `Settled` is a field read. Nothing adds `dyn`, an allocation or a `RefCell`. I compiled nothing for this round, so the hot-path claim rests on the owner's measure and on reading the code.

## 7. The moves in order

1. **Mechanical, values.** Move `ConstructorShape` and `is_whole` to `nodes.rs`. Move the `impl State` blocks of `value.rs` and `levels.rs` to `evaluate/program.rs`. Split `value.rs` into the five modules of section 3 and `evaluate.rs` into `evaluate/`. `value.rs` re-exports, so the 35 `luminus_values::value::` imports stay. Checked by rustc.
2. **Mechanical, terms.** Split `form.rs` into six modules. Move the `Read` and `Imports` impls beside their types. Checked by rustc.
3. **Type: `Region` into seven parts.** Change one part per commit, readings last. Checked by rustc and the values tests.
4. **Type: `ValueForm`.** Add the macro and the generic enum, make `SettledHead` an alias, add `Deref` on `Settled`, and delete the forwarders. `Value` is still the open enum here, with `as_it_stands` returning `ValueForm`. Checked by rustc. No verdict changes.
5. **Type: close `Value`.** Make it a struct. Construction becomes `Value::from(AsItStands::X(..))`, or a maker. Conversion's and values' own reads become `.as_it_stands()` (conversion is listed by module already). The 40 or so raw readers above conversion become `.as_it_stands()`, each listed with a reason. Widen the scan to every crate above values. The arms are kept as they are, so no answer changes. The step fails at compile time wherever a reader is missed.
6. **Lists.** Write each one-variant view as `if let` or `matches!`, crate by crate, starting with `luminus_terms::Form`. The lints stay on, so a `match` still lists every variant, and a `match` now means that the reader decides for each variant.

## 8. What I rejected

- **Values and evaluation as two crates:** 131 items would become `pub`, and nobody's reach narrows.
- **A clippy `disallowed_methods` gate on a hidden `form()` (the first round):** once the field is private, the door is `as_it_stands`, which is already listed site by site. A lint would be a second guard over the same thing, and any `#[allow]` opens it.
- **A sealed trait:** it seals who may implement, not who may call. It closes nothing here.
- **A Cargo feature that exposes the variants to conversion:** features unify across the build, so every crate would see them.
- **Merging values and conversion so the enum is `pub(crate)`:** a 41,500-line crate, and all of conversion would read raw anyway (the verdict in waits.md).
- **`Region`'s trail as `structures::Trail<Cell>`:** refinements read it by position (`value.rs:3450`), and collection rewrites it in place (`collect.rs:1136-1159`). `Trail` exposes neither.
- **Splitting `luminus_structures` (numbers apart):** every user of `natural` also uses the rest, so no reach changes.
- **Moving `enumerations.rs` into terms beside `ConstructorNumber`:** `RAW_CONSTRUCTOR_NUMBERS` still needs its other three places, and no reach changes.
- **Per-reason counts in place of the per-site `AS_IT_STANDS`:** the verifier refuted it, since a count passes when one site leaves and another comes.

## 9. What I could not settle

- **Whether the 40 raw readers above conversion answer stably.** Closing the door lists them but does not judge them. Count's `known` answers `NoTerm` for an unknown. Whether that is stable under solutions is for the text (`language/values.md`, What is closed). The reasons written in step 5 settle it, one by one.
- **`luminus_terms/bytes.rs`, 1,210 lines with no caller outside `luminus_terms/tests`.** `luminus_cache` stores bytes but never calls `to_bytes`. Either the cache is meant to use it, or it is code ahead of need. The owner of the cache's plan settles it.
- **Whether the `value_forms!` macro reads worse than 11 hand-written `if let` views.** The project already has `enumeration!` (`enumerations.rs:31`) and `handle!` (`value.rs:576`). One review of the expansion settles it. Either form removes the lists.
- **The exact lines after.** They are estimated from line ranges. Steps 1 and 2 give the real numbers.

## 10. Claims

1. `Value` is a public 13-variant enum of 8 bytes. `value.rs:121-144`.
2. The forms are written three times: `value.rs:121`, `weak_head.rs:235-249`, and the views at `value.rs:230-574`, with `Settled`'s forwarders at `weak_head.rs:275-376`.
3. The `AS_IT_STANDS` scan matches the text `.as_it_stands()` in 11 crates. A raw `match` on `Value` is not scanned. `luminus_cli/tests/structure.rs:3544-3566`.
4. About 40 functions in 26 files above conversion name `Value` variants in patterns, on 281 lines. `python3 /tmp/luminus-design/base/raw_readers.py` (a line filter over the `src` of the 14 crates above values).
5. 178 variant lists answer `None` or `false`, on 2,375 lines; in the four base crates, 61 arms and 747 lines. `python3 /tmp/luminus-design/base/variant_lists.py <crates>`, which uses `VARIANT` from `scratchpad/structure/duplicates.py`.
6. Splitting evaluation from values: 510 items move, 131 must become `pub` (50 of them `Region`'s), and 0 impls are refused. The 2 pairs of cycle left are impl headers. `python3 /tmp/luminus-design/base/propose_spaces.py /tmp/luminus-design/base/evaluation_split.txt`. This is a copy of `propose.py` that accepts item paths with spaces and assigns every item of a path. Its 131 counts both fields and methods of one name.
7. The `luminus_values` knot is 21 types of `value.rs` (`Value` and nodes) and 19 methods of `evaluate.rs`. Read from `knots.pickle`.
8. `value.rs` reaches `evaluate.rs` only through `ConstructorShape`, `is_whole` and two `impl State` blocks. Read from the item edges (section 2).
9. The terms module cycle survives a split of `form.rs`: one cycle of 12 target modules, cut 69 pairs. `base/terms_modules.txt` through the same tool.
10. The comparable systems (section 4 and below):
    - rustc: `Ty` is an opaque interned struct ("Use this rather than `TyKind`", `rustc_middle/src/ty/mod.rs:521-526`). Its door `kind()` is public and listed nowhere (`sty.rs:1136`), and the lint `USAGE_OF_TY_TYKIND` polices only the path (`rustc_lint/src/internal.rs:199-204`).
    - Rocq: `EConstr.kind sigma` expands evars at every look (`engine/eConstr.mli:112-114`).
    - Lean: `Expr` is open (`Lean/Expr.lean:307`). It caches `hasExprMVar` in each node (`:133`), so `instantiateMVars` returns at once on a term with no unknowns (`MetavarContext.lean:658`).
    - Agda: `Term` is open (`Syntax/Internal.hs:346`); `ignoreBlocking` is used 130 times.
    - rust-analyzer: `Ty` is opaque (`hir-ty/src/next_solver/ty.rs:55`) over rustc's `TyKind`.

## The owner's question: is an opaque `Value` good practice?

It is good practice, and it is not slow if it is done as above.

**Speed.** A newtype over a `Copy` enum, with `#[inline]` accessors, compiles to the same code: the owner measured it at this workspace's opt-level. rustc's one performance note on its door is that `kind()` returns `&TyKind` because returning the value "gives a small but noticeable performance hit" (`sty.rs:1130-1135`); a `TyKind` is several words, a `Value` is 8 bytes, so by value is right here.

**What each system did and paid.**

- **rustc** made `Ty` opaque for interning and cached flags, not to keep unknowns out. `kind()` is open to every crate. Safety against inference variables is a convention (`structurally_resolve_type`, `shallow_resolve`), and `ty::Infer(` is matched 339 times in 21 crates (others.md:121). It paid in readers that each must remember to resolve.
- **Rocq** is the one that closes the door for this reason. `EConstr.t` is abstract, and its head is seen only through `kind sigma`. It paid an overhead on every look, a transition its CEP calls boilerplate, and an `Unsafe` escape used on 211 lines in 56 files. Its developer notes say a lot of bugs had been lurking before (others.md:98-101).
- **Lean 4** and **Agda** keep the term open and rely on functions a reader must call (`instantiateMVars`, `whnfR`; `reduceB` with `ignoreBlocking` 130 times). Lean makes the forgetful path cheap with a flag cached in each node; Agda's blocking status is opt-in.
- **rust-analyzer** took rustc's design whole, so it pays the same as rustc: `structurally_resolve_type` 54 times, `TyKind::Infer` matched 74 times.

**What luminus does differently.** `as_it_stands` costs nothing per look, because it settles nothing. Settling is `Settled`'s job, made only by `weak_head`. What the door buys is a name and a list entry at every reader. That is Rocq's guarantee without Rocq's cost per look. The convention stays that `Settled` answers a rule; the door makes every exception visible.

**Which mechanism closes the door in Rust, and what it leaves open.** There is no visibility for "these crates only". What closes it here is the crate: the field of `Value` is private to `luminus_values`, and rustc enforces that. Outside values, the only ways to a variant are `as_it_stands()` and `Settled`, which only `settled_head` and `settled_forced` make. The structure test lists every call of `as_it_stands()`. Three things stay open:

- the 16 modules listed whole (`structure.rs:3476`), where a new function needs no entry;
- a crate left out of the scan;
- `Debug` output, which shows the variant.

A sealed trait, a Cargo feature and `pub(in path)` close nothing across crates. A clippy lint would only repeat the test.
