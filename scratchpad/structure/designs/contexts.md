# How code reaches the state it needs: views in place of the chain

## 1. Bottom line

The chain goes. Each concept owns a struct of its state. The check owns those structs side by side. A concept's operations are methods of a **view**: a struct of `&mut` to exactly the parts it reads, made by whoever holds them. That is design (b), with rustc's design (c) kept for two cases only: where a rule runs its caller's code (`Driver`, `Nesting`, `Aside`, the checker's attempts), and where two implementations exist (`Reads`).

The chain does not make the knots: the layer structs lie below them. What the chain does is pin each function to a crate by its receiver, and force the concepts into one total order. So each concept crate the other designers cut would cost one more layer, two `Deref`s, a `CheckpointPart`, a `for_rules` trait and a `CHAIN` entry.

Views remove 375 forwarding functions, 484 closures that split one borrow, 20 `Deref` impls and the `CHAIN` test. They add no generic, no `dyn` and no `RefCell`. In the hot loop they remove calls and add one pointer load per part. That cost must be counted on a prototype before conversion moves. `Stopping<T>` stays: it is the checker's error, not a context.

## 2. What is there today

All of these I read, except where a count is named.

| Piece | Where | Lines | What it is |
|---|---|---|---|
| `Work`, `Layer`, `Nesting`, `CheckpointPart`, `Ends` | `luminus_work/src/layer.rs` | 544 | the substrate (writer, machine, entries, attempts, limits) and the plumbing every layer shares |
| `Converting`, `ConvertingLayer`, `Aside`, `Refined` | `luminus_conversion/src/layer.rs` | 502 | holds `Work` and 6 fields of conversion, the walk and the levels |
| `Counting`, `Typing` (with the checkpoints), `Writing`, `Check` | `count/layer.rs`, `typing/layer.rs`, `writer/layer.rs`, `rules/check.rs` | 342, 363, 84, 126 | one more ring each |
| `*ForRules` traits | `{work,conversion,count,typing,writer}/src/for_rules.rs` | 1,873 | 375 functions; nearly all forward to the `pub(crate)` method of the same name, so that a rule crate above can call it and a driver cannot |
| `Driver` | `typing/src/brackets.rs:688` | 10 | a holder lends `&mut Typing` to a bracket |
| `Checker { pub rules, pub state }` | `checker_state/src/checker.rs:109` | | `CheckerState` has 108 methods (95 `pub`) over scope, unknowns, roles, instances, cycles, places, the path index, dependents and saying |
| `CheckerLayer`, `OwnFields`, `Reaches`, `layer!` | `checker_state/src/layer.rs` | 256 | the same chain for the checker: `Asking`, `Searching`, `Tokens`, `Walking` |
| `CHAIN`, `MIRRORS` | `luminus_cli/tests/structure.rs:5483` | | refuses two methods of one name along 11 layers |

Measured from the fact base (query in claim 3), the **state already partitions by concept**. Each field of a rules layer is named by 1 to 10 modules:

- `Converting.walking`: `built`, `class`, `judgment`, `kinds`, `walk`.
- `Converting.comparisons`: `convert`, `level`.
- `Typing.owing`: `owed`.
- `Typing.recursion`: `termination`, plus four modules that log a mention.
- `Walking.logs.written_fields` and `used_whole`: only `luminus_checker/src/records.rs`.

**Access does not partition.** Every method gets the whole ring below it:

- `Typing::local_type` (`typing/src/shape.rs:955`) reads one thing, `self.state().region()[local]`. The walk reaches it through six dereferences.
- `Counting::field_type` (`count/src/records.rs:24`) reads only conversion. It cannot move to conversion: `propose.py` finds a cycle, cut by 4 pairs, all through the `Counting` type and its `Deref` (`contexts/field_type.md`).
- Across `Counting`, `Typing`, `Writing` and `Check`, 169 inherent methods name no item of their own crate (claim 5). They sit there for their receiver alone. This count is approximate: it reads names only, and misses what macros generate.
- The chain cannot split one borrow, so the rules split it by hand: 484 `evaluating(|machine, work| …)` closures, and 20 calls of `memos_and_writer`, `state_and_work` and `state_and_rules`.

**Relation to the knots.** `Converting` and `Typing` are below their crates' knots (claim 6). The knots are recursion among methods, not the chain. Views neither make nor break a knot. They let a knot's members take a receiver that is not a ring.

## 3. The target

No crate is added by this design. What changes is inside each concept crate the other designers make, and in the two roots.

```
<concept crate>/src/
  kept.rs     XKept: the state the concept owns; mark / keep / back name each field
  view.rs     Xing<'c,'s>: what a driver may run on it
              XingForRules<'c,'s>: what the rule crates above may also run (a newtype that dereferences to Xing)
              each a struct of &'c mut parts, made by `of(...)`, with one lender for each lower view it calls
luminus_rules/src/check.rs
  Check<'s>   owns the parts side by side: writer, machine, entries, work
              (attempts, limits, rows), and each rules concept's XKept.
              Its door: typing(), converting(), counting(), writing(), which return
              door views. checkpoint() names every part.
luminus_checker/src/checker.rs   (the root moves to the top)
  Checker<'s> owns `rules: Check` and each checker concept's XKept;
              lower checker crates take views (Asking<'c,'s> …)
luminus_checker_state/src/attempt.rs   (replaces layer.rs)
  Attempt     mark / keep / back of a view or a root: the checker's brackets
```

The plumbing becomes four holder traits, one per concept that runs its caller's code:

- `Driver`: a holder lends the `Typing` view to a bracket.
- `HoldsWork`: with `nested` and `steps_aside`, which were `Nesting`.
- `HoldsConverting`: with the methods of `Aside`.
- `Attempt`: the checker's brackets.

`Reads` stays as it is.

These are deleted:

- the five `for_rules.rs` files;
- the `CheckpointPart` and `Ends` chains, which become one flat `Check::checkpoint` and `Check::finish`;
- `ConvertingLayer`, `Layer`, `CheckerLayer`, `OwnFields`, `Reaches` and `layer!`;
- `CHAIN` and `MIRRORS`.

**Names.** A view is the gerund of its concept (`Converting`, `Counting`, `Typing`, `Asking`), as today, but borrowed. A state is what the concept keeps (`ConversionKept`, `CountKept`, `TypingKept`, `RecordWrites`).

## 4. Before and after

### The four designs, on one call: `projection` asks whether a type is a proposition

| | Call site | What the compiler enforces | Run time | Compile time |
|---|---|---|---|---|
| (a) chain | `self.is_proposition(t)?`, through `Typing`→`Counting`→`Converting` | crate order only. A name clash along 11 rings is caught by a test (`CHAIN`), and the driver line by `Cargo.toml` (round 1, verifier on C-cap) | `deref_mut` calls, and the default method `state_mut` → `work_for_rules_mut` | autoderef probes up to 10 levels at each of thousands of calls |
| (b) views | `self.converting().is_proposition(t)?` | which parts a concept reads (its view's fields); no name can clash; the driver never holds `&mut Writer`, since `Check`'s fields are private | a few pointers copied to make the view; one load per part reached | concrete types; codegen stays in each crate |
| (c) needs trait | `fn projection<C: TypingNeeds>(cx: &mut C, …)` with `cx.is_proposition(t)?` | as (b), but per method of a trait | static, after monomorphisation | all concept code is generic with one implementation, so it is codegen'd in the top crate; per-crate parallelism and incremental reuse are lost |
| (d) Lean `MetaM` | `isProp t`, lifted from `CoreM` | = (a): `MetaM := ReaderT Context $ StateRefT State CoreM`; the knots across files are cut by `@[extern "lean_whnf"] opaque whnf` | | |
| (d) Rocq | `is_prop env sigma t`; `unify_delay : env -> evar_map -> … -> evar_map` | = (b), with each context an argument | | |
| (d) rust-analyzer | `self.table.unify(…)`; visitors take `ctx: &mut InferenceContext` | = (b), by named field, no `Deref` | | |

rustc pays for (c) because it has several clients:

- `PatCx` has three impls: rustc, rust-analyzer and a test `Cx`.
- `InferCtxtLike` has two.
- `InferCtxt` keeps `inner: RefCell<…>` so that its methods take `&self`.

Our concepts have one client each. (c) would buy nothing over (b), and would cost compile time and error messages.

### Conversion's inner loop: `turn_steps` (`luminus_conversion/src/convert.rs:1092`)

Before (abridged; unchanged lines elided):

```rust
impl<'s> Converting<'s> {
    fn turn_steps<A: Difference>(&mut self, rests: &mut Vec<Rest<A>>, turn: &mut Turn<A>)
        -> Answer<Step<A>> {
        loop {
            let (mut left, mut right, mode, fit) = (turn.left, turn.right, turn.mode, turn.fit);
            self.comparing = Some(Comparing {
                start: self.state_mut().values().reading_starts(), /* … */ });
            self.state_mut().step()?;
            left = self.evaluating(|machine, work| machine.force(work, left))?;
            right = self.evaluating(|machine, work| machine.force(work, right))?;
            if left == right { return Ok(Step::Answer(Conversion::Equal)); }
            if self.limits().tuning.shortcuts.single {
                let met = self.state().region().met_mark();
                /* … */ self.state_mut().values().unmet(met);
            }
            /* … */
            if kept && self.limits().tuning.shortcuts.pairs
                && let Some(kept) = {
                    let (memos, work) = self.memos_and_writer();
                    memos.pairs.get(pair, |unknown| work.solution(unknown).is_none())
                }
            { self.state_mut().values().answer(kept); return Ok(Step::Answer(Conversion::Equal)); }
            /* … */
        }
    }
}
```

After:

```rust
/// Conversion at work: the parts of the check it reads and writes, and
/// no other. Made by whoever holds them (`Check`, or a view above).
pub struct Converting<'c, 's> {
    pub(crate) writer: &'c mut Writer<'s>,
    pub(crate) machine: &'c mut State<'s>,
    pub(crate) work: &'c Work<'s>,               // the limits; conversion opens no attempt
    pub(crate) kept: &'c mut ConversionKept,     // memos, comparisons, comparing
    // and the parts of its knot (the walk of a type, the levels), as the conversion designer cuts them
}

impl<'s> Converting<'_, 's> {
    fn turn_steps<A: Difference>(&mut self, rests: &mut Vec<Rest<A>>, turn: &mut Turn<A>)
        -> Answer<Step<A>> {
        let shortcuts = self.work.limits().tuning.shortcuts;
        loop {
            let (mut left, mut right, mode, fit) = (turn.left, turn.right, turn.mode, turn.fit);
            self.kept.comparing = Some(Comparing {
                start: self.machine.values().reading_starts(), /* … */ });
            self.machine.step()?;
            left = self.machine.force(self.writer, left)?;
            right = self.machine.force(self.writer, right)?;
            if left == right { return Ok(Step::Answer(Conversion::Equal)); }
            if shortcuts.single {
                let met = self.machine.region().met_mark();
                /* … */ self.machine.values().unmet(met);
            }
            /* … */
            if kept && shortcuts.pairs
                && let Some(kept) = self.kept.memos.pairs
                    .get(pair, |unknown| self.writer.solution(unknown).is_none())
            { self.machine.values().answer(kept); return Ok(Step::Answer(Conversion::Equal)); }
            /* … */
        }
    }
}
```

What changes:

- The borrow checker splits `kept` from `writer`. So the closures and `memos_and_writer` go.
- Each `state_mut()` was a call through `Deref` and a trait method. It becomes a load.
- `single`, `compared_head`, `linear_one` and `compare_heads` stay methods of the same view, since they are in the same knot.

### A typing rule: `projection` (`luminus_typing/src/forms.rs:1204`)

Before:

```rust
pub fn projection(&mut self, node: Fresh, value: Typed<Inferable>, subject: &Subject, field: u32)
    -> Rule<Typed> {
    let holding = self.take_passing(&value)?;
    let value_type = value.type_();
    let whole = self.value(&value)?;
    let (mark, type_) = self.field_type(value_type, whole, field)?;       // Counting, count/records.rs
    if self.is_proposition(value_type)? && !self.is_proposition(type_)? { // Converting
        return Err(Wrong::Fault(FaultKind::DataOutOfProof).into());
    }
    self.names_its_value(subject)?;                                        // Counting
    if self.written_path(value.term().term()) {                            // Typing, reads the writer only
        self.capture_narrowed(subject.raised(), field);                    // Counting
    }
    self.take_subject(subject, SubjectKind::Project { whole: value_type, field, type_, mark });
    let part = self.here(&value);
    let holding = self.field_holds(holding, field)?;
    Ok(self.typed(node, type_, holding, |builder| builder.projection(part, field).term()))
}
```

After:

```rust
impl<'s> Typing<'_, 's> {
    pub fn projection(&mut self, node: Fresh, value: Typed<Inferable>, subject: &Subject, field: u32)
        -> Rule<Typed> {
        let holding = self.take_passing(&value)?;
        let value_type = value.type_();
        let whole = self.value(&value)?;
        let mut converting = self.converting();
        let (mark, type_) = converting.field_type(value_type, whole, field)?; // moved to conversion
        if converting.is_proposition(value_type)? && !converting.is_proposition(type_)? {
            return Err(Wrong::Fault(FaultKind::DataOutOfProof).into());
        }
        let narrowed = written_path(self.writer, value.term().term()); // a function of the writer
        let mut counting = self.counting();
        counting.names_its_value(subject)?;
        if narrowed {
            counting.capture_narrowed(subject.raised(), field);
        }
        counting.take_subject(subject, SubjectKind::Project { whole: value_type, field, type_, mark });
        let part = self.here(&value);
        let holding = self.field_holds(holding, field)?;
        Ok(self.typed(node, type_, holding, |builder| builder.projection(part, field).term()))
    }

    /// The view of conversion, from the parts this view holds. O(1).
    fn converting(&mut self) -> ConvertingForRules<'_, 's> {
        ConvertingForRules::of(self.writer, self.machine, self.work, self.conversion)
    }
}
```

What changes:

- Each call says which concept answers it.
- `field_type` lives with what it reads.
- `written_path` becomes `fn(&Writer, Term) -> bool`.
- The rule reaches the parts its view names, and no others: today it reaches the 29 fields of four rings.
- The one reordering is safe: `written_path` reads and refuses nothing.

### A checker function: `field_written` (`luminus_checker/src/records.rs:123`)

Before:

```rust
pub(crate) fn field_written(check: &mut Walking<'_>, item: Node, local: Local, field: Name, value: Node)
    -> Stopping<()> {
    let type_ = check.local_type(local);                     // six Derefs down, to Typing
    if luminus_checker_asking::unify::private_constructor(check, type_)? {
        return Err(check.state.error_found_by(Code::TokensOpenedOutsideModule, "memory.md#the-cut",
            at_name(field), Message::new("the module of this record does not export …")));
    }
    let Some((number, type_)) = field_of(check, local, field)? else {
        return Err(check.state.error_found_by(Code::NoSuchField, "memory.md", at_name(field),
            Message::new("no field of this name is written: …")));
    };
    let held = crate::statements::bind_unnamed(check, value, Some(type_))?;
    let at = check.state.scope().len() - 1;
    check.logs.written_fields.push(Written { of: local, field: number, held, at });
    let _ = item;
    Ok(())
}
```

After:

```rust
/// What `mutable v.field = e;` left over the block: the fields written of
/// locals with no address, and the locals used whole since. Logs that only grow.
pub(crate) struct RecordWrites { written: Appended<Written>, used_whole: Appended<Local> }

pub(crate) fn field_written(check: &mut Checker<'_>, local: Local, field: Name, value: Node)
    -> Stopping<()> {
    let type_ = check.rules.machine().local_type(local);      // a read of the region
    if unify::private_constructor(&mut check.asking(), type_)? {
        return Err(private(check, field));
    }
    let Some((number, type_)) = field_of(check, local, field)? else {
        return Err(no_field(check, field));
    };
    let held = crate::statements::bind_unnamed(check, value, Some(type_))?;
    let at = check.scope.entries().len() - 1;
    check.records.written(local, number, held, at);
    Ok(())
}

fn private(check: &mut Checker<'_>, field: Name) -> Stop {
    check.saying().error_found_by(Code::TokensOpenedOutsideModule, "memory.md#the-cut",
        at_name(field), Message::new("the module of this record does not export …"))
}
```

`Checker` is the root. It owns `rules`, `scope`, `records` and the other checker concepts. `check.asking()` lends the asking view: the rules' door, the scope, the unknowns and the table of constructors. `check.saying()` lends the diagnostics with the statement's places.

Two defects are fixed on the way:

- The parameter `item` is unused (`let _ = item;`, line 155).
- Lines 132–145 repeat, word for word, the bodies of `private` and `no_field` (lines 270–286).

`RecordWrites` is the first concept state cut out of `Walking.logs`. Its mark names its two logs, and the root's attempt names `records`.

## 5. What gets better, in counts

| Measure | Today | After | How |
|---|---|---|---|
| Methods in one namespace from the walk | 432 (`door.tsv`) | 0 shared; the largest view is `Typing`'s door, 167 | `door.tsv` |
| Forwarding functions | 375 in 1,873 lines | 0 | `grep -c "fn " */src/for_rules.rs` |
| `Deref` impls on the path of a call | 20 | 5 (one per rules face) | 5 rules rings ×2, `Checker` ×2, 4 × `layer!` ×2 |
| Split-borrow closures and helpers | 484 + 20 | 0 | `grep "evaluating(\|"`; the helpers |
| Plumbing traits | 15 (`Layer`, `ConvertingLayer`, `Nesting`, `Aside`, `Driver`, `CheckerLayer`, `OwnFields`, `Reaches`, `CheckpointPart`, `Ends`, 5 `*ForRules`) | 5 (`HoldsWork`, `HoldsConverting`, `Driver`, `Attempt`, `Reads`) | read |
| Methods pinned by their receiver alone | about 169 | free to move | claim 5 |
| Test-enforced structure | `CHAIN`, `MIRRORS` | none needed | read |
| Fields a typing rule can write | 29 (`Work` 10, `Converting` 6, `Counting` 4, `Typing` 9) | those its view names | the struct definitions |
| Lines | | about −1,900 net, estimated: the `for_rules` files go, and views with lenders add a few hundred | estimate, not measured |

Cycles are unchanged by this design alone. It is what lets the cuts the others propose be made without a new ring for each.

## 6. What it costs to run

- No `dyn`, no allocation, no `RefCell` is added. Views are stack structs of 3 to 8 pointers, made per call and never stored.
- **Hot path.** In `turn_steps`, today each `state_mut()`, `limits()` and `evaluating` goes through `DerefMut` and a trait default method that lives in another crate. The test profile is `opt-level = 1` and incremental (`compiler/Cargo.toml:52`). There I believe those cross-crate calls are not inlined, but I did not check it. After, each is one load through a view field.
- **Unsettled.** I cannot say which way the instruction count moves without building. Views remove calls and add one load per part reached, plus a few pointer copies where a rule makes a lower view. What settles it: port `convert.rs`'s machine to a view in a branch, and count instructions on the conversion-heavy suites before and after, in the test profile.
- **Compile time.** No generic is added, so codegen stays in each crate. Autoderef goes from up to 10 levels to at most 1. Design (c) would move all concept code into the top crate's codegen. That is the main reason it is rejected.

## 7. The moves in order

Each step compiles and passes the rules' tests alone.

1. **Mechanical.** In each rules ring, gather its own fields into one `XKept` field. `CheckpointPart` marks `kept`. Nothing else changes.
2. **Bottom up, one crate per step** (work, conversion, count, typing, writer, rules):
   - Move the methods from `impl Ring` to `impl Xing<'c,'s>`, and the `for_rules` methods to `impl XingForRules`, with their bodies.
   - The ring gets `fn view()`. Callers in the crates above write `self.converting().f()`.
   - Delete that crate's `for_rules.rs`. The ring still dereferences until the next step.
3. **Flatten the rules.** `Check` owns the parts side by side. Delete the rings, their `Deref`s, `Ends` and the `CheckpointPart` chain; `Check::checkpoint` names every part.
4. **Checker, from `checker_state` up.** Split `CheckerState` into parts (scope, saying, unknowns, roles, instances, the index, statement facts), with the walk and search designers. The root `Checker` moves to `luminus_checker`. Lower crates take views. `CheckerLayer` becomes `Attempt`. `RecordWrites` is the first cut.
5. **Delete** `Reaches`, `OwnFields`, `layer!`, `CHAIN` and `MIRRORS`.
6. The concept splits of the other designers then move methods, not receivers.

## 8. What I rejected

- **Keep the chain and trim it (round 1).** It keeps the total order, the 169 methods pinned by receiver, the 375 forwards and a test standing in for the compiler.
- **(c) a needs trait for each concept.** There is one client, so it buys nothing over (b). Codegen moves to the top crate. rustc pays it for three clients, with `RefCell`.
- **Nesting without `Deref`** (`typing.count.conversion.work`). It is explicit, but still a total order.
- **Views that hold lower views.** Two views would hold `&mut Writer` at once, which Rust refuses. A view holds parts and makes lower views on demand.
- **One generic `Holds<T>` for every part.** It needs n² impls and runs into coherence. One lender per pair of views needed is fewer.
- **Lean's forward declarations for knot edges across crates.** In Rust that is (c). Knots stay inside one crate.
- **An enum of questions, or `dyn`.** Dynamic dispatch on hot paths.

## 9. What I could not settle

- **The instruction count of conversion's loop on views**, in the test profile (section 6).
- **Whether checker views stay narrow.** If most checker functions need the whole root, the gain there is names, not boundaries. Settled by the walk and search designers' cuts. Count the functions that take the root against those that take a view.
- **Borrow friction.** A view held while another part is touched must be split. The 20 uses of today's split helpers suggest this is rare. A port of one crate will show it.
- **Settings and brackets over views.** `luminus_structures::setting` is generic over the holder (`Refined`, `StepsWhole`, `SelfValue`). I believe each becomes `Setting<H: HoldsX>` unchanged, but I did not write one.

## 10. Claims

1. 375 forwarding functions in five `for_rules.rs` files, 1,873 lines: `grep -c "fn " compiler/crates/*/src/for_rules.rs` (29, 109, 155, 74, 8); `wc -l`.
2. 484 closures that split the machine from the writer: `grep -rn "evaluating(|" compiler/crates/luminus_*/src | wc -l`. The split helpers are at `luminus_conversion/src/layer.rs:176`, `luminus_work/src/for_rules.rs:74` and `luminus_checker_state/src/checker.rs:138`.
3. Each field of a rules ring is named by 1–10 modules. Query: `items` fields whose parent is a ring struct, joined to `names` (view `source`), grouped by the owner's module. `written_fields` and `used_whole` are named only in `luminus_checker/src/records.rs` (grep).
4. `Counting::field_type` (`luminus_count/src/records.rs:24`) cannot move to conversion: `python3 tools/structure/propose.py /tmp/luminus-design/contexts/field_type.txt` gives a cycle cut by 4 pairs, all through `Counting` and its `Deref`.
5. 169 inherent methods of `Counting` (24), `Typing` (92), `Writing` (15) and `Check` (38) name no item of their own crate: facts query over `names`, same package, excluding the ring type and `deref`. Approximate: names only, no macros.
6. `Converting` and `Typing` are below their crates' knots: `knots.pickle`, `result[p]`, `below`.
7. `Typing::local_type` reads only the region (`luminus_typing/src/shape.rs:955-957`). The walk calls it through six rings (`luminus_checker/src/records.rs:129`).
8. rustc: `PatCx` impls are at `rustc_pattern_analysis/src/rustc.rs:892`, rust-analyzer's `hir-ide/src/diagnostics/match_check/pat_analysis.rs:305` and `rustc_pattern_analysis/tests/common/mod.rs:168`. `InferCtxt.inner: RefCell` is at `rustc_infer/src/infer/mod.rs:286`. `EvalCtxt` holds `delegate: &'a D` beside its own state (`rustc_next_trait_solver/src/solve/eval_ctxt/mod.rs:121`).
9. Lean:
   - `MetaM := ReaderT Context $ StateRefT State CoreM` (`lean4/src/Lean/Meta/Basic.lean:768`), with `TermElabM` over it (`Elab/Term/TermElabM.lean:385`).
   - The knot is cut by `@[extern "lean_whnf"] opaque whnf` (`Basic.lean:1020`), implemented at `WHNF.lean:1155`.

   Rocq: `unify_delay : … env -> evar_map -> constr -> constr -> evar_map` (`pretyping/evarconv.mli:46`).

   rust-analyzer: `InferenceContext.table` (`hir-ty/src/infer.rs:1358`); `ctx: &mut InferenceContext` (`infer/closure/analysis/expr_use_visitor.rs:304`).
10. `field_written` ignores `item` (`luminus_checker/src/records.rs:155`), and repeats the messages of `private` and `no_field` (lines 132–145 against 270–286). The test profile is `opt-level = 1` (`compiler/Cargo.toml:52-53`).

I read: the ring structs and their traits, `for_rules.rs` of work and conversion, `turn_steps`, `projection`, `records.rs`, `Checker`, `CheckerLayer`, and the reference sources cited. I only counted: the 169, the per-field modules, and the size of the `for_rules` files of count, typing and writer.
