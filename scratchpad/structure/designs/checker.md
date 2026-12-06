# The walk over the source: target structure

Area: `luminus_checker` (31,115 lines, 40 files), `luminus_checker_state` (7,725), `luminus_checker_report` (3,340), `luminus_names` (3,651). Measured on the fact base of eacc77d56. I read `expression.rs:100-830`, `layer.rs`, `steps.rs:1-140`, `rows.rs:1-120,660-860`, `checker.rs:1-200,780-960,1520-1560,2369-2385`, `path_index.rs:1-105,795-939`. Everything else I counted and did not read. Scripts and assignment files are in `/tmp/luminus-design/checker/`.

## 1. Bottom line

The walk is one recursion over one context, and it stays one crate. 716 of its 948 items reach `Walking`. A crate cut by concept would need about 700 generic functions, and the trial cut of the patterns gives a cycle. That is how rustc keeps `rustc_hir_typeck` and Lean keeps `elabTerm`. What is wrong is inside the crate. `expression.rs` holds six concepts. The forms call about 110 functions of each other's modules with no named interface. And the bottom state is five concepts behind one field: 406 of the 518 functions that call a `CheckerState` method use one part of it only. The target has three parts: a module tree by concept, a module graph that is acyclic except for calls into two named interfaces (`walk`, `sequence`), and `CheckerState` split into `Here`, `Scope`, `Said`, `Outside` and `Declared`.

## 2. What is there today

The knot is 279 items. "Below" means the knot reaches the item and the item does not reach the knot. "Beside" means neither reaches the other (`knots.py`, `bymodule.py`).

| Concept | Files (lines) | Knot / below / beside |
|---|---|---|
| The recursion: infer, check against, the dispatch on the form | `expression.rs` (2,760; also calls, operands, `match`, names, lifting) | 35 / 24 / 1 |
| The steps that wait, taken up | `steps.rs` (739), `waits.rs` (235) | 12 / 14 / 0 |
| Patterns and rows (Maranget's matrix and its tree) | `rows.rs` (2,858), `tags.rs`, `casts.rs` | 21 / 60 / 0 |
| Loops, their heads, labels, join points | `loops.rs` (2,654), `loop_heads.rs`, `labels.rs`, `servers.rs` | 26 / 61 / 0 |
| Where paths meet | `meetings.rs` (2,229) | 13 / 52 / 1 |
| The statement in work: bind in front, the ends of a part, paths that leave, writes | `front.rs`, `ends.rs`, `paths.rs`, `writes.rs`, half of `statements.rs` | 46 / 66 / 7 |
| Places and writes | `places.rs` (1,245), `cells.rs`, `records.rs`, `starts.rs`, `refreezing.rs`, `arrays.rs` | 45 / 66 / 0 |
| Operators and literals | `operators.rs` (1,607), `literals.rs`, `decide.rs` | 27 / 32 / 2 |
| Measures (termination) | `measure.rs` (1,904) | 16 / 27 / 8 (+5 above) |
| Functions, signatures, constructors, tuples | `functions.rs`, `signatures.rs`, `constructors.rs`, `tuples.rs`, `some.rs`, `call.rs` | 22 / 51 / 1 |
| Definitions and the block | `definition.rs` (2,673), `local.rs`, `root_module.rs`, `expected_types.rs`, `logs_declared.rs` | 17 / 43 / 26 (+21 above) |
| The layer (`Walking`) | `layer.rs` (539) | 0 / 30 / 33 |
| Bottom state | `checker_state/checker.rs` (2,413, 230 items) and 13 more files | no knot; 10-module cycle, cut 55 |

Below the knot and free of `Walking` are 232 items (`scripts/free.py`). Almost all are data: `Row`, `Test`, `Meetings`, `InWork`, `Step`, `Ends`, `Cell`. The rest of the code "below the knot" takes `&mut Walking` (435 of 709 non-knot items). So it is a leaf of the call graph but not of the dependencies, because through `Deref` it reaches the whole chain.

The exact cut of the item knot is six edges (`function_cuts.tsv`). Three are the recursion: `check_against→check_form`, `infer→infer_meeting`, `take_up_alone→in_its_place`. One is internal to the rows: `Rows::value→Rows::tree`. Two are back edges into the statement in work: `call::argument→front::named` and `places::write_cell→starts::started`.

## 3. The target

**Crates.** No new crate in this area.

- `luminus_checker` keeps the recursion: 31,100 lines.
- `luminus_checker_state` keeps the bottom layer: about 6,800 lines once `path_index.rs` goes to the count.
- `luminus_checker_report` and `luminus_names` are kept. Neither has an item knot. Their module cycles are cheap: 3 modules with cut 2, and 3 modules with cut 5 (`module_cycles.tsv`). `luminus_names` is one concept, "what a block is read from" (`lib.rs:1-8`), and 7 crates read it.

**Module tree of `luminus_checker`.** Line counts are sums of whole files. A count marked ~ is my estimate of the share of a file being split.

```
walk/          the recursion: its interface and the dispatch          ~2,200
  mod.rs       infer, check_against, written_type, type_form, walked,
               own_body, own_signature, infer_function (expression.rs:100-610)
  dispatch.rs  infer_form, infer_other, check_form, check_inferred (expression.rs:611-1110)
  calls.rs     call, call_with, call_written, callee_of, builds (expression.rs:2061-2510)
  steps.rs     Step, postpone, drain, go_on (steps.rs, waits.rs)
  layer.rs     Walking (layer.rs)
sequence/      what a form writes into the statement in work        ~3,100
  front.rs  binding.rs (statements.rs bind_*)  ends.rs  paths.rs  writes.rs  labels.rs
names/         a mention, a member by name, a local member  local.rs environment.rs  ~1,300
patterns/      matrix.rs (Row, Test, read, split, held) tree.rs  match.rs  tags.rs  casts.rs  ~3,400
places/        places.rs  operand.rs (expression.rs:1549-2060)  cells.rs  records.rs  starts.rs  refreezing.rs  arrays.rs  ~3,500
operators/     operators.rs  literals.rs  decide.rs                    2,429
loops/         loops.rs  loop_heads.rs  waits.rs  servers.rs           ~3,200
termination/   measure.rs                                              ~1,750
meetings/      meetings.rs                                             2,229
forms/         functions.rs  signatures.rs  constructors.rs  tuples.rs  some.rs  block.rs  call.rs  ~3,000
definitions/   block.rs (check_block)  definition.rs  lifted.rs  root_module.rs  expected_types.rs  logs_declared.rs  ~3,800
```

**How a form reaches the recursion.** A form still calls `check_against` directly. rustc's 28 `impl FnCtxt` files call `check_expr_*`, and every Lean elaborator calls `elabTerm`. What changes is that the call has a name the structure knows. `walk/mod.rs` re-exports the walk's interface: 33 items are named from outside `walk` today (`scripts/iface.py`). `sequence/mod.rs` re-exports the interface of the statement in work: 78 items today. A line of `luminus_cli/tests/structure.rs`, `WALK_ORDER`, keeps the module graph a DAG in the order `definitions > {forms, names, patterns, loops, termination, meetings, operators, places} > sequence > walk`. The only exception is an edge into an item those two `mod.rs` files re-export. This is Lean's shape: its modules are acyclic and `elabTerm` is the one way back up (`Elab/Term/TermElabM.lean:658,1735`). Here the way up is a direct call allowed by name instead of a table.

**Bottom state.** `Checker { rules, state }` becomes `Checker { rules, here, scope, said, outside, declared, unknowns, logs, dependents }`. Each part is a type with private fields in its own module, and each part marks and takes back its own fields.

| Part | Fields of `CheckerState` today (`checker.rs:791-873`) | Functions using it / lending it |
|---|---|---|
| `Here`: the statement in work, `Copy` read | `statements, statement, statement_index, statement_facts, finishing, check_asked` | 218 / 10 |
| `Scope`: names, binders, origins, versions of what the walk stands under | `scope, innermost, innermost_of, binders, locals, changes, surroundings, surrounding, held` | 146 / 63 |
| `Said`: what the block said | `errors_said`, `logs.diagnostics` | 157 / 152 |
| `Outside`: what the block reads of the file and the run | `decided, names, program, roles_read, roles_in_work, instances_*, numbers` (and `roles.rs`, `resolve.rs`, `main_of_build.rs`) | 94 / 70 |
| `Declared`: the block's own declarations | `own, own_types, admissions, places, cycles` | 49 / 12 |

`unknowns` stays private, behind its door `unknowns()` (`checker.rs:193`), because that door first makes the entries the rules made. `index` leaves for the count (below).

## 4. Before and after

**(a) A leaf of the rows, and the state it borrows.** `rows.rs:672`, today:

```rust
fn kind(&self, check: &mut Walking<'_>, place: usize, pattern: Node) -> Stopping<Kind> {
    let type_ = self.places[place].type_;
    let statement = check.state.statement();
    ...
            check.state.constructors(mentioned.block, mentioned.member).map(<[Constructor]>::to_vec)
    ...
            Err(check.state.error(Code::MatchOnTypeWithoutConstructors, at_node(blamed), Message::new("")))
```

After (`patterns/matrix.rs`):

```rust
fn kind(&self, check: &mut Walking<'_>, place: usize, pattern: Node) -> Stopping<Kind> {
    let type_ = self.places[place].type_;
    let statement = check.here.statement;
    ...
            check.declared.constructors(mentioned.block, mentioned.member).map(<[Constructor]>::to_vec)
    ...
            Err(check.error(Code::MatchOnTypeWithoutConstructors, at_node(blamed), Message::new("")))
```

The one function that needs two parts is a method of `Checker` that reads both. That is the only place `Where` is read:

```rust
// luminus_checker_state/src/said.rs
impl<'s, C> Checker<'s, C> {
    pub fn error(&mut self, code: Code, at: impl Where, message: Message) -> Stop {
        let place = at.place(&self.here);          // Where::place takes &Here, not &CheckerState
        self.said.say(Diagnostic::new(code, place, message));
        Stop::Reported
    }
}
```

The struct today (`checker.rs:791`) has 34 fields in one namespace, and its mark names all of them. After:

```rust
pub struct Checker<'s, C = Check<'s>> {
    pub rules: C,
    pub here: Here<'s>,        // here.rs: Copy; set by start_statement and the settings
    pub scope: Scope<'s>,      // scope.rs: enter, leave, find, move_to; its own trail
    pub said: Said,            // said.rs: say, said, take_said_since; ErrorsSaid
    pub outside: Outside<'s>,  // outside.rs: role, instance, block_at, operation_of
    pub declared: Declared<'s>,// declared.rs: declare_former, may_write, constructors
    unknowns: Unknowns,        // the door: unknowns(check)
    pub logs: Logs,
    pub dependents: Dependents,
}
```

`roles.rs`, `resolve.rs` and `main_of_build.rs` stop writing `impl CheckerState`. Each becomes the methods of its own part. That `impl CheckerState` spread over several files is what makes the 10-module cycle (cut 55).

**(b) How a form reaches the recursion.** Today, 21 files each write their own `use crate::expression::{...}`. Examples: `operators.rs:109` `use crate::expression::{call_written, check_against, not_built, walked};`, `rows.rs:116` `use crate::expression::{Scrutinee, builds, call_with, check_against};`, `statements.rs:50`. Some of what they import lives in `expression.rs` but is not the walk at all: `Scrutinee` and `match_on` belong to patterns, `project` and `operand` to places. After:

```rust
// walk/mod.rs: the walk's interface, the one way back up the module order (WALK_ORDER).
//! A form walks its parts through these and nothing else of `walk`.
pub(crate) use self::calls::{call, call_with, call_written, callee_of, builds};
pub(crate) use self::steps::{Step, postpone, drain, part_ends, take_up_chosen};
pub(crate) fn infer<'s>(check: &mut Walking<'s>, node: Node) -> Stopping<Typed> { ... }        // expression.rs:137
pub(crate) fn check_against<'s>(check: &mut Walking<'s>, node: Node, expected: Expected)
    -> Stopping<Typed> { ... }                                                                   // expression.rs:178
pub(crate) fn written_type(...) ...                                                              // expression.rs:198

// operators/operators.rs
use crate::walk::{call_written, check_against, not_built, walked};
// patterns/tree.rs
use crate::walk::{builds, call_with, check_against};
use crate::patterns::r#match::Scrutinee;
```

The bodies do not change. What changes is that "who may call up" becomes a list of 33 items in one file, and a test refuses any other upward edge.

**(c) What the checker asks of the path, from my side.** Today `path_index.rs:801-865` has six public questions. They take `&mut Checker`, take the index out of the state with `mem::take`, read the log, and put the index back. The walk itself asks only `spent` and `later`. Asking, search and tokens ask the rest (14 calling functions in all). What the checker needs is four questions about the path to where the search stands:

```rust
// in the count, read-only over its log (another designer's crate)
fn spent(&mut self, local: Local, fields: &[u32], read: Through, before: Option<Order>)
    -> Result<Option<Spot>, Waits>;               // spent, spent_before, spent_through_field
fn bound_at(&mut self, local: Local) -> Option<Order>;
fn opened_into_names(&mut self, local: Local) -> bool;
fn on_the_path(&mut self, at: u32) -> bool;       // and OnThePath::reaches over a Point
```

Two things stay in the checker: `later()`, which marks where a part walked later stands, and the setting `StandingAt`. `spent` can wait because it asks the class of each field it read (`check.held(...)`, `path_index.rs:~703`). So the count must take that class as an argument, or answer `Waits`.

## 5. What gets better, in counts

| Measure | Today | After | How |
|---|---|---|---|
| Module cycle of `luminus_checker` | 39 modules, cut 235 | 0 outside the two interfaces, once 16 back edges move | `scripts/groups4.py`: concept groups, the six cut edges, data below; 6 mutual pairs and 16 edges remain, all listed |
| Upward calls with a name | none: 110 knot items called across files | 33 (`walk`) + 78 (`sequence`) | `scripts/iface.py` |
| Largest file | `rows.rs` 2,858; `expression.rs` 2,760 is 6 concepts | about 2,250 (`patterns/tree.rs`) | estimate from the split points |
| `Checker.state` lent | 285 functions, 74 modules, 6 crates | `said` 152, `outside` 70, `scope` 63, `declared` 12, `here` 10 | `scripts/parts.py`, method→part; my mapping gives 282 |
| Functions naming one part only | 406 of 518 | the same, but now visible in their types | `parts.py` |
| Module cycle of `luminus_checker_state` | 10 modules, cut 55 | expected ≤ 3 (`layer`, `context`, `logs` stay generic) | `module_cycles.tsv`; not rerun |
| `checker.rs` | 2,413 lines, 230 items | 5 files, the largest about 700 (scope) | estimate |

## 6. What it costs to run

Nothing changes on a hot path. No item gains a generic parameter, a `dyn` or a `RefCell`. Code moves between modules of the same crate, so inlining and codegen units are unchanged in kind. `check.state.error_found_by(..)` becomes `check.error_found_by(..)` through the same `Deref` chain, with one field projection fewer. `here.statement` is the same `Copy` read that `statement()` is today (`checker.rs:1662`). Splitting `mark`/`back` into five parts does the same work as today's one destructuring. I know this from reading the signatures, not from a measure. The instruction count of `cargo test` is the measure to take after move 5.

## 7. The moves in order

1. **Mechanical.** Make the directories. Split `expression.rs` into `walk/{mod,dispatch,calls}`, `names/mention`, `places/operand`, `patterns/match` and `definitions/lifted`. Split `statements.rs` into `forms/block` and `sequence/binding`. Bodies do not change. Imports go through `walk::` and `sequence::`.
2. Move the 16 back edges `groups4.py` lists. `signatures::SourceBinders` goes under `sequence` (loops uses it 13 times). `measure::{walk_part, rewritten, again_part}` goes to `definitions` (they call `statement_ends`, `reserve`). `cells::{cell_of, role, Library}` goes to a module below `operators` and `loops`. `local.rs` goes to `definitions`. `literals::{repeated, constant_address}` go to `places`.
3. Add `WALK_ORDER` to the structure test.
4. Split `CheckerState` into its five parts in `luminus_checker_state`, each with its own mark. Move the `impl CheckerState` blocks of `roles.rs`, `resolve.rs` and `main_of_build.rs` to their parts.
5. Rewrite `check.state.<method>` in 457 functions of 6 crates, by a table from method to part. This is mechanical.
6. With the count's designer: the four path questions go into the count, and `path_index.rs` leaves.
7. Narrow `sequence`: 78 items is too wide (below).

## 8. What I rejected

- **Crates by concept for the walk.** A `luminus_checker_patterns` crate makes a cycle with cut 14 pairs. It names 45 items of the checker back, `Walking` and `check_against` among them (`b_patterns.md`). 716 of 948 items reach `Walking`.
- **A crate for the walk's data** (232 items free of `Walking`, plus `Walking`). It has no cycle, but 484 items would become `pub` and 39 impls are refused (`c_walk_state.md`).
- **A `Walk` trait with forms generic over it.** Every form would be monomorphized in the top crate anyway, so the build gains nothing, and about 700 signatures would gain a parameter.
- **Lean's table of elaborators.** It puts an indirect call on `check_against`, the hottest call.
- **"Accept the cycle" (first round).** It is true of the six edges and false of the 2,519 module pairs around them.
- **Private `Checker` fields alone.** The first round found it guards little. Parts with private fields guard what matters.

## 9. What I could not settle

- **Is the module DAG reachable with only the 16 moves?** `functions::function_read→loops::body` may be real recursion: a function that calls itself is a loop. Then `loops::body` joins the walk's interface. To settle it, rerun `groups4.py` with each move applied as an item override.
- **Is `sequence` one concept?** 78 interface items, 37 of them in `writes.rs` and `ends.rs`. To settle it, read `writes.rs`.
- **`Checker::error*` on the chain.** The `CHAIN` test refuses a name that a rules layer also has. It answers on the first build.
- **`Outside::role` takes `&mut`** to log `roles_read` (`roles.rs:235`). Is that log a read that the region's journal of readings should hold? That is for the state designer.

## 10. Claims

1. The item knot of `luminus_checker` is 279 of 948 items, and six edges cut it: `function_cuts.tsv`, rows `luminus_checker`.
2. 716 of 948 items reach `Walking` (`layer.rs:35`): `python3 /tmp/luminus-design/checker/scripts/free.py`.
3. 435 of the 709 items outside the knot name `Walking` directly: `scripts/walking.py`.
4. 518 functions call a `CheckerState` method, 406 of them methods of one part, and 282 call a `&mut` one (said 152, outside 70, scope 63): `scripts/parts.py`.
5. `CheckerState`'s fields are at `checker_state/src/checker.rs:791-873`, and `statement()` takes `&self` and returns a `Copy` (`:1662`).
6. `error`/`error_found_by` read the place through `Where::place(&CheckerState)`: `checker.rs:1526-1545, 2369-2383`.
7. `check_against` and `infer` are thin wrappers around `check_form`/`infer_form`: `expression.rs:137-193`.
8. 21 files import `crate::expression::*`: `grep -rn "^use crate::expression" compiler/crates/luminus_checker/src`.
9. With `walk` and `sequence` as allowed upward targets, 6 mutual group pairs and 16 edges remain: `python3 scripts/groups4.py ""`.
10. The patterns trial split cycles with cut 14 pairs, and the walk-data trial makes 484 items `pub` with 39 impls refused: `b_patterns.md`, `c_walk_state.md` (from `tools/structure/propose.py`).

How the counts can be wrong: the item graph misses edges through trait methods and generics. The groups in `groups*.py` are by file, with hand-written overrides for `statements::bind_*`, a few `loops::` items and `measure::walk_*`. The method→part table in `parts.py` is my reading of method names, not of their bodies.
