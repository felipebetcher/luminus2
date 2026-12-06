# Surroundings: the front end, the run, the names, the conventions, the refusals, the tests, the documents

## 1. Bottom line

The front end is cut right and stays three crates: it is a chain with no knot, and the checker names no item of the syntax tree (only two enums the reduced form re-exports). What is wrong around it is naming and placement: `luminus_reduced` uses the word the language uses for computation, `luminus_cli` is 88% the run and 12% the command line, `structure.rs` is a workspace lint living in the command's tests, and the crates' own descriptions sit in `CLAUDE.md` files and one 1,690-line prose file rather than in their `lib.rs`. The 24 lists of `structure.rs` become, list by list: things derived from the manifests (5 lists), a column of the role table that already exists (3), and markers beside the code, read by a `luminus_tidy` crate that does not link the compiler (16). No list keyed by a path survives, so a rename rewrites nothing. Three types remove the largest families of `malformed()` with no new cost on a hot path: a run read as `[Value; N]`, the fields a `match` already took apart passed on, and a `Violation` (a code together with its section) in place of `found_by(&str)`.

## 2. What is there today

| Concept | Where | Lines | Knot / cycle (measured) | Verdict |
|---|---|---|---|---|
| Errors as data, the table of codes | `luminus_diagnostics` (code 240, diagnostic 319, fix 160, json 128, text 107) | 1,010 | none | keep; `found_by(&str)` becomes a type |
| Tokens, tree, parser, grammar forms | `luminus_syntax` (parser 2,463, form 891, tree 478, token 392, error 333, lexer 228) | 4,822 | none | keep; split `parser.rs` by category |
| Reduced form: per statement, lazy, flat, origins beside | `luminus_reduced` (form 2,015, nodes 1,437, statement 152, origin 123, file 90) | 3,885 | 4 modules, cut 13 pairs; no item knot | keep the cut; rename; origins as a separate handle |
| The run: sources, order, check, fix, target, threads | `luminus_cli/src` (check 1,125, sources 998, parallel 448, fix 237, order 152, target 77) | 3,037 | 3 modules, cut 1 | rename `luminus_run` |
| The command line | `luminus_cli/src` (command 205, arguments 192, main 9) | 406 | — | bin-only modules of `luminus_run` |
| Program harness and meetings | `luminus_cli/tests` (runner 901, programs 531, meetings 5,876) | 7,308 | — | own crate |
| Other suites | coverage 609, depth 561, modules 310, command 247 | 1,727 | — | one binary |
| Structure lists and scans | `luminus_cli/tests/structure.rs` | 6,289 (lists 4,443) | — | `luminus_tidy` |
| The store | `luminus_cache` | 1,368 | none | keep as is |

Shown, not assumed, for the front end (facts.sqlite, source view):

- Who names `luminus_syntax`: `luminus_reduced` 246 items in 4,189 places; `luminus_cli` 9 items (24 places: `SyntaxTree::statements`, `errors`, `SyntaxError::diagnostic`); `luminus_names` 6 items, all `Mark` and its variants re-exported by `luminus_reduced`. The six checker crates: zero.
- Who names `luminus_reduced`: checker 313 items, names 171, the other checker crates 115, cli 17. So the checker reads one representation and the tree has one reader.
- This is the AST → HIR lowering of rustc (`rustc_ast_lowering`) and the syntax → `hir-def` lowering of rust-analyzer: a lossless tree for fixes and rewrites, a second form with names interned and sugar merged for the checker, and a table of origins beside it (rust-analyzer's `BodySourceMap`). The two `Expression` enums (`syntax/form.rs:171`, `reduced/form.rs:231`) look alike but differ where they must: `Token` against `Name`, `UnnamedConstructor` merged into `Constructor`, `FunctionType` split from `Function`, literals as one form.
- `luminus_cache` panics on nothing it reads: 0 `expect`/`assert` in `store.rs` and `key.rs`, 113 in `tests.rs`. The count of "115 panics in the cache" in `refusals.md` was its tests.

## 3. The target

### The scheme of names and folders

rustc groups by the representation a crate is over (`rustc_ast_*`, `rustc_hir_*`, `rustc_mir_*`), and rust-analyzer by a facade and its members (`hir` over `hir-def`, `hir-ty`; `ide` over `ide-db`, `ide-completion`). Both keep every crate in one flat folder named exactly as the crate. Here:

1. Every crate is `compiler/crates/<crate>`, flat, and the folder is the crate's name. `ls` sorts a group together.
2. A name is `luminus_` + the noun of the concept the crate holds. A rank or a role in a chain is no concept: `work`, `writer`, `asking`, `state` and `report` go.
3. A group with a facade is `luminus_<group>` (the facade) plus `luminus_<group>_<concept>` (the members). Outside the group, only the facade is a dependency. Two groups: `luminus_rules_*`, the trusted part that decides, and `luminus_checker_*`, the part that searches and proposes. Today no crate outside the rules depends on a member of the rules (manifests read above), so the prefix states a wall that already holds. One tidy rule checks it against the manifests.
4. The base and the front end take no group prefix (`luminus_terms`, `luminus_values`, `luminus_syntax`), like `rustc_index` and `rustc_span`.

| Today | Target | Why |
|---|---|---|
| `luminus_reduced` | `luminus_abstract_syntax` | In `language/`, "reduce" is computation (theory.md:256, 311, 357, 395, 502…: "a `match` that does not reduce"). In a dependent type checker, "reduced" reads as "normalized". Agda's pair is `Syntax.Concrete` / `Syntax.Abstract`. |
| `luminus_syntax` | keep (`luminus_concrete_syntax` if the owner wants the pair) | It is the tree as written. |
| `luminus_levels` | `luminus_universe_levels` | "levels" alone collides with the levels of a graph and the layers. |
| `luminus_cli` | `luminus_run`, binary `luminus` | `language/errors.md` and `architecture.md` call this "a run". "Driver" is taken: here a driver is whoever drives the rules (`Driver`, `HANDED_CODE`). |
| `luminus_work`, `_conversion`, `_count`, `_typing`, `_writer` | `luminus_rules_<concept>`: `luminus_rules_conversion`, `luminus_rules_typing`, `luminus_rules_use_count`, … | Members of the rules facade. The concept designers choose the cuts; any new trusted crate (`certificate`, `layout`) takes this prefix. |
| `luminus_checker_state`, `_report`, `_asking`, `_search`, `_tokens`, `luminus_decide` | `luminus_checker_<concept>` (`search` and `tokens` already are concepts; `asking` is unification and the reading of heads) | Same rule. The checker designers choose the cuts. |
| `luminus_diagnostics`, `luminus_names`, `luminus_cache`, `luminus_structures`, `luminus_terms`, `luminus_values`, `luminus_backend` | keep | Each is already the noun of what it holds. |
| (new) | `luminus_tidy`, `luminus_program_tests` | The lints that are scans, and the harness. |

### Inside the crates of this area

```
luminus_abstract_syntax/src/   file.rs  nodes.rs  statement.rs  origin.rs
                               forms/{mod, statements, expressions, patterns, binders}.rs   (form.rs, 2,015)
luminus_syntax/src/            lexer.rs token.rs tree.rs error.rs form.rs
                               parser/{mod (state loop), cursor, recovery, statements, expressions, lists}.rs  (parser.rs, 2,463)
luminus_run/src/               lib.rs sources.rs order.rs check.rs fix.rs target.rs parallel.rs
                               bin/luminus/{main, command, arguments}.rs
luminus_program_tests/         src/{lib, programs (runner), meetings/{mod, rewrites, reductions, features}}.rs
                               tests/programs.rs (harness = false: the two nets)
                               tests/main.rs (coverage, depth, modules: one binary)
luminus_tidy/                  src/{lib, markers, crates, recursions, costs, constants, tables, waits, deciders, questions, roles}.rs
```

The parser split follows `rustc_parse/src/parser/{expr,item,pat,stmt}.rs` and Carbon's `parse/handle_*.cpp`: impl blocks of one type across files, so it adds no cost. `propose.py` for moving the command out (`surroundings/command_apart.txt`): 30 items move; the one cycle comes from `lib.rs` re-exporting `command::run`, which goes away once the command is bin-only; `fix::write` becomes `pub`. The command's test (`tests/command.rs`) calls `run` today. It would run the binary through `CARGO_BIN_EXE_luminus` instead, as compiletest does.

## 4. Before and after

### a. A list entry becomes a marker (`structure.rs:3155`, `luminus_checker/src/tuples.rs:115`)

Before, in the command's tests, keyed by a path that every move rewrites:

```rust
const AS_IT_STANDS: &[(&str, &str)] = &[
    ("luminus_checker/src/tuples.rs free tuple_of_its_fields",
     "the local a bare name in a field holds, forced: a value that is no local, an unknown among them, holds none"),
```

After, beside the code. It moves with the function, and is read where the call is:

```rust
// structure(as_it_stands): the local a bare name in a field holds, forced: a value
// that is no local, an unknown among them, holds none.
pub(crate) fn tuple_of_its_fields<'s>(check: &mut Walking<'s>, node: Node, /* … */) -> Stopping<Typed> {
```

`luminus_tidy` refuses three things: a gated pattern in an item with no marker of its rule, a marker with no pattern under it, and a marker that names no rule. rustc's tidy works the same way (`// ignore-tidy-<check>`), and so do rust-analyzer's `hit!`/`check!` pairs (`xtask/src/tidy.rs:313`). Once `Value` is opaque above conversion (conventions rule 1, another designer's), most of these markers have no pattern left to excuse.

### b. A code and its section as one value (`luminus_diagnostics/src/diagnostic.rs:250`, `luminus_checker/src/local.rs:305`)

Before: a string checked by a `debug_assert!`, plus a field `section: Option<u8>`, a structure scan that sees only a literal `Code::` first argument (9 makers pass a code by variable), and a net check that a diagnostic of several sections named one.

```rust
pub fn found_by(mut self, section: &str) -> Self {
    let at = self.code.rules().iter().position(|rule| *rule == section);
    debug_assert!(at.is_some(), "{section} is no section of the rule of {}", self.code);
    self.section = at.and_then(|at| u8::try_from(at).ok());
    self
}
// local.rs:305
return Err(check.state.error_found_by(Code::MarkDoesNotFit, "values.md#constants-and-keys", local, message));
```

After: `codes!` writes one enum of sections for each code, and a `Violation` that holds one of them. The code is derived from it, so it has one place.

```rust
codes! {
    StringNotClosed = 3, Error, "a string not closed on the line it starts on", [Grammar = "syntax.md#grammar"];
    MarkDoesNotFit = 2018, Error, "…", [WhereMarksAreWritten = "theory.md#where-marks-are-written",
                                        ConstantsAndKeys = "values.md#constants-and-keys"];
}
// generates: pub enum Code { .. } (unchanged); pub mod sections { pub enum MarkDoesNotFit { WhereMarksAreWritten, ConstantsAndKeys } .. }
// pub enum Violation { StringNotClosed(sections::StringNotClosed), MarkDoesNotFit(sections::MarkDoesNotFit), .. }
// impl Violation { pub fn code(self) -> Code; pub fn section(self) -> &'static str }  + From<sections::X> for each X
pub struct Diagnostic<Place> { violation: Violation, place: Place, message: Message, notes: Vec<Note<Place>>, pub edits: Vec<Edit<Place>> }
// local.rs:305
return Err(check.state.error(sections::MarkDoesNotFit::ConstantsAndKeys, local, message));
```

What goes: `found_by`, `error_found_by`, the `debug_assert!`, `section: Option<u8>`, the test `a_maker_of_a_code_of_several_sections_names_one`, and the part of the net that checks it. A maker that names no section, or a section of another code, no longer compiles. It touches 101 rows (32 codes have several sections, 94 sections between them), 47 `Diagnostic::new`, about 26 `found_by` and 133 `error_found_by`. `Violation` is two bytes, the same as `Code` plus `Option<u8>`.

### c. A run of fixed arity read as an array (`luminus_conversion/src/addresses.rs:385`)

Before: the count is compared, then each position is read again and refused at `malformed()`. About 170 such calls, plus the one inside `argument_at` that 101 callers pass up with `?`:

```rust
let Some(arguments) = node.arguments().filter(|given| given.count() == 2) else { return Ok(None) };
let region = self.state().region();
let (Some(held), Some(content)) = (region.argument(arguments, 0), region.argument(arguments, 1)) else {
    return Err(Wrong::malformed());
};
Ok(Some((held, content)))
```

After: a run is whole before any node holds it, so a whole run has every slot, and the count and the positions are one test.

```rust
let Some([held, content]) = node.arguments().and_then(|run| self.state().region().exactly(run)) else {
    return Ok(None);
};
Ok(Some((held, content)))

impl Region {
    /// The values of a run that holds exactly `N`; none at another count. O(N).
    pub fn exactly<const N: usize>(&self, run: Arguments) -> Option<[Value; N]>;
}
pub struct Reserved { run: Arguments, left: u32 }      // `reserve` makes it, `give` counts down
impl Values<'_> { pub fn whole(&self, run: Reserved) -> Result<Arguments, Wrong>; }  // the one refusal, O(1)
```

Inside the region, `exactly` reads `Option` slots that the type has already proved given. The one remaining `expect` sits beside the type that justifies it. This is King's "smart constructor" and Cranelift's `args: [Value; N]`.

### d. Pass what the match took apart (`luminus_typing/src/forms.rs:2048`, `:2437`)

```rust
// before: the driver matches View, then infer_view matches it again or refuses
Primitive::View { .. } => self.infer_view(term, environment),
fn infer_view(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
    let Form::Primitive { type_, primitive: Primitive::View { address, values } } = self.work().form(term)
    else { return Err(Wrong::malformed().into()) };
// after
Form::Primitive { type_, primitive: Primitive::View { address, values } } =>
    self.infer_view(term, View { type_, address, values }, environment),
```

There are 15 of these in `forms.rs` (23 `return Err(Wrong::malformed().into())` in that file), and none can be reached.

## 5. What gets better, in counts

| Measure | Today | After | How |
|---|---|---|---|
| Lists keyed by a path | 24 lists, 940 entries, 4,443 lines | 0 | 5 lists derived, 3 moved to the role table, 16 as markers (table below) |
| Entries rewritten by renames | 1,251 in 75 commits (`conventions.md`) | 0 | a marker moves with its item |
| `structure.rs` waits on a compiler build | yes: an integration test builds its package's library (all 21 crates) | no: `luminus_tidy` depends on `luminus_structures` alone | `structure.rs:89-91` imports only `Map` |
| Test binaries that link the compiler (cli) | 6, with `runner` compiled into 3 | 3 (`programs`, `main`, the command) | one library for the harness |
| `malformed()` calls (917) | — | about 185 fewer (170 + 15), and `argument_at`'s 101 readers total | refusals.md families |
| Section of a code checked | debug assert + scan + net | the type | b |
| Largest file of the front end | 2,463 (parser.rs) | about 600 | split by category |
| `architecture.md` | 1,690 lines, 1 file, touched by 260 of 2,762 commits | about 400-line map plus one file per mechanism | §3, documents below |
| Crate `lib.rs` overview | 1–4 `//!` lines in 12 crates; ≥116 code names in crate `CLAUDE.md`s | the overview in `lib.rs` | grep counts |

What each list becomes:

| List (entries) | Becomes |
|---|---|
| `RULES` 6, `LAYERS` 6, `CHAIN` 11, `MIRRORS` 3 | derived from the manifests and the `impl Deref` targets; gone when the chain goes |
| `READ_THE_REDUCED_FORM` 7 | the tidy rule that `architecture.md`'s table equals the manifests |
| `TOKEN_ROLES` 47, `VALID_ROLES` 23, `ROLE_MENTIONS` 5 | a column of `roles!` (`luminus_names/src/role_table.rs`): one row says everything the compiler reads of a role |
| `AS_IT_STANDS` 79 + 16 modules, `WAITS` 82, `BOUNDARIES` 13, `WAITING_ENUMS` 13 | markers `structure(as_it_stands)`, `structure(waits)`, … The first shrinks to conversion once `Value` is opaque |
| `DECIDERS` 71 patterns, 336 places | the pattern stays in `luminus_tidy/deciders.rs` (it is the rule: a question and its one answer); the 336 places become markers. 37 patterns have all their places in one crate: where the answer can be private to that crate, the pattern goes |
| `DROPPED_ERRORS` 25 | markers; clippy keeps the 14 methods of `Result` |
| `ORIGIN_READERS` 3 | the type: `Statement` loses `origin()`; `ReducedFile::origins(statement)` is handed to the report, as rust-analyzer's source map is |
| `RAW_CONSTRUCTOR_NUMBERS` 4, `HANDED_CODE` 5, `RANKS` | markers |
| `RECURSIONS` 26 | marker `structure(bounded)`: what bounds the depth. The scan stays; machines empty it |
| `CONSTANTS` 36 rows | the `///` of each constant opens with its kind ("A bound:", "A mark:", "A tuning:"); 6 bounds become a `Bound` type |
| `COSTLESS` 29 | the module's `//!` says "Cost: none, …" |
| `TABLES` 26 | the field's `///` opens "Keeps:" |
| `QUESTIONS` 37, `WHOLE_ENUMS` 8 | a marker on the enum's declaration; private variants where the type designers make them |

What stays a test, because no type can carry it: a recursion passes a guard, every module states its cost, every constant says what it is, every table says what keeps its answers, the text patterns of a wait, of a dropped error and of a question, and the crate graph against its table. That is about 1,900 lines of scans in `luminus_tidy`, and no list.

## 6. What it costs to run

There is one hot-path change: `Reserved` adds a decrement in `give` and one comparison in `whole` for each run the machine builds. `exactly` reads N slots, as N calls of `argument` do today. I did not measure it; it should be counted in the instructions of the program suite before it lands. Everything else runs only on an error path (`Violation`), at compile time (renames, markers, parser files) or in tests.

## 7. The moves in order

1. Make `luminus_tidy` a crate holding `structure.rs` as it is; `check.sh` runs it first. Mechanical.
2. Give each tidy rule a marker reader, and turn each list into markers, one rule per commit, deleting that list.
3. Derive `RULES`, `LAYERS` and `CHAIN` from the manifests. Add the table-against-manifests rule and the facade rule.
4. Move the roles lists into `roles!`.
5. Rename `luminus_cli` to `luminus_run` and make the command bin-only. Make `luminus_program_tests` from `runner` and `meetings`, and merge coverage, depth and modules into one binary.
6. Rename `luminus_reduced` to `luminus_abstract_syntax` and `luminus_levels` to `luminus_universe_levels`; rename the rules and checker crates under the scheme as their designers cut them.
7. Split `parser.rs` and `reduced/form.rs` into folders.
8. `Violation`.
9. Pass the matched fields (15).
10. `exactly` and `Reserved`, after the instruction count.
11. The documents (below).

### The documents

From what I read: rust-analyzer's `architecture.md` (517 lines: Bird's Eye View, Entry Points, a Code Map of one paragraph per crate with 26 "Architecture Invariant" lines, Cross-Cutting Concerns) and the rustc-dev-guide (a book, one chapter per subsystem under "High-level compiler architecture", with crate overviews in each `lib.rs`). Lean has no developer documents in `reference/repos/lean4`; I did not read Lean's. The target:

- `compiler/architecture.md`: the bird's eye view (text → tree → abstract syntax → blocks → checker proposes → rules decide → admitted → report), the crate map table that tidy checks, one invariant for each wall, and the concerns that cut across everything (depth, space, limits, waits, errors). About 400 lines.
- `compiler/guide/<mechanism>.md`: each of today's sections that spans crates for one feature of the language (A call, A match, Unknowns, Universe levels, Termination, Decided holes, …), one file each. A change then touches its mechanism's file and not a shared one.
- `lib.rs` `//!` of each crate: its concept, its invariant and its entry points (this moves from `CLAUDE.md` and the table). Each crate `CLAUDE.md` keeps only how to work there and what goes wrong.
- Prose drifts under renames. It is checked today by nothing: `architecture.md` says "checked_block" 6 times, a leftover of `a9b9def4e`'s rename, and `luminus_cli/src/sources.rs:7` names `luminus_checker`, `reaches`, where the function is `luminus_names::reaches`. A tidy rule that every backticked path in the documents names an item of the fact base would catch both; 4 of 272 code names in `architecture.md` resolve to nothing today.

## 8. What I rejected

- Clippy `disallowed_methods` with `#[expect(reason)]` as the marker. It is one lint for every path, so a site excused for one method is excused for all of them, and `clippy.toml` cannot be scoped to the checker crates without a copy of the file.
- Running the tidy through the nightly structure driver for resolved names: it would make `check.sh` depend on nightly.
- Moving `parallel.rs` into `luminus_structures` (propose.py: 44 items, no cycle): it has no second user.
- A crate prefix on the front end (`luminus_source_*`): it has no facade to state.
- A brand for "a meeting decided" (`DecidedMeeting`): meetings are taken back by attempts, so a handle can outlive its state (refusals.md, open entries).

## 9. What I could not settle

- The instruction cost of `Reserved` on the machine. It is settled by the suite's step and instruction counts before and after.
- Whether `ORIGIN_READERS`' two checker readers (`writes.rs`, `measure.rs`) can read the order of the source from the forms. The list says "the walk does not yet"; that is settled by reading those two functions.
- Whether the 37 single-crate `DECIDERS` patterns can each become private to that crate. 10 or more name an item defined in another crate (by name lookup, which is ambiguous for common names), so the asker would have to move down first.
- The final names of the rules and checker members, which depend on the other designers' cuts.

## 10. Claims

1. The six checker crates name no item of `luminus_syntax`; `luminus_names` names only `Mark` and its variants, through the re-export at `luminus_reduced/src/form.rs:182`. (facts.sqlite: `names` joined with `items` on the owner, `n.package='luminus_syntax'`)
2. `luminus_reduced` names 246 items of `luminus_syntax` in 4,189 places, and no other crate but the cli (9 items) does. (same query)
3. No crate outside the rules depends on `luminus_work`, `_conversion`, `_count`, `_typing` or `_writer`. (`dependencies` table, normal edges)
4. The language uses "reduce" for computation. (`language/theory.md:256,311,357,395,502`)
5. `structure.rs` imports only `luminus_structures::Map` and std. (`structure.rs:89-91`)
6. Its lists are 4,443 of 6,289 lines; `DECIDERS` has 71 patterns and 336 places, 44 call patterns holding 223 of them. (my tokenizer, run in place over `structure.rs`)
7. `found_by` checks its section by `debug_assert!` only. (`luminus_diagnostics/src/diagnostic.rs:250-259`) 32 of 101 codes have several sections, 94 sections in all. (`code.rs` rows)
8. `static_called` refuses with `malformed()` after comparing the count. (`luminus_conversion/src/addresses.rs:385-404`) `infer_view` matches again what the driver matched. (`luminus_typing/src/forms.rs:2048,2437-2444`)
9. `luminus_cache` has no `expect` or `assert` outside `tests.rs`. (`grep -c 'expect(\|assert' luminus_cache/src/*.rs`)
10. `architecture.md` was touched by 260 of 2,762 commits and holds "checked_block" 6 times. (`git log --oneline -- compiler/architecture.md | wc -l`; `grep -c checked_block`)

What I read: the brief, the first-round `crates.md`, `summary.md`, `conventions.md`, `refusals.md`; the front end's module headers and its `form.rs` enums; `structure.rs`'s header and list samples; the harness headers; `clippy.toml`, `check.sh`; rust-analyzer's `architecture.md` outline and `xtask/src/tidy.rs`; the rustc-dev-guide's `SUMMARY.md`; and the rustc, Agda and Lean source trees. The counts of list rows are from a tokenizer over the text, so a row written on one line in an unusual shape can be missed.
