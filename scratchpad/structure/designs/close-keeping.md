# What keeps the conventions, and the loose ends between the seven designs

## 1. Bottom line

Closed as a design. Every list in `structure.rs` gets a new keeper. A list keyed by a path becomes a text mark beside the code. A crate scope becomes a group declared in each crate's own manifest. Four lists stay, because they are keyed by a question or a role, not by a place. A count of marks per rule and group may only go down unless someone edits it. All of this runs in `luminus_tidy`, a crate that depends on nothing. The loose ends are settled as follows:
- The search's `Driver` becomes `Prover`, and conversion's `AsItStands` becomes `ComparisonAsItStands`.
- The certificate goes to `luminus_terms`.
- `Levels` compiles as a view.
- The 975 lines of stated laws stay in conversion: a crate would have to open 47 private items.
- Six crates are renamed under one rule.

## 2. The question

`surroundings.md` said no list keyed by a path survives. Its verifier found four kinds that do: the `DECIDERS` scopes, the inline crate lists, the crate table, and `WALK_ORDER`. It also found that a mark moves across a crate wall with nobody looking. Neither settled text against attribute. `base.md` and `surroundings.md` disagree on `AS_IT_STANDS`. Five verifiers each left one loose end between designs.

## 3. What the code does today

What I read: `structure.rs` lines 1-260, 2565-2630 and 3543-3570, plus `HANDED_CODE` and its test at 4539-4640; `level.rs:50-235`; `layer.rs:30-125` and `440-490`; `convert.rs:255-285`; `value.rs:220-240`; `brackets.rs:680-700`; `certificate.rs:60-66`; the 24 manifests; the designs and verifiers named in the task. The rest I counted with scripts in `close-keeping/`.

My parser of `structure.rs` (`close-keeping/count.py`) finds 25 consts. It counts as follows:

| List | Entries today |
|---|---|
| `RULES` | 6 |
| `RECURSIONS` | 26 |
| `DECIDERS` | 76 patterns, 336 places |
| `CONSTANTS` | 36 rows, 111 names |
| `WAITS` | 3 patterns, 82 places |
| `BOUNDARIES` | 5 patterns, 15 places |
| `WAITING_ENUMS` | 13 |
| `AS_IT_STANDS` | 79 |
| `AS_IT_STANDS_MODULES` | 16 |
| `DROPPED_ERRORS` | 25 |
| `RAW_CONSTRUCTOR_NUMBERS` | 4 |
| `READ_THE_REDUCED_FORM` | 7 |
| `ORIGIN_READERS` | 3 |
| `TOKEN_ROLES` | 47 |
| `ROLE_MENTIONS` | 5 |
| `VALID_ROLES` | 23 |
| `HANDED_CODE` | 5 |
| `RANKS` | one text |
| `COSTLESS` | 29 |
| `LAYERS` | 6 |
| `TABLES` | 26 |
| `CHAIN` | 11 |
| `MIRRORS` | 1 |
| `QUESTIONS` | 37 patterns, 61 module paths |
| `WHOLE_ENUMS` | 8, and 3 places |

That is 921 entries by my cut; `conventions.md` cut 940.

Crate scopes:
- The 76 `DECIDERS` scopes are 6 distinct strings: `luminus_checker` 45, `luminus_` 11, rules plus values 9, `luminus_checker|luminus_names/` 6, `luminus_terms/` 3, rules 2.
- There are 7 inline scopes: `starts_with("luminus_checker")` at lines 3570, 3931, 4170 and 5390; `luminus_rules/` at 2479; `luminus_levels` plus `RULES` at 4579-4588; and 11 crates in one string at 3547.

The 79 `AS_IT_STANDS` entries are 49 in the rules and 30 in the checker.

## 4. What others do

- **rustc's tidy** (`src/tools/tidy/src/style.rs:17`) uses text marks: `// ignore-tidy-<check>`, read by a scan. `issues.txt` is a list that may only shrink. Its header says "NOTHING SHOULD EVER BE ADDED TO THIS LIST", and tidy refuses a stale entry (`ui_tests.rs:12-71`). `deps.rs:229` keeps crate lists by hand. *Taken:* text marks, and a count that only goes down. *Left:* lists keyed by crate.
- **rustc's internal lints** (`rustc_lint/src/internal.rs:66-77`) mark the callee with an attribute (`#[rustc_lint_query_instability]`). Each site is excused with `#[allow(rustc::potential_query_instability)]` (65 sites). The scope is set per crate: bootstrap passes `-Wrustc::internal` to compiler crates (`builder/cargo.rs:1380`), and a crate opts out at its root (`rustc_data_structures/src/lib.rs:12`). These lints read resolved names, which needs rustc's tool-lint API; stable Rust has none, and `register_tool` is unstable. *Taken:* the scope declared by the crate itself at its root, so it moves with the crate. *Left:* the attribute.
- **Lean (Batteries `Linter/Basic.lean`, fetched)** uses `@[nolint linterName]`. Its parser refuses a linter name that does not exist ("linter '…' not found"), and the attribute takes no reason. *Taken:* refuse an unknown rule name. *Changed:* the reason is required. The linters themselves are not in `reference/repos/lean4`, so I read only Batteries.
- **rust-analyzer's `xtask/src/tidy.rs:193-215`** keeps a list of paths (`need_panic`) plus a text mark (`FIXME` on the line before). *Left:* the paths.
- **Clippy's `disallowed_methods`** is one lint for every path, and it does not see patterns such as `Err(_)` or `positions.here(`. *Kept* for the 14 methods of `Result`, as today.

**Text, not an attribute.** An attribute buys exactly one thing: the compiler checks its name. Getting it means a proc-macro crate that every crate depends on, and an attribute on a statement or a `match` arm is unstable. A scan that does not wait for a build still has to parse the attribute as text anyway. So I use text, and the tidy checks the name itself, as Lean's parser does.

## 5. The design

**The mark.** A mark is one comment line, `// tidy(<rule>[ <argument>]): <reason>`. It goes directly above the item it excuses, after that item's `///` comments and attributes. There are two other forms:
- For a whole module: `//! tidy(<rule>): <reason>` in the module's header.
- For a crate that opts into a rule's scope: `//! tidy(scope <rule>): <reason>` in `lib.rs`.

The item is found by the scanner `structure.rs` already has (`functions`, `impl_types`).

**The group.** Each manifest declares its group:

```toml
[package.metadata.luminus]
group = "rules"        # base | syntax | source | rules | checker | run | tools
facade = true          # luminus_rules and luminus_checker only
```

The tidy refuses a manifest with no group. The crate map in `architecture.md` is generated from the manifests (`--bless`) and checked otherwise.

**What stops a mark from being added without a second look.** The tidy refuses:
1. A rule name that does not exist (Lean's check).
2. An empty reason.
3. A mark with no matching pattern under it, the way `#[expect]` works.
4. A mark in a crate outside the rule's scope.
5. A count that differs from the table.

```rust
// compiler/tidy/src/rules.rs: each rule once, with its scope and its counts.
pub struct Rule {
    pub name: &'static str,                 // "as_it_stands"
    pub scope: &'static [Group],            // plus crates whose lib.rs opts in
    pub marks: &'static [(Group, u32)],     // exact; lower is asked, higher is an edit here
}
```

Point 5 is the ratchet. A mark added, or a mark moved into another group, changes this one file: the reviewed diff a list gave, but keyed by rule and group, not by path. A rename or a move inside a group changes nothing. Those moves are where the 1,251 rewritten entries came from.

**Group walls, derived.** The tidy holds a table of allowed edges between groups:
- base → base;
- syntax → base;
- source → syntax, base;
- rules → base, rules;
- checker → base, source, checker, and the rules facade;
- run → anything, but only through facades.

The rule that the checker reads no syntax tree is the absence of a checker → syntax edge. The tidy names no crate.

**Which lists stay as lists.** Four stay, because their key is a question or a role and does not move with code:
- the `DECIDERS` patterns, keyed by a question name;
- the `WAITS` and `BOUNDARIES` patterns;
- the `QUESTIONS` pattern-to-answer pairs;
- `TOKEN_ROLES` and `VALID_ROLES`, keyed by role.

The last two are not moved into `roles!`. As the verifier said, that would put the search's reasons in the names crate.

### Every list, and what keeps it after

| List | What it keeps | After: kept by | Entries now → after |
|---|---|---|---|
| `RULES` | the crates of the rules | `group = "rules"` in the manifests | 6 → 0 |
| `RECURSIONS` | a recursion with no guard, and what bounds it | mark `tidy(bounded)`; the scan stays; machines empty it | 26 → 26 marks |
| `DECIDERS` | one question, one answer | the patterns stay, named; places become `tidy(decides <question>)`; scopes become groups (names joins the checker group); `luminus_values` opts in for 9 and `luminus_terms` for 3 | 76 + 336 → 76 patterns, 336 marks, 2 opt-ins |
| `CONSTANTS` | a limit only refuses | the constant's `///` opens with its kind ("A bound:", "A tuning:", "A mark:"); the 6 bounds become a `Bound` type | 111 → 0 |
| `WAITS` | who names a wait | 3 patterns; marks `tidy(waits)` | 82 → 82 marks |
| `BOUNDARIES` | who forces a wait | 5 patterns; marks `tidy(forces_wait)` | 15 → 15 marks |
| `WAITING_ENUMS` | enums that keep a wait | mark on the enum, `tidy(keeps_wait)` | 13 → 13 marks |
| `AS_IT_STANDS` | who reads a value as it stands | marks `tidy(as_it_stands)`; scope becomes rules and checker (base.md's door) | 79 → 92 marks (79, plus 13 raw readers base.md moves to the door) |
| `AS_IT_STANDS_MODULES` | conversion's modules, whole | module mark | 16 → 27 module marks (11 unlisted modules, verify-base) |
| `DROPPED_ERRORS` | an error dropped whole | marks `tidy(drops_error)`, checker group; clippy keeps the 14 methods | 25 → 25 marks |
| `RAW_CONSTRUCTOR_NUMBERS` | `raw()` and `of_raw` | marks | 4 → 4 marks |
| `READ_THE_REDUCED_FORM` | the checker reads no tree | the group wall | 7 → 0 |
| `ORIGIN_READERS` | origins read by what reports | marks, until the report resolves origins after the check (verify-surroundings) | 3 → 3 marks |
| `TOKEN_ROLES`, `VALID_ROLES` | the search names no role but these | the lists, keyed by role | 70 → 70 |
| `ROLE_MENTIONS` | a role named as a part | marks `tidy(mentions_role <role>)` | 5 → 5 marks |
| `HANDED_CODE` + `RANKS` | code handed to the rules | marks `tidy(handed_code)`; `luminus_levels` opts in at its root; `RANKS` becomes the `///` of `Ranks` | 5 + 1 → 5 marks, 1 opt-in |
| `COSTLESS` | a module states its cost | its `//!` says "Cost: none, …" | 29 → 0 |
| `TABLES` | what keeps a table's answers | the field's `///` opens with "Keeps:" or "No answer:" | 26 → 0 |
| `LAYERS`, `CHAIN`, `MIRRORS` | one method name along the chain | gone with the chain (contexts.md) | 18 → 0 |
| `QUESTIONS` | a variant tested beside its enum | the patterns stay; the 61 modules become `tidy(asks <question>)`; Head's 13 fold into base.md's views | 37 + 61 → 37 + 61 marks |
| `WHOLE_ENUMS` | variants read from the declaration | mark on the enum | 8 + 3 → 11 marks |
| 7 inline crate lists | each test's scope | groups | 7 → 0 |

After the move, no list is keyed by a path. 206 entries stay keyed by question or role. About 795 marks sit beside the code, and 3 crates opt in at their root. The count table has one row per rule and group: about 25 rows.

**`AS_IT_STANDS`: base.md is right, surroundings.md is wrong.** Closing `Value` removes the raw `match`, not a single call of `.as_it_stands()`. All 61 calls above conversion stay; they are the door. Coverage widens to every crate above values, and the 13 unlisted raw readers above conversion become calls to the door. Moving them to `Settled` can change an answer, from "no" to "wait", so that is a fix and is kept apart.

### The tool

`compiler/tidy` holds the package `luminus_tidy`, a workspace member with no dependency (`BTreeMap` replaces `Map`). It reads:
- the text of `compiler/crates/*/src`;
- the 24 manifests: `[dependencies]` and `[package.metadata.luminus]`;
- `architecture.md`'s generated crate map.

It does not read `facts.sqlite`. That base needs a build by the nightly driver, and the tidy must not wait for a build.

**No measure of `tools/structure` becomes a ratchet.** They stay measures, run when a phase closes:
- Knot sizes need the fact base.
- Conversion's knot is the theory's own recursion, so "may only go down" would refuse a legitimate new rule.
- Crate cycles are already refused by Cargo.

The one ratchet is the mark counts, kept in `rules.rs` beside each rule.

## 6. Before and after

**a. A `DECIDERS` place** (`structure.rs:249-253`, `luminus_count/src/log.rs`).

Before, in the command's tests:

```rust
("positions.here(", "luminus_", &[("luminus_count/src/log.rs method position_here",
   "the one answer to what the position the walk stands at is"), …]),
```

After, the tidy holds `Question { name: "positions_here", pattern: "positions.here(", scope: ALL }`, and the code holds:

```rust
// tidy(decides positions_here): the one answer to what the position the walk stands at is.
pub fn position_here(&self) -> Here {
```

**b. An inline scope** (`structure.rs:3931`).

Before: `if !name.starts_with("luminus_checker") { continue }`.

After: `if !scope(&rule("drops_error"), &crate_of(file)).contains(Group::Checker)`. Here `crate_of` reads the manifest of the folder the file is in.

**c. `Levels` that compiles** (`level.rs:80-97`, `layer.rs:37-50`). The model is `close-keeping/levels/levels.rs`. It builds with `rustc --edition 2024` and runs; `LevelsKept` is 24 bytes, three references.

```rust
pub(crate) struct Levels<'s> { keeping: Option<Box<Keeping<'s>>>, refused: u32 }
pub(crate) struct LevelsKept<'a, 's> { kept: &'a mut Keeping<'s>, refused: &'a mut u32, work: &'a Work<'s> }

impl<'s> Converting<'s> {
    fn levels_kept(&mut self) -> Option<LevelsKept<'_, 's>> {          // the one read
        let Converting { below, levels, .. } = self;
        Some(LevelsKept { kept: levels.keeping.as_deref_mut()?, refused: &mut levels.refused, work: below.work() })
    }
    fn fact(&mut self, lower: Option<Level>, steps: u32, upper: Option<Level>) -> Result<bool, Wrong> {
        let Some(mut levels) = self.levels_kept() else { return Ok(true) };   // skips the work, as today
        levels.fact(lower, steps, upper)
    }
}
// LevelsKept::fact: level_sites, rests_on_unstated and path_named read `self.work`, write `self.kept`.
```

It compiles because the work between the two reads touches only the block in work (`level.rs:56`, `:208`, `:216` read `self.work()`/`self.state()`). The view borrows disjoint fields, which the methods on `&mut self` could not.

## 7. What the compiler refuses after that it accepts today

No program changes its verdict. The tidy refuses code it accepts today:
- `luminus_cli`'s normal dependency on `luminus_decide`, which only `tests/depth.rs` uses. It becomes a dev-dependency.
- A mark moved into a crate outside its rule's scope, or into another group without a count edit.
- A crate with no group.
- A stale crate map.

It no longer refuses a rename. None of the fixes in `history.md` is a structure fix of this kind. What the change removes is the churn: 1,251 entries rewritten in 75 commits.

## 8. Cost

There is no runtime cost to the compiler. Running the tidy is O(bytes of sources), as `structure.rs` is today (`structure.rs:87`). What it waits on goes from building 21 crates (the integration test of `luminus_cli`) to building 1 crate with no dependencies. The `Levels` view costs no allocation, `dyn` or `RefCell`: it is three references made once per question, in place of two `Option` reads. I measured no instructions.

## 9. Loose ends, decided

**Names.**
- The trait `Driver` (`luminus_typing/src/brackets.rs:688`) keeps its name. `compiler/CLAUDE.md` calls this concept "whoever drives them".
- The search's struct of two function pointers (search.md:98) becomes `Prover`. It holds what a decider calls to prove what it cannot: `part` and `from_hypotheses`.
- `luminus_values::AsItStands` (`value.rs:228`) keeps its name.
- `luminus_conversion::convert::AsItStands` (`convert.rs:266`, 16 uses in 6 files) becomes `ComparisonAsItStands`, after its maker `compared_as_it_stands` (`convert.rs:731`). `Compared` and `Comparison` are already taken.

**The certificate goes to `luminus_terms::arithmetic::certificate`.** I tested three homes with `propose.py`, moving 30 items each time; the files are `close-keeping/certificate_*.md`. All three give 0 cycles, 0 items made `pub` and 0 refusals.

| Home | Edge from `luminus_decide` | Verdict |
|---|---|---|
| `luminus_terms` | none new: decide → terms already, 318 pairs | **chosen** |
| its own crate | → `luminus_certificate`, 7 pairs | a crate for one function: more to build, nothing bought |
| `luminus_conversion` | → conversion, 7 pairs | the solver would wait on 28,000 lines |

The check imports only `luminus_structures` and `luminus_terms::arithmetic` (`certificate.rs:65-66`). Its data is already in `luminus_terms`, which every rule trusts. With this move, `luminus_decide` stops depending on `luminus_rules` (`search.rs:609`).

**The 975 lines of `reading.rs` stay in conversion,** as the folder `reading/stated_laws.rs`. I patched a copy of the tool, `close-keeping/propose_items.py`. The patch changes three lines:
- `HERE` and `REPOSITORY` become absolute paths, so the copy runs from my folder.
- An assignment line is split at the first space only, so a method path such as `reading::<impl layer::Converting<'s>>::stated_law` can be named.

The owner rule already lets a method be assigned alone. I moved the 16 items above the knot (`close-keeping/above_reading.py`, from the verifier's `generic.py`; 975 lines), and then the 4 facade methods with them:

| Assignment | Result |
|---|---|
| `reading_above.txt`: 16 items | a cycle, cut at the 4 facade forwarders |
| `reading_above_facade.txt`: 20 items | no cycle; new crate → conversion is 86 items in 283 pairs; 47 items must become `pub` |

39 of those 47 are conversion's private reading machinery, among them the fields of `Reader` (`atoms`, `extent`, `fractions`, `goal`, `made`, `source`) and of `HeldGoal`. A type that holds an invariant would grow public fields (`compiler/CLAUDE.md`). A crate of 975 lines does not pay for that. The methods also could not stay methods: Rust refuses an inherent impl of `Converting` in another crate.

**Crate names.** One rule: `luminus_` plus the noun of the concept the crate holds, in the words of `language/` where it has them. The group is not part of the name; it is the manifest's `group`, and no tool reads a name. A crate is renamed only where its name is false, says nothing, or clashes.

| Today | After | Group | Why |
|---|---|---|---|
| `luminus_structures` | same | base | |
| `luminus_diagnostics` | same | base | |
| `luminus_terms` | same, with the certificate | base | |
| `luminus_levels` | same | base | "level" is the language's word |
| `luminus_values` | same | base | |
| `luminus_cache` | same | base | |
| `luminus_backend` | same | base | |
| `luminus_syntax` | same | syntax | |
| `luminus_reduced` | `luminus_abstract_syntax` | source | "reduce" means computation (`theory.md`) |
| `luminus_names` | same | checker | it already sits above the rules facade |
| `luminus_work` | `luminus_block_in_work` | rules | the old name says nothing (conversion.md) |
| `luminus_conversion` | same | rules | |
| (new) | `luminus_layout` | rules | conversion.md |
| `luminus_count` | `luminus_use_count` | rules | "count" is also the count of arguments |
| `luminus_typing` | same | rules | |
| `luminus_writer` | same | rules | |
| `luminus_rules` | same, facade | rules | |
| `luminus_checker_state`, `_report`, `_asking`, `_tokens`, `_search` | same | checker | `_search` keeps the driver (search.md) |
| (new) | `luminus_proof_goals`, `luminus_decided_theories`, `luminus_library_propositions` | checker | search.md |
| `luminus_decide` | `luminus_solvers` | checker | "decide" is a verb |
| `luminus_checker` | same, facade | checker | |
| `luminus_cli` | `luminus_compiler_run` | run | 88% of it is the run, not the command line. `errors.md` calls it "a run"; `luminus_run` would clash with `luminus run`. `compilation.md` means codegen. |
| (new) | `luminus_program_tests` | run | |
| (new) | `luminus_tidy` | tools | |

`WALK_ORDER` (checker.md) is a module order inside one crate. It becomes a module mark, `//! tidy(walk_order <n>)`.

## 10. The moves in order

1. Make `compiler/tidy` hold `structure.rs` as it is, with `BTreeMap` replacing `Map`, and make `check.sh` run it first.
2. Add `group` and `facade` to the 24 manifests. Add the group wall and the generated crate map. Make `luminus_decide` a dev-dependency of the cli.
3. Add the mark reader, with its rule names, reasons, scopes, opt-ins and counts.
4. Turn the lists into marks, one rule per commit, deleting each list as it goes, and replace the inline scopes with groups.
5. Turn `CONSTANTS`, `COSTLESS` and `TABLES` into doc conventions.
6. Move the certificate to `luminus_terms`, and drop `luminus_decide` → `luminus_rules`.
7. Rename the two names, then the six crates.
8. Make `Levels` and `LevelsKept` in conversion.

Each step builds and passes the tidy by itself.

## 11. What stays open

- **Whether widening the `DECIDERS` scopes to groups adds false matches.** A raw grep, without stripping comments, finds about 16, most of them `>> 3` and the definitions of `Expression::Hole` in the syntax crates, which fall out once names joins the checker group. Experiment: run step 4's tidy on `DECIDERS` alone. Every hit gets a mark, or the pattern narrows.
- **The 13 raw readers going to `Settled`.** That changes answers. Each one is tested against `language/` as a fix.

## 12. Claims

1. `structure.rs` has 25 consts, with the counts in §3. (`python3 close-keeping/count.py compiler/crates/luminus_cli/tests/structure.rs`)
2. The `DECIDERS` scopes are 6 strings, and 7 inline crate scopes exist. (`structure.rs:2479, 3547, 3570, 3931, 4170, 4579-4588, 5390`)
3. `AS_IT_STANDS` holds 49 entries in the rules and 30 in the checker; the scan reads the text `.as_it_stands()` in 11 crates. (`structure.rs:3544-3550`)
4. rustc's tidy has text marks and a list that may only shrink. (`tidy/src/style.rs:17`, `ui_tests.rs:12-71`)
5. rustc scopes its internal lints per crate and excuses each site with an attribute. (`builder/cargo.rs:1380`, `rustc_data_structures/src/lib.rs:12`, `internal.rs:66-77`)
6. `certificate.rs` imports only `luminus_structures` and `luminus_terms::arithmetic`. (`certificate.rs:65-66`)
7. `luminus_terms` as the certificate's home gives no new edge, no cycle and no `pub`. (`close-keeping/certificate_terms.md`)
8. Moving the stated laws out needs 47 items made `pub`, 39 of them in `reading`. (`close-keeping/reading_above_facade.md:67-115`)
9. The work between the two reads of `keeping` reads only the block in work. (`level.rs:56, 208, 216`; the model `close-keeping/levels/levels.rs` compiles and runs)
10. The cli is the only crate outside the checker that depends on `luminus_decide`, and only its tests use it. (`luminus_cli/Cargo.toml`; verify-surroundings §5)
