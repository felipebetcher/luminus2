# Verification of `surroundings.md`

Checked against `1aa94326d`; the fact base is `eacc77d56`.

## Verdict

The front-end facts hold: the checker names no item of `luminus_syntax`, and the `propose.py` numbers come out the same when run again. The headline claim is wrong. Lists keyed by a crate name survive in every version of the plan: `DECIDERS`' "within" column, 7 inline crate lists, the crate table in `architecture.md`, and the checker designer's new `WALK_ORDER`. Markers can also be carried across a crate wall with nobody looking again. Two of the three types fail as written. `Reserved` cannot work, because `numbers.rs` gives a slot twice and reads a run that is only half given. The "pass the matched fields" code does not compile, because `values` borrows `self`. `Violation` survives. The names `luminus_run` and `luminus_abstract_syntax` need another look: `luminus run` is already the subcommand that runs a program, and none of the other six designs uses the `rules_`/`checker_` scheme.

## 1. The claims

1. **Holds.** In the source view, the checker crates name 0 items of `luminus_syntax`. `luminus_names` names 6: `Mark` and its variants. The bottom line says "two enums", but `form.rs:182` re-exports `Level` and `Mark`, and only `Mark` is named.
2. **Holds.** The counts are 246 items and 4,189 places. The cli names 9 items in 24 places.
3. **Partly.** The manifests hold it. But by name, the checker crates read 1,100+ items of the rule members (typing 243, work 113, …) through `luminus_rules` re-exports, so the wall is in `Cargo.toml` only. `luminus_checker` also depends on `luminus_levels`, and `HANDED_CODE` scans that crate as rules code. That is typing.md's point 4. The scheme files `levels` under base, so the scheme dodges the edge without settling whether `levels` is trusted.
4. **Holds.** "reduce" appears 38 times in `language/`, always for computation. "Reduced form" never appears there.
5. **Holds.** See `structure.rs:91-93`. The `Map` import is not needed: `BTreeMap` would do, and the crate would then depend on nothing.
6. **Partly.** My bracket count gives 4,110 lines of list bodies, before the doc comments. My crude count gives 76 openers and 310 path lines in `DECIDERS`, against the design's 71 and 336.
7. **Holds.** See `diagnostic.rs:250-259`. 101 codes, 32 with several sections, 94 sections. I count 27 `.found_by(` and 132 `error_found_by(`.
8. **Holds as to the code.** See `addresses.rs:385-404` and `forms.rs:2048, 2437-2444`. But `forms.rs` holds 29 `return Err(Wrong::malformed().into())`, not 23.
9. **Holds.** The asserts in `worth.rs` sit under `#[cfg(test)]` (line 42).
10. **Holds as counted** (260 commits, 6 hits). But none of the 6 `checked_block` is in backticks (`architecture.md:819, 823, 852, 1663-1665`), so the proposed rule "every backticked path resolves" catches none of them.

## 2. The numbers

I ran `command_apart.txt` and `parallel_down.txt` again into `verify-surroundings/`. Both outputs are byte-identical to the design's. No patched tool was used.

## 3. The code after

- **(a) Marker.** The "before" is real (`structure.rs:3155`, `tuples.rs:115`). Whether a marker can be forged or forgotten, list by list:
  - **Forging.** It is the same act as editing a list: text in the same diff. The difference is the audit. Today `git log -p structure.rs` shows every exception ever added. With markers they are scattered. The fix is cheap: keep the per-site markers, and also pin one count per rule in tidy. That table is keyed by rule, not by path. base.md refuted counts *in place of* sites, not counts beside them.
  - **Forgetting.** A split function is caught: the marker stays on one half, and the other half's pattern fails. A move to another crate is not caught: the marker travels with the code. A path-keyed list refuses that move and forces a second review. This matters for rules whose meaning is a crate: `DROPPED_ERRORS` ("the checker whole"), `HANDED_CODE` (the public functions of the rules), `ORIGIN_READERS`, and `DECIDERS` (71 "within" scopes). Each needs a scope per rule, so a list of crate names survives. It can be derived from group prefixes only if every crate carries one.
  - **List by list.**
    - `RULES` can be derived only if every trusted crate is `luminus_rules_*`. conversion.md's `luminus_layout` and `luminus_block_in_work`, and typing.md's `luminus_cells`, `luminus_forms` and `luminus_finished`, are not.
    - `LAYERS`, `CHAIN` and `MIRRORS` go only with contexts.md's views.
    - `READ_THE_REDUCED_FORM` becomes a crate table in a document. That is still a list keyed by crate name, and a rename rewrites it. It could instead be derived: "no `luminus_checker*` manifest names `luminus_syntax`".
    - `ROLE_MENTIONS` is keyed by file (`luminus_checker_asking/src/library.rs`), not by role, so it cannot be a column of `roles!`.
    - `TOKEN_ROLES` as a column puts the search's reasons into the names crate's table. The lower table would then list its readers.
    - `QUESTIONS`' third column is a list of modules. A marker "on the enum's declaration" keeps those paths, so the markers must go at the reading modules instead.
    - `ORIGIN_READERS` cannot become "the type". `luminus_checker`, `_search`, `_tokens` and `_asking` all depend on `luminus_checker_report` and call it during the check. Whoever hands the report its origins therefore holds them. It works only if origins are read after the check, as rust-analyzer's source map is.
    - `CONSTANTS`, `COSTLESS` and `TABLES` as doc conventions are sound: they are properties of each item.
- **(b) `Violation`.** It compiles and is better. It is 2 bytes, against 4 today (`Code` u16 plus `Option<u8>`), not "the same". Every multi-section maker that names no section today prints "them all" (`diagnostic.rs:263`). Once it must choose, that output can change, so expected outputs may move.
- **(c) `exactly` / `Reserved`.** `Reserved { left }`, counted down by a positional `give`, proves nothing. `numbers.rs:707-737` reads `argument(run, held).is_none()`, gives `held` and then gives it again. `cast.rs:291` gives at `parameters + field` into a run already partly given. So "a run is whole before any node holds it" is not shown. Worse, `exactly` returns `None` both for a wrong count and for an empty slot. That turns today's `Err(malformed)` into `Ok(None)`: "not a static cell". A refusal becomes an answer. Keep the refusal:

  ```rust
  pub fn exactly<const N: usize>(&self, run: Arguments) -> Result<Option<[Value; N]>, Wrong>
  // Ok(None): other count; Err(malformed): a slot not given
  ```

  That removes the repeated lines and none of the refusals.
- **(d) Matched fields.** It does not compile. `self.work().form(term)` returns `Form<'_, _>` (`luminus_work/builder.rs:345`), and `values: Inferables<'t>` borrows `self`, so `self.infer_view(term, View { values, .. })` is E0502. It compiles only with contexts.md's split of the store from `&mut self`, or with the collect moved into the driver. That second option is the same allocation, but in the driver's frame, which `#[inline(never)]` keeps small.
- **Command bin-only.** This is the wrong direction. rustc keeps `rustc_driver_impl::main` in a library behind a one-line binary, so the tests run it in process. The command is 406 lines. Keep `run` in the library and drop the re-export cycle instead.

## 4. The cost

`Violation` is on the error path, but it is not a cost: errors made in attempts get smaller. `exactly` costs N reads, as today. `Reserved` is dead (see 3c), so its decrement does not arise. The passed fields change nothing at run time. I agree that no other hot path is touched.

## 5. What it leaves out

- `history.md` finds that the defects were found by run-time refusals (LUS9003 in 8 unkept waits). Its rule "every wait has a keeper" is a structure check that nothing writes today. `WAITS` checks who *names* a wait (copies.md:329). The design turns `WAITS` into markers and adds no keeper check.
- `history.md` also credits rules 2-5 (wrong section, destructuring) with 0 fixes in the window. `Violation` and the passed fields are cheap, but they answer no recent defect.
- It does not count the hidden crate lists: 7 `"luminus_x|luminus_y"` strings, 11 crate literals in test code, and the 11-crate list in `a_value_is_read_as_it_stands_where_it_is_listed`.
- `luminus_cli`'s normal dependency on `luminus_decide` is used only by `tests/depth.rs`. The facade rule would refuse it.

## 6. Against the others

- **Names.** No other design uses the scheme. They propose `luminus_layout`, `luminus_block_in_work` (conversion), `luminus_cells`, `luminus_forms`, `luminus_finished` (typing), and `luminus_proof_goals`, `luminus_decided_theories`, `luminus_library_propositions`, `luminus_token_search` (search). `forms` is used four ways already: syntax, reduced, terms and typing. `finished` is no noun.
- **`AS_IT_STANDS`.** base.md makes `as_it_stands()` the only door and lists *every* call in every crate above values: about 40 more sites. It rejects counts. This design says the list "shrinks once `Value` is opaque". The two are opposite.
- **Lists.** checker.md adds `WALK_ORDER`, a module order: a new path-keyed list. typing.md adds a manifest check, and a test guarding the makers once its split lands.
- **`contexts.md`.** This design's target can be written with views. Views are what make 3(d) compile, and they remove `CHAIN`, `MIRRORS` and `LAYERS`.

## 7. Where it is too timid, or wrong

- **`luminus_run`.** `luminus run` is the subcommand that runs a program (`language/compilation.md:178, 280`). "A run of the machine" and "a run of values" (`Arguments`) appear more than 20 times. This repeats the fault the design finds in "reduced". rustc says `rustc_driver`/`rustc_interface`; `Driver` is taken here. `luminus_compile` or `luminus_session` would carry no clash. Ask the owner only if neither fits.
- **`luminus_abstract_syntax`.** It is acceptable. The pair "concrete/abstract" is Agda's, and "reduced form" appears only 12 times in prose, so the rename is cheap.
- **Tidy's place.** A tidy is no part of the compiler. Put it at `compiler/tidy` or `tools/tidy` (like rustc's `src/tools/tidy` or rust-analyzer's `xtask`), depending on nothing.
- **Crate scopes.** The bolder cut is to derive every crate scope from group prefixes, and to make that a precondition the six designs accept. Without it, "no list keyed by a path" is false.
- **Origins.** Make diagnostics carry nodes and have the run resolve origins after the check. Then `ORIGIN_READERS` really becomes a type.
- **Documents.** The root `CLAUDE.md` says "what spans crates is in `compiler/architecture.md`". A `guide/` folder contradicts it unless that line changes. Better: `architecture.md` as the map, plus `compiler/architecture/<mechanism>.md` under the same name. The crate map should be generated from the manifests, not checked against them. The per-crate overview belongs in `lib.rs` `//!`, which the project rule already asks for: 12 crates hold 1-4 lines there today.
