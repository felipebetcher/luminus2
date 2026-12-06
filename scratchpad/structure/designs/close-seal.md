# The seal of `Typed`, and whether typing can be more than one crate

## 1. Bottom line

Closed as a design that holds. Below `pub`, Rust can restrict an item only to a module that contains it, so the strongest seal is one crate and one module. "A rule" means every function of `luminus_typing`. The fields of `Typed` and the struct literal are private to `typed.rs`. `Admitted` gets the same treatment inside `luminus_rules::admission`.

No witness token and no sealed trait can carry the seal across crates. The token's source is itself a `pub` item of the kernel, so the gate falls back to the manifests. Split into four crates, the writer and admission could make a `Typed` with nothing to stop them. So typing by concept becomes four folders in one crate, ordered kernel, cells, forms, finished. Five calls go up between them.

One live hole is found and closed. `Expected::made` is `pub` and `luminus_rules` re-exports `Expected`, so any checker crate can make the type a rule "asked", then get a `Typed` at that type from `hole`.

## 2. The question

`designs/typing.md` put the wall at `typed.rs`. Its verifier found three problems. Two of the 21 reads are writes. The maker stays callable from all 36 files. The four-crate split opens five sealed traits and `filled`, and it gives the writer a maker (`designs/verify-typing.md` §3, §7). Whether a token only the kernel makes could keep the seal across crates was left untested. The chain of `Deref` going away changes condition 1 of the four, and nobody had restated the conditions in terms of views.

## 3. What the code does today (read)

- `typed.rs:106-120`. The fields `term`, `type_`, `made` and `value` are `pub(crate)`; `holding` is private. All eight fields of `Made` (`:135-164`) are `pub(crate)`. The only struct literals are in `typed.rs`. I checked with grep: the `Typed {` hits in other files are return types.
- The makers are `pub(crate)`: `typed` (`:456`), `part_now` (`:796`), `given_back` (`:755`), `with_class` (`:217`) and `expected` (`:439`). `again` (`:735`) is `pub` and copies only a part that stood where nothing counts.
- **`Expected::made` is `pub`** (`:373`). `luminus_rules/src/lib.rs:141` re-exports `Expected`. Its only caller is `typed.rs:440`. The rule `hole` (`writes.rs:293`) is `pub`, the checker calls it (`luminus_checker_asking/src/unify.rs:2372`), and it answers a `Typed` at `expected.type_`. Its only test of the `Expected` is the attempt, which a driver can read from any part (`Typed::attempt`, `:175`). `luminus_typing/CLAUDE.md` says the maker of `Expected` is private, under the old name `Expected::of`. The code disagrees.
- **Who makes a `Typed`.** The fact base was queried for owners that name `typed`, `part_now`, `given_back`, `with_class` or `inferred`. It gives 28 functions in 12 files besides `typed.rs`:
  - forms 6, cells 5 and cell_views 2, binders 3, equality 2, matching 2, one each in tags, numbers, decided, call and writes;
  - `for_rules::inferred`.
  - 11 of them are bodies of sealed step traits (`Parts::taken` 10, `Closing::closed` 1).
- **Field writes** outside `typed.rs` (the `writes` table): `brackets.rs:666` sets `made.logged`, and `forms.rs:2389` sets `made.frame`. The 21 reads are in 6 files.
- `Driver::check` hands the driver `&mut Typing` whole (`brackets.rs:688-691`). So a `pub` inherent maker would reach the checker with or without the chain.
- **`Admitted`.** Its one field is private to `admitted.rs:147-150`. Its makers `admit_block` (`:435`), `held_shape` (`:463`) and `admit_shape` (`:497`) are `pub(crate)`, so they can be called from all 10 files of `luminus_rules` (7,830 lines). They are called only from `ends.rs:787` and `:841`. `admit_block` does not type the block again. It trusts that its caller froze a block that a check wrote.

## 4. What others do

- **HOL Light, `fusion.ml` (read).** `module Hol : Hol_kernel` (`:94`) makes `thm = Sequent` (`:104`) abstract. The signature at `:12-88` exports about ten primitive rules and three definitional principles, all in one 680-line module. Rules outside it are derived: they only compose kernel rules.
  - Taken: the abstract type and every primitive rule sit inside one boundary.
- **Isabelle, `Pure/thm.ML` (read).** `signature THM` declares `type cterm` and `type thm` abstractly (`:15-17`). The datatypes are at `:266` and `:453`, inside `structure Thm`. The one sanctioned door is `add_oracle` (`:150`), and an oracle's use is recorded in the derivation.
  - Taken: `Typed` is already Isabelle's `cterm`, as `typed.rs:9` says.
  - Left: oracles. Luminus has no unchecked door.
- **Andromeda, `lib/nucleus` (read).**
  - The judgement types are abstract in `nucleus.mli:14-28`.
  - `'a rule_application = private RapDone | RapMore of boundary * (judgement -> …)` (`:143`) lets the outside feed premises one at a time while the nucleus checks each one. Luminus's steps (`InAttempt`, `GoesOn`, `Parts`) are this design.
  - Reading out goes one way only (`expose_*`, `:130-137`).
  - The nucleus is one dune library of 35 files and 4,883 lines. Every file inside sees the concrete types (`nucleus_types.mli`); the seal is the library's signature.
  - Taken: a trusted base of many files under one boundary is normal. It is luminus_typing's shape today.
- **Lean 4 (read).**
  - `Environment` has `private mk ::` (`Environment.lean:612-618`; the kernel's at `:213-218`).
  - Declarations enter through `addDeclCore`, which the C++ kernel checks again (`:868-878`). `addDeclWithoutChecking` (`:348`, `:859`) is the escape, behind `debug.skipKernelTC` (`AddDecl.lean:31`).
  - Left: checking again. It is the second pass `compiler/CLAUDE.md` forbids.
  - Taken: the escape is named, and one option opens it.
- **rustc `ErrorGuaranteed` (read).**
  - `rustc_span/src/lib.rs:2901` defines `pub struct ErrorGuaranteed(())`, so outside the crate it can be made only through `unchecked_error_guaranteed()`. That function is `pub` because another crate makes the value, and it carries `#[deprecated = "should only be used in DiagCtxtInner::emit_diagnostic"]`.
  - There are four `#[allow(deprecated)]` sites: `rustc_errors/src/lib.rs:857`, `:1198` and `:1310`, and `rustc_expand/src/proc_macro_server.rs:100`. The last is in another crate than the one the note names.
  - Taken: across crates, rustc's seal is a lint, and it has drifted from its own note.
- **The sealed-trait pattern (Rust practice, recalled and modelled).** A `pub trait T: private::Sealed` cannot be implemented outside its crate. The pattern stops implementing, not calling.

## 5. The design

### The three forms of seal, each modelled with `rustc`

Models are in `/tmp/luminus-design/close-seal/models/`. `run.sh` reproduces every verdict.

| | Who can forge | What an auditor reads |
|---|---|---|
| (a) one crate; fields private to the kernel module; maker `pub(crate)`, or `pub(in crate::rules)` if the rules are one subtree | any function of the crate (or the subtree). The checker cannot (E0624), and a literal outside `typed.rs` is refused (E0451) | the visibility of the maker (one line), `typed.rs`, and the callers of the maker: one query of the fact base, exact by the compiler's own resolution (28 today) |
| (b) several crates; maker takes a `Maker<'a>` that only the kernel makes and lends to the rule it runs | every crate whose manifest names the kernel. The writer mints any `Typed` (`b/writer.rs` builds). A `Maker` cannot be made (E0603) or kept past the call ("lifetime may not live long enough"). The checker is stopped only because it does not name the kernel: E0463 without the manifest line, and it builds with it | the 24 manifests; the facade's 622 re-exports; every exported trait's supertraits and `where` clauses; every `pub` method of a view a driver is lent. Only Cargo checks the first |
| (c) a sealed trait of rules; the maker answers only inside `Rule::apply` | any module of the kernel's crate (`c/kernel.rs`: `quote` joins, and it builds). No other crate can (E0277) | the impls of `Rule`, and every function a `Maker` is passed to |

`pub(in other_crate)` and `pub(in sibling)` are both E0742, "visibilities can only be restricted to ancestor modules". There is no friend crate.

**(b) adds nothing to a door.** Someone above the kernel has to implement `Rule` for the kernel to lend it a `Maker`, so whoever can name `Rule` can mint. That is a door trait again. LCF, Isabelle and Andromeda have no case where the witness leaves the kernel's boundary. Their outside rules are derived.

Luminus has no derived rules that make a `Typed`. Each of the 28 states the type of a new node from premises that only it reads; `projection` reads `field_type`, for example. The kernel cannot narrow `typed(node, type_, holding, make)` without deriving the type itself. **The rules that mint are the kernel, in LCF's sense, and they are spread over every concept.**

**(c) is (a) with a list added.** Sealing works per crate, so the set stays the crate. It would turn 28 functions into types to name a set the fact base already names exactly. Its right use is the one it has today: step traits (`GoesOn`, `Parts`, `Closing`, `SplitKind`, `Way`) that nobody outside the crate implements.

**Narrowing to a `rules/` subtree.** Rust allows a subtree, but only by a cut on "mints or not". Quote, termination and holds would sit outside `rules/`, while each concept folder holds both minters and non-minters. That is a cut by a property, against "cut by concept", and the code it would keep out is rule code too (`architecture.md`: typing is "every rule of a form"). Not taken.

### The chain's four conditions, under views

1. "No `pub` inherent maker." Views do not dissolve this condition. The driver is lent `Typing` itself, so a `pub` maker on that view leaks with no `Deref` (`views/`, `--cfg leak` builds). With the maker only on a rules view the driver is never lent, the call is E0599.
2. "No exported trait has a door as a supertrait." The doors go with `for_rules.rs`. This becomes: no exported holder trait (`Driver`, `HoldsWork`, `HoldsConverting`, `Attempt`) returns a rules view.
3. "No whole re-export of a crate that holds a door" stands as written.
4. "The checker names no rule crate but `luminus_rules`" stands as written.

In one crate with `pub(crate)` makers none of the four is needed: the compiler refuses all of it.

### Types and who makes what

- `Typed<C>`, `Made`, `Expected` and `CheckedWaits` get private fields in `kernel/typed.rs`. Reads go through accessors. The two writes become two methods there, and each can only add a restriction:
  - `walked_apart(self, Option<Logged>)` gives a record to a part that has none;
  - `holding_a_mark(self)` sets `frame` to true.
- The makers `typed`, `part_now`, `given_back`, `with_class` and `inferred` stay `pub(crate)`. "A rule" is any function of `luminus_typing`. The writer and `luminus_rules` make none.
- `Expected` is made only in `typed.rs`: `Typing::expected`, which `as_type` and `as_expected` reach after `is_sort`.
- `Admitted` is made only in `luminus_rules::admission`, which holds `check.rs`, `ends.rs` and `admitted.rs` (1,891 lines). Its makers become `pub(in crate::admission)`.

### Crates or folders: folders, in this order

The assignment (`concepts2.txt`) follows `designs/typing.md`'s table at item grain, with the writer left as a crate. The repo's `propose.py` cannot read a path with a space in it (`<impl layer::Typing<'s>>`), nor two items that share a path, so I ran a copy changed on two lines for that (`scripts/propose_items.py`, diff in its header). Result: `concepts2.md`.

| | As four crates | As four folders |
|---|---|---|
| Upward pairs | cut of 57 (exact) | 5. The other 52 are 35 module `use`s of the split `forms.rs` and 17 forwarders of `for_rules.rs`, which views delete |
| Impls the language refuses | 57 (35 `InAttempt`, 21 `Typing`, 1 `Binding`) | 0 |
| Items to become `pub` | 122, among them `typed`, `take`, `here`, `expected`, `given_back`, `with_class`, `filled`, the fields of `Typed` and `Made`, and `waiting::sealed::Sealed` | 0 |
| Seal of `Typed` | the manifest | the compiler |

The four folders, in order:

1. **`kernel/`**: `typed`, `layer`, `waiting`, `in_attempt`, `parts`, `holds`, `entries`, `owed`, `brackets`, `writes`, `memos`, `keys`, `asked`, `verdict`, `search`, `proposition`, `shape`, `quote`, `termination`. Also the small rules of `forms.rs` (`sort`, `mention`, `projection`) and `matching::bound_equations`.
2. **`cells/`**: `cells`, `cell_views`, `divided`, `tags`, `known`.
3. **`forms/`**: `binders`, `call`, `join`, `matching`, `equality`, `decided`, `declarations`, `main_type`, and the sequence and binding of `forms.rs`.
4. **`finished/`**: the driver of a finished term (`forms.rs:1844-1982`, `2028-3454`), `entries.rs:406-484` and `566-619`, and `writes.rs:430-448`.

The five upward pairs:

- `give_entry` → `read_where_it_stood` and `checked_given`, `shown` → `read_at`, and `written_back` → `written_read`. This is the knot that `typing.md` §4.1 cuts, with the stated need `ChecksTerms` from verify-typing §3.
- `quote::of_neutral` → `decided::decided_reads`. `decided_reads` moves to `kernel/`.

## 6. Before and after

**`typed.rs:370-375` and `:439`.**
```rust
// before
impl Expected { pub fn made(type_: Value, attempt: u32) -> Self { Self { type_, attempt } } }
pub(crate) fn expected(&self, type_: Value) -> Expected { Expected::made(type_, self.attempt_now()) }
// after: `made` is gone; the literal is legal only in this module
pub(crate) fn expected(&self, type_: Value) -> Expected { Expected { type_, attempt: self.attempt_now() } }
```

**`brackets.rs:653-669`, `part_ends`.**
```rust
// before
let walked = walked.map(|mut typed| { if let Some(inner) = typed.made.logged.take() { self.stands(inner); } typed });
let logged = self.apart_ends(apart);
walked.map(|mut typed| { typed.made.logged = logged; typed })
// after (typed.rs gains `carried_stands`, the generic form of `taken_up`, and `walked_apart`)
let walked = walked.map(|typed| self.carried_stands(typed));
let logged = self.apart_ends(apart);
walked.map(|typed| typed.walked_apart(logged))
// typed.rs
pub(crate) fn walked_apart(mut self, logged: Option<Logged>) -> Self {
    debug_assert!(self.made.logged.is_none(), "the record it carried stood first");
    self.made.logged = logged;
    self
}
```

**`forms.rs:2384-2390`, `variable`.**
```rust
// before
let mut typed = self.typed(node, type_, holding, |b| b.at(level.expect("…")).term());
typed.made.frame = self.holds_frame(type_)?;
// after: a part can be marked as holding a cell's mark, never unmarked
let typed = self.typed(node, type_, holding, |b| b.at(level.expect("…")).term());
Ok(if self.holds_frame(type_)? { typed.holding_a_mark() } else { typed })
```

**`admitted.rs:435`.** `pub(crate) fn admit_block` becomes `pub(in crate::admission) fn admit_block`, and likewise `held_shape` and `admit_shape`. The file moves to `admission/admitted.rs`.

## 7. What the compiler refuses after

No program changes verdict, and no text of `language/` is touched. The compiler then refuses code:

- a crate other than `luminus_typing` making an `Expected`. Today every crate that depends on `luminus_rules` can;
- a typing module other than `typed.rs` writing a field of `Typed` or `Made`, or making the literal. Field writes today: 3 files; a literal is legal in all 36;
- a module of `luminus_rules` outside `admission/` admitting a block. Today: 10 files.

`history.md`: none of the 177 fixes is a forgery, so none would have been refused. The nearest is `4abf4f81f`, a block admitted after the driver dropped a refusal. It came through the legitimate call at `ends.rs:787`, which the seal keeps. `d91b3e55d` and `06a339b17` fixed what `Made` records, not who makes it. The `Expected` hole has not been used: grep finds no caller.

## 8. Cost

None at run time from visibility. The 21 reads become accessors on `Typed<C>`. They are generic, so they are instantiated in the calling crate, which is the same crate. `hole`, `take` and `value` are unchanged. No `dyn`, allocation or `RefCell` is added. The folder move changes paths only. I did not measure this; §10 says how.

## 9. The moves in order

Each move builds and passes alone.

1. `Expected::made` becomes private. Fix the name in `luminus_typing/CLAUDE.md`. Run `luminus_typing` and `luminus_rules` tests.
2. Make the fields of `Typed`, `Made`, `Expected` and `CheckedWaits` private to `typed.rs`. Add the accessors for the 21 reads (6 files), plus `walked_apart`, `holding_a_mark` and `carried_stands`.
3. Create `luminus_rules/src/admission/` with `check.rs`, `ends.rs` and `admitted.rs`, and make the makers `pub(in crate::admission)`.
4. Create the folders of `luminus_typing`, one per commit: `cells/`, then `forms/`, then `finished/`, with `kernel/` as the rest. Split `forms.rs` by the ranges above, and move `decided_reads` and `bound_equations` into `kernel/`.
5. With the views of `designs/contexts.md`, the makers become `pub(crate)` methods of the `Typing` view. Nothing else changes.

## 10. What stays open

- **The instruction count of move 2.** Count instructions of `cargo test -p luminus_cli --test programs` with the project's counter, before and after. Within 0.1%: done. More than that: mark the accessors `#[inline]` and count again. Half a day.
- **The four upward calls of the finished driver.** They are settled by `typing.md` §4.1 and verify-typing §3, not here. Until then they are legal calls inside one crate, and the fact base reports them.

## 11. Claims

1. The fields of `Typed` and `Made` are `pub(crate)`: `typed.rs:107-163`.
2. `Expected::made` is `pub` at `typed.rs:373`, re-exported at `luminus_rules/src/lib.rs:141`, and called only at `typed.rs:440` (grep over `crates/`).
3. `hole` is `pub` (`writes.rs:293`), tests only the attempt (`asked_at`, `typed.rs:448`), and is called by the checker (`unify.rs:2372`).
4. 28 functions in 12 files call a maker of `Typed`. Query: `names` join `items` where the target is `typed`, `part_now`, `given_back`, `with_class` or `inferred` (facts at `eacc77d56`; `compiler/` is unchanged since).
5. Fields are written outside `typed.rs` only at `brackets.rs:666` and `forms.rs:2389` (`writes` table).
6. `Driver::check` lends `&mut Typing` (`brackets.rs:688-691`). A `pub` maker on the lent view reaches the checker without `Deref`: `models/views`, `--cfg leak` builds.
7. Rust has no visibility narrower than `pub` that reaches another crate: E0742 (`models/ancestor`).
8. Across crates, a crate that names the kernel mints with a token and the checker is stopped only by its manifest: `models/b` (writer builds; E0463 without the line, builds with it).
9. A sealed trait cannot be implemented in another crate (E0277), and any module of its own crate can implement it: `models/c`.
10. As four crates: a cut of 57, 57 refused impls and 122 items to become `pub`. As folders: 5 upward pairs (`concepts2.md`; `scripts/upward.py`).
11. rustc's cross-crate seal is a lint with four allowed sites, one in another crate: `rustc_span/src/lib.rs:2901-2909`, `rustc_expand/src/proc_macro_server.rs:100`.
12. `Admitted` is made in `admitted.rs:478`, `:523` and `:598`. Its makers are `pub(crate)` and called at `ends.rs:787` and `:841`.

**Read:** the files above, `fusion.ml`, `thm.ML`, `nucleus.mli`, `Environment.lean` and `AddDecl.lean`, rustc's `ErrorGuaranteed` and its callers. **Only recalled:** the sealed-trait pattern as a Rust idiom; `models/c` tests it.
