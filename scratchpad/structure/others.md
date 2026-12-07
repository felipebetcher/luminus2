# How comparable checkers divide themselves, read from their sources

The outside view for the structural analysis of the compiler, at
`b01192aec`. For each system: the units its build enforces, the
boundary between what proposes and what decides, the state of unknowns,
values and the width of the layer of evaluation, what keeps the layering
honest, and what its authors regret. Then what the papers add. It
decides nothing.

Each claim is marked **READ** (with the path, under
`/Users/me/dev/luminus2/reference/repos/` unless a URL or a paper) or
**RECALLED** (from memory, not opened). Line counts are `wc -l` of the
sources, comments included. The clones are of late November 2026
(rustc of 6 December); `reference/fetch.sh` lists the paths each holds.
Counts of a pattern are text counts: they see a name, not a type.

## Bottom line

- Every system keeps the reading of an unsettled value right by
  convention, except Rocq. Rocq's tactic-level term `EConstr.t` is an
  abstract type, and its head is read only through
  `EConstr.kind sigma c`, which substitutes solved unknowns first. Rocq
  made that change in 8.7 because the convention had failed: the
  proposal says the old way cost "up to 30% of the total time of tactic
  evaluation" in up-front normalization and still left "very subtle
  heisenbugs" (CEP 10). This is our "wait read as no", with the remedy
  the conventions inventory proposes. Its escape, `EConstr.Unsafe`, is
  named on 211 lines in 56 files of Rocq today.
- A second remedy is in the literature and in no system read: an
  elaborator that never reads a type's head at all. Mazzoli and Abel
  elaborate every form to a fresh unknown plus a heterogeneous
  constraint, "without making any commitment on the shape" of the type.
  Gundry, McBride and McKinna give the criterion that decides which
  answers may be concluded while unknowns are open: a statement is
  *stable* if every gain of information preserves it.
- None of them divides its checker into as many enforced units as we do.
  Lean, Agda and Idris 2 are each one build unit, and their directories
  are not layers: 14 files of Lean's `Meta` import `Elab`; Agda carries
  53 `.hs-boot` cycle breakers. Rocq's checker is enforced libraries
  (kernel, library, engine, pretyping, then interp, proofs, tactics,
  vernac). rustc has 80 crates and says it would prefer fewer, more
  cohesive ones. GHC's authors found their layering violations "have not
  been introduced by design but accidentally", and that a wrong
  dependency between siblings "is more difficult to detect without
  proper tooling".
- Matita and Rocq share one conversion between kernel and elaborator;
  Lean does not. Matita's kernel takes the unknowns as an argument, and
  its authors argue that this widens nothing trusted: the extensions
  "become dead code when the type checker is called on ground terms".
  Rocq's kernel conversion takes an evar handler and pretyping calls it,
  with its own unifier (`evarconv`, 2,300 lines) above. That is our "one
  implementation of each rule". The price we pay is a trusted part far
  larger than theirs: our six layers of the rules are 84,500 lines;
  Lean's kernel is 8,100, Matita's 4,200, Rocq's 35,600.
- Three systems keep or rebuild an independent re-checker (Lean's
  lean4lean, Rocq's `rocqchk` and MetaCoq). lean4lean's author calls the
  loss of Lean 3's external checkers "a cautionary tale" and asks for "a
  process that structurally ensures that mistakes are either prevented
  or corrected"; Rocq lists 103 critical bugs since 8.0, about one a
  year. We have no second checker.
- What crosses from a decider to a proposer is opaque in Lean, Rocq,
  Andromeda and ours. It is open in Agda and Idris 2, which have no
  decider apart from the elaborator. Lean 4 opens its elaborator on
  purpose: "users can access all internal data structures used to
  implement Lean by merely importing the Lean package", the kernel
  guarding soundness alone.

## The systems

### Lean 4

| Question | Answer |
|---|---|
| Units | One Lake package of libraries (`Init`, `Std`, `Lean`, `Lake`, …) built from `src/lakefile.toml.in` (READ). The unit of import is the module (file); the graph is acyclic per module, with no rule about which directory may import which. The module system marks `module`, `public import`, `import all` and `private` (READ, `lean4/src/Lean/Meta/Basic.lean:6-18`). Sizes: `Lean/Meta` 115,000 lines, `Lean/Elab` 80,000, `Lean/Compiler` 27,000, top-level `Lean/*.lean` 22,000, C++ kernel `src/kernel` 8,100 (READ, counted). |
| Propose / decide | The kernel is C++ reached through five externs: `lean_add_decl`, `lean_add_decl_without_checking`, `lean_kernel_is_def_eq`, `lean_kernel_whnf`, `lean_kernel_check` (READ, `Lean/Environment.lean:336,347,3322,3334,3343`). What crosses is a `Declaration`, open data the elaborator builds freely; the kernel re-checks it whole. What the kernel answers is a `Kernel.Environment` whose constructor is private "to protect against modification that bypasses the kernel" (READ, `Environment.lean:213-218`). The elaborator cannot make a checked constant except through two escape hatches it ships: `addDeclWithoutChecking` and the option `debug.skipKernelTC` (READ, `Environment.lean:73-77,340-348`). The elaborator's own environment (`Lean.Environment`, line 612) wraps the kernel's to let declarations elaborate concurrently; the kernel's stays linear (READ, the note at `Environment.lean:33-75`). The kernel's `isDefEq` and `whnf` are used "mainly for debugging" (READ, `Environment.lean:3317`): the elaborator does not call the kernel's conversion. |
| Unknowns | One `MetavarContext` with open fields: declarations, and three assignment tables (`eAssignment`, `lAssignment`, `dAssignment`) (READ, `Lean/MetavarContext.lean:364-397`). Anyone in a monad with `MonadMCtx` may write it. `MVarId.assign` "does not check whether `mvarId` is already assigned, nor … whether a cycle is being introduced, or whether the expression has the right type" (READ, `MetavarContext.lean:563-569`); 264 call sites of `.assign`/`assignExprMVar` in 122 files (READ, counted). Postponed universe constraints are a second list in `Meta.State.postponed`; a defeq that cannot decide throws `isDefEqStuck` (READ, `Meta/Basic.lean:35,611-644,858`). A postponed elaboration is a third structure, the synthetic metavariables of `Elab/SyntheticMVars.lean` (READ, file present, 744 lines; not read whole). Reading a blocked value as settled is prevented by convention: `instantiateMVars`, `whnfR`/`whnfD`/`whnfI` (READ, `Meta/Basic.lean:2365-2373`, `MetavarContext.lean:657`) and `getStuckMVar?` (READ, `Meta/WHNF.lean:365`) are functions a reader must remember to call. |
| Values | No separate value type in the elaborator: `Expr` is an open inductive (READ, `Lean/Expr.lean:307`) read by every layer. The C++ `type_checker` class has 26 public declarations (READ, counted in `kernel/type_checker.h`). The elaborator's defeq is its own: `Meta/ExprDefEq.lean` 2,658 lines, `Meta/WHNF.lean` 1,201 (READ, counted). |
| Honesty | The import graph is acyclic by the build. Privacy by the module system, pierced by `import all` in 4 files of 1,076 (READ, e.g. `Meta/Basic.lean:18` "for accessing `Environment.synthCacheRaw?`"). An independent replay: `LeanChecker.lean` re-adds an exported environment through `Lean.Replay` (READ, `src/LeanChecker.lean`). Lean's `tests` folder was not fetched: no question here needs it. |
| Regrets | Lean 3: "users cannot modify many parts of the system without changing Lean 3 source code written in C++", and its metaprograms paid "virtual machine interpretation overhead"; Lean 4 is "a reimplementation of the Lean theorem prover in Lean itself" with a "relatively small trusted kernel" (READ, de Moura and Ullrich, "The Lean 4 Theorem Prover and Programming Language", CADE 2021, `https://lean-lang.org/papers/lean4.pdf`, pp. 2, 9). In the port "the external checkers" were lost, and "some soundness bugs crept in" (READ, Carneiro, "Lean4Lean", arXiv 2403.14064 v3, p. 1). lean4lean lists three kernel bugs found by formalization (READ, `lean4lean/bugs-found.md`) and states that Lean's library level operations and the C++ kernel's differ, with a pull request to align them (READ, `lean4lean/divergences.md`). |

### Agda

| Question | Answer |
|---|---|
| Units | One cabal `library` (READ, `agda/Agda.cabal:469`) of 433 exposed modules (READ, counted), plus executables. Everything in the checker is one unit. Sizes: `TypeChecking` 86,500 lines, `Syntax` 40,500, `Interaction` 19,000, `Utils` 15,500, `Compiler` 8,400, `Termination` 4,000; all of `src/full/Agda` 177,000 (READ, counted). 53 `.hs-boot` files (READ, counted over the whole tree): each breaks an import cycle between modules. |
| Propose / decide | No kernel. The elaborator's output is trusted. `CheckInternal` is "a bidirectional type checker for internal syntax" (READ, `TypeChecking/CheckInternal.hs` header) used inside the checker, not as a separate authority. Almost everything runs in `TCM`, which may read and write all state: 1,569 signatures name it (READ, counted). |
| Unknowns | Several structures in one record: `stPostOpenMetaStore`, `stPostSolvedMetaStore`, `stPostAwakeConstraints`, `stPostSleepingConstraints` (READ, `TypeChecking/Monad/Base.hs:323-338`), plus imported metas (line 294). Assignment is written in `MetaVars.hs` and called from 6 files (READ, `assignTerm`). A reduction that may block answers `Blocked' t a = Blocked {theBlocker, ignoreBlocking} \| NotBlocked {…}` (READ, `Syntax/Internal/Blockers.hs:178-181`). It is opt-in: `reduceB` has 119 uses, plain `reduce`, which returns no blocking status, 424; `ignoreBlocking` 130 uses in 20 files (READ, counted). A reader that drops the status says so in a comment: "`MetaV y yArgs <- ignoreBlocking nb -> -- envCompareBlocked check above.`" (READ, `TypeChecking/Conversion.hs:638`). Convention. "Pure conversion" is a flag in the environment set by `localTC` (READ, `Conversion/Pure.hs:22`), checked at run time, not a type. |
| Values | One open `data Term` (READ, `Syntax/Internal.hs:346`), no separate value type. Reduction runs in `ReduceM`, a reader of a read-only copy of the state (`ReduceEnv`: "Read only access to state (signature, metas...)") (READ, `Monad/Base.hs:6408-6446`): the one place a type restricts what a layer may do. `Conversion` exports everything (`module Agda.TypeChecking.Conversion`), 49 top-level signatures; `Reduce` 44 (READ, counted). |
| Honesty | Haskell module export lists and the cabal unit. No test of layering in the tree read. |
| Regrets | "On the long run, we might want to split the monolithic Monad.Base into smaller modules collected here." (READ, `TypeChecking/Monad/Base/README.txt`, dated 2014-03-22.) Today `Monad/Base.hs` is 7,610 lines and the folder beside it holds 315 (READ, counted). Agda Core, a core language for Agda written in Agda, plans to take termination and positivity as "certificates … from Agda's compiler" (READ, Liesnikov and Cockx, "Building a Correct-by-Construction Type Checker for a Dependently Typed Core Language", APLAS 2024, `https://jesper.sikanda.be/files/building-a-cbc-type-checker.pdf`, p. 18). |

### Rocq

| Question | Answer |
|---|---|
| Units | Dune libraries, each depending on the one before it (READ, the `dune` files): `kernel` (35,600 lines of `.ml`/`.mlg`; on `boot lib coqrun dynlink`), `library` (3,700; on `kernel`), `engine` (12,700; on `library`), `pretyping` (28,700; on `engine`), `interp` (13,400; on `pretyping gramlib`), `proofs` (2,800; on `pretyping`), `parsing` (2,500; on `interp`), `printing` (2,500; on `parsing proofs`), `tactics` (24,400; on `printing`), `vernac` (34,400; on `tactics parsing`); `plugins` 77,500; `clib` 14,700 and `lib` 6,000 beneath. All of these: 274,000 lines (READ, counted; `theories`, `test-suite` and `ide` not fetched, as they hold no checker). Libraries are `(wrapped false)`, so every module of a library is visible to its dependents unless hidden by an `.mli`. `checker` (3,800) depends on `boot` and `kernel` only (READ, `checker/dune`). |
| Propose / decide | The kernel's door is `Safe_typing`: `safe_environment` is abstract (READ, `kernel/safe_typing.mli:27`); 83 `val`s in that file (READ, counted). Pretyping builds kernel terms (`Constr.t`, open) and declaration entries; the kernel re-checks them. The kernel's `Environ.add_constant` is public and adds without checking to an `env` (READ, `kernel/environ.mli:181`), but not to the abstract `safe_environment`. The checker `rocqchk` re-reads compiled files against the kernel alone (READ, `checker/dune`). |
| Unknowns | One `evar_map` (`Evd`), threaded by value. The unsettled term is the abstract `type econstr` (READ, `engine/evd.mli:30`; `= constr` in `evd.ml:21`). `EConstr.kind : Evd.evar_map -> t -> …kind_of_term` "expands evars and normalizes universes on the fly" (READ, `engine/eConstr.mli:112-114`); about 836 lines read a term through it (READ, counted `EConstr.kind` and `kind sigma`). So a reader cannot see the head of a term without passing the map: enforced by the type. `to_constr` normalizes fully; `to_constr_opt` answers `None` where an unknown remains (READ, `eConstr.mli:119-128`). The escape is a module named `Unsafe` whose `to_constr` "does not care for defined evars" (READ, `eConstr.mli:516-557`): `Unsafe.to_constr` is written 146 times, and some `Unsafe` function 209 times, on 211 lines of 56 files, most in `pretyping` (`reductionops.ml`, `typing.ml`, `unification.ml`, `inductiveops.ml`, `vnorm.ml`) and `plugins` (READ, counted). Sorts and universe instances have the same views (`ESorts.kind`, `EInstance.kind`). |
| Values | The kernel's `Constr.t` is open; the tactic layer's `EConstr.t` is read through views. Kernel interface: 2,061 `val`s across the kernel's `.mli`s; conversion 12 and reduction 15 (READ, counted). Kernel conversion is generic over the unknowns: `?evars:CClosure.evar_handler` and a universe state (READ, `kernel/conversion.mli:17-34`). Pretyping's unifier `evarconv.ml` (2,300 lines) calls it as `Conversion.generic_conv pb ~l2r ~evars:evar_handler` before unifying (READ, `pretyping/evarconv.ml:774-786`). |
| Honesty | `.mli` signatures and the dune library graph. Stricter warnings on the kernel in the dev profile (READ, `kernel/dune` last stanza). |
| Regrets | The proposal behind `EConstr`: "Evar normalization is indeed a recurring cost in code from the wild, amounting up to 30% of the total time of tactic evaluation", and "even when trying to computing the ENF eagerly, some parts of the code fail to be insensitive, leading to very subtle heisenbugs". Its cons: "a lot of boilerplate in the transition phase" and duplicated code and data structures for plain and evar terms (READ, CEP 10, `https://github.com/coq/ceps/blob/master/text/010-econstr.md`). After it: "This normalization is critical for the soundness of tactics. Before EConstr, a lot of bugs were lurking in the code base, a few still are … We now pay an overhead when observing a term, but at the same time a lot of costly upfront normalizations were removed. … Do not use it because it is easier than stuffing evar-maps everywhere." (READ, `rocq/dev/doc/econstr.md`.) The kernel: 103 critical bugs listed since 8.0 (READ, counted in `rocq/dev/doc/critical-bugs.md`), "on average, one critical bug … every year" (READ, Sozeau et al., "Coq Coq Correct!", POPL 2020, p. 1). |

### Idris 2

| Question | Answer |
|---|---|
| Units | One package (`idris2api.ipkg`, READ). `Core` (27,300 lines) and `TTImp` (17,300) (READ, counted; `src/Idris`, `Parser`, `Compiler` not fetched). |
| Propose / decide | No kernel. The elaborator writes the global context. "There is a separate linearity check after elaboration" (READ, `idris2/docs/source/implementation/overview.rst:34`): the elaborator calls `linearCheck` on the finished term once holes are checked (READ, `TTImp/Elab.idr:157-171`), and on both sides of a clause (`ProcessDef.idr:747-751`). |
| Unknowns | Holes are global definitions (`Hole`, `Guess`, `BySearch`, `Delayed` constructors of `Def`) in the same context as real definitions (READ, `Core/Context/Context.idr:75-131`). The unification state `UState` holds several maps: `holes`, `guesses`, `currentHoles`, `delayedHoles`, `constraints`, `polyConstraints`, `dotConstraints`, `delayedElab` (READ, `Core/UnifyState.idr:80-108`). Postponement "works the same way as Agda as described in Ulf Norell's thesis" (READ, `overview.rst:25-27`). Who may write is carried by a type: a function touches it only with an auto-implicit `Ref UST UState` (262 signatures; 101 in `Core`, 161 in `TTImp`) (READ, counted). A meta head is the constructor `NMeta` of `NHead` (READ, `Core/Value.idr:115`); readers match it by convention. Terms are indexed by the names in scope (READ, `overview.rst:77`). |
| Values | `NF`, `NHead`, `Closure` are `public export` data (READ, `Core/Value.idr:94-121`): open. Exports: `Normalise.idr` 23, `Normalise/Eval.idr` 16, `Normalise/Quote.idr` 8, `Normalise/Convert.idr` 1, `Unify.idr` 23 (READ, counted). |
| Honesty | Idris visibility (`export` vs `public export`) and the `Ref` capabilities. `Core` was meant to restrict effects further: "I did originally plan to allow restricting this to some specific IO operations, but haven't yet"; `Ref` over a state monad because it "turned out to be about 2-3 times faster" (READ, `overview.rst:61-73`). |
| Regrets | Idris 1 "outgrew the requirements of its initial experimental implementation, and since significant re-engineering has been required, it was felt that it was time to re-implement it in Idris itself" (READ, Brady, "Idris 2: Quantitative Type Theory in Practice", ECOOP 2021, arXiv 2104.00480, p. 7). The paper says nothing of the division of the code. |

### rustc

| Question | Answer |
|---|---|
| Units | 80 crates in `compiler/` (79 `rustc_*` and the binary `rustc`), 890,000 lines (READ, counted in the clone). `rustc_middle` is 67,000 lines and 32 crates depend on it; `rustc_interface` depends on 45; `rustc_hir_typeck` 51,000; `rustc_trait_selection` 52,000; `rustc_infer` 13,600 (READ, counted from `Cargo.toml`). |
| Propose / decide | No kernel. Inference writes through `InferCtxt`; later passes read its results (RECALLED: `TypeckResults`). |
| Unknowns | `InferCtxtInner` is public but its fields are private: `type_variable_storage`, the const, int and float unification tables, region constraints, the projection cache, one `undo_log` (READ, `compiler/rustc_infer/src/infer/mod.rs:96-104`). The table of type variables is reached only by `fn type_variables` with no `pub` (line 211), and `instantiate` is `pub(crate)` (READ, `infer/type_variable.rs:197`): only `rustc_infer` writes a type variable. Other crates reach `opaque_types()` and `projection_cache()` through `infcx.inner.borrow_mut()` (READ, `rustc_hir_typeck/src/opaque_types.rs:50`, `rustc_trait_selection/src/traits/select/mod.rs:725`). Pending obligations are a second structure, the obligation forest (READ, `rustc-extracts`). Reading: `Ty::kind()` answers `ty::Infer(..)` to anyone; `structurally_resolve_type` resolves one level, selects pending obligations where useful, and otherwise reports E0282 and returns the error type (READ, `rustc_hir_typeck/src/fn_ctxt/_impl.rs`). It never waits. The guide: "It should generally be used whenever inspecting the kind of a type" (READ, `rustc-dev-guide/src/normalization.md:236-249`). |
| Values | `TyKind` is a public enum of `rustc_type_ir`, generic over an interner (READ, `rustc_type_ir/src/ty_kind.rs:157`); `Ty::kind` returns it (READ, `rustc_middle/src/ty/sty.rs:1136`). `.kind()` is called 2,928 times; `ty::Infer(` is matched 339 times in 21 crates; `structurally_resolve_type` is called 40 times, `shallow_resolve` 102 (READ, counted). |
| Honesty | `rustc_type_ir` (21,000 lines) depends on no crate above it: `rustc_abi`, `rustc_ast_ir`, `rustc_index`, macros, and, under a `nightly` feature, `rustc_data_structures`, `rustc_span` and others; `rustc_next_trait_solver` (12,900) on `rustc_type_ir`, `rustc_index`, macros and optional `rustc_data_structures` (READ, their `Cargo.toml`). The manifest enforces it. Internal lints confine the type IR: `USAGE_OF_TYPE_IR_INHERENT`, `USAGE_OF_TYPE_IR_TRAITS`, `DIRECT_USE_OF_RUSTC_TYPE_IR` (READ, `rustc_lint/src/internal.rs:362-388`), declared `Allow` and turned on for every compiler crate by bootstrap (`lint_flags.push("-Wrustc::internal")`, READ, `src/bootstrap/src/core/builder/cargo.rs:1380`), with warnings denied in CI (RECALLED). The allow-list is an attribute at the root of each crate let in: `#![allow(rustc::direct_use_of_rustc_type_ir)]` in `rustc_type_ir`, `rustc_infer`, `rustc_middle`, `rustc_next_trait_solver` (READ). `USAGE_OF_TY_TYKIND` polices only the path ("usage of `ty::TyKind` outside of the `ty::sty` module", READ, `internal.rs:201-204`), nothing about resolving first. tidy checks the external dependencies against a list "to provide a speed-bump to adding a new dependency" and no internal graph (READ, `src/tools/tidy/src/deps.rs:305-312`). |
| Regrets | On `rustc_middle`: "It is a really large crate, leading to long compile times. Some efforts have been made to move stuff out of it with varying success. … Ideally there would be fewer, more cohesive crates, with incremental and parallel compilation making sure compile times stay reasonable. However, incremental and parallel compilation haven't gotten good enough for that yet" (READ, `rustc-dev-guide/src/compiler-src.md`, clone of 2026-11-25). Compiler-team MCP #966 (February 2026) proposes letting crates downstream of `rustc_middle` define queries, so types "currently forced to be in `rustc_middle`" can move "to an appropriate location"; two concerns were raised, "complexity" and "fragmentation" ("all queries are declared in a single file … trivially easy to see a list of all queries") (READ, `https://github.com/rust-lang/compiler-team/issues/966`). The weekly agendas list it as blocked on those concerns through June 2026 (READ, through a web search of `hackmd.io/@rust-compiler-team`); the issue was closed in August 2026 with both concerns still listed. No later MCP on `rustc_middle` was found. |

### rust-analyzer

| Question | Answer |
|---|---|
| Units | 36 crates (READ, `crates/`). Largest: `ide-assists` 111,600 lines, `ide` 64,600, `hir-ty` 63,700, `hir-def` 47,300, `ide-completion` 42,300, `ide-db` 42,200, `hir-ide` 38,900, `rust-analyzer` 29,600, `syntax` 24,700, `hir` 19,500 (READ, counted). `hir-ide` ("The final bits of analysis; Display, extra diagnostics, and tests", READ, its `lib.rs`) is not in the architecture document. |
| Propose / decide | No kernel. `hir-ty` plays the part of our rules: inference (`infer/`, `infer.rs` 2,800 lines), lowering, method resolution, MIR, and `next_solver/`, which implements rustc's `Interner` (`next_solver/interner.rs`) so that rustc's own solver runs on rust-analyzer's data: `hir-ty` depends on `ra-ap-rustc_type_ir` and `ra-ap-rustc_next_trait_solver`, the crates.io releases of rustc's crates (READ, `crates/hir-ty/Cargo.toml`, `src/next_solver/`). The facade is `hir`: "While internal `hir-*` crates _compute_ things, `hir`, from the outside, looks like an inert data structure" (READ, `docs/book/src/contributing/architecture.md`). The manifests hold it for the `ide*` crates, which depend on `hir` and not on `hir-ty`; the top crate `rust-analyzer` depends on `hir-def` and `hir-ty` directly (READ, the manifests). |
| Unknowns | `InferenceTable` is `pub(crate)` and holds an `InferCtxt` (READ, `hir-ty/src/infer/unify.rs:147-150`). The same remedy as rustc, by convention: `structurally_resolve_type` called 54 times; `TyKind::Infer` matched 74 times (READ, counted). |
| Values | rustc's `TyKind` through the interner (READ, as above). |
| Honesty | Invariants in prose ("**Architecture Invariant:** `syntax` crate is completely independent from the rest of rust-analyzer") and "all code invariants are tested by `#[test]` tests" (READ, architecture.md). The tidy test checks manifests, a doc comment at the top of every file, paired marks, licences and trailing space, and no crate graph (READ, `xtask/src/tidy.rs:23-220`). |
| Regrets | A format stabilized before anyone decided to: "`rust-project.json` … was definitely stabilized implicitly" (READ, architecture.md). |

### GHC (no clone)

| Question | Answer |
|---|---|
| Regrets | Henry, Ericson and Young, "Modularizing GHC" (2022, `https://hsyl20.fr/home/files/papers/2022-ghc-modularity.pdf`, READ pp. 7-8, 30-32, 44-47, 52). Lines naming `DynFlags` in ghc-lib: 1,767 in 8.10, 802 in 9.2, against 2,039 for `Id` (Table 2). "`DynFlags` ended up being passed almost everywhere in ghc-lib without truly knowing which fields of the record were relevant to the called functions. This is very anti-modular." After a module hierarchy was introduced "the codebase was still left with a lot of layering violations"; "Most of these layering violations have not been introduced by design but accidentally." The remedy is a configuration record per component, built in the layer above ("the component itself is only aware of its own configuration"), and a road map of components "in dependency order". "A wrong dependency to a sibling component of the same layer … is more difficult to detect without proper tooling." Conclusion: "Types don't replace proper design or GHC would have been modular to begin with." The follow-up, "Stretching the Glasgow Haskell Compiler" (FUNARCH 2023), was read only by its abstract (see the last section). |

### Systems that do something the others do not

| System | What | Mark |
|---|---|---|
| Matita | Kernel (`ng_kernel`, 4,200 lines) and refiner (`ng_refiner`, 3,900) are separate libraries. The kernel's `whd` and `are_convertible` take the unknowns (`~metasenv`, `~subst`). The kernel's interface: 11 `val`s for reduction, 10 for the type checker. Untrusted helpers are a module named so, `nCicUntrusted`, inside the kernel's folder. | READ, `matita/matita/components/ng_kernel/nCicReduction.mli`, `nCicTypeChecker.mli`, `nCicUntrusted.mli`, `nCic.ml:35` |
| Andromeda | The nucleus (4,200 lines) makes every judgement type abstract: "The datatypes for judgements are abstract. Their deconstruction is controlled through the various inversion functions" (159 `val`s). Its internal modules are visible to clients (`(wrapped false)`, no `private_modules`); no client names them, except `Nucleus_types` (3 files) for the read-only `expose_*` views. Equality checking (1,400 lines) is outside the nucleus, "so that each reasoning step must be passed to the nucleus for validation. The overhead of such a policy is significant". Equality judgements carry the set of assumptions used to derive them ("`A ≡ B by α`"). | READ, `andromeda/lib/nucleus/nucleus.mli:10-16,130-134`, `lib/nucleus/dune`; Bauer and Petković Komel, "An extensible equality checking algorithm for dependent type theories", LMCS 2022, arXiv 2103.07397, §5 |
| cooltt | One `Core` library (8,600 lines) holds both the refiner (`Refiner`, `Tactic`, `RefineMonad`) and the semantics (`Semantics`, `Conversion`, `Quote`, `Domain`). No kernel split. | READ, `cooltt/src/core/` and `src/*/dune` |
| Narya | `core` (21,600 lines) is one library; `dim`, `modal`, `util` beneath; `parser` above. | READ, `narya/lib/*/dune` |
| smalltt | Unknowns are frozen at the end of each top-level definition: "A frozen unsolved meta cannot be solved." This is a scoping invariant ("All major systems use at least some meta freezing") and bounds the occurs check by the size of the active solutions. | READ, `smalltt/README.md`, "Meta freezing and approximate occurs checking" |

## Ours, in the same terms

- Units: 24 crates; the rules are six (`luminus_rules_block_in_work` 3,900,
  `luminus_rules_conversion` 28,900, `luminus_rules_use_count` 12,000, `luminus_rules_typing`
  28,000, `luminus_rules_writer` 3,900, `luminus_rules` 7,800: 84,500 lines),
  over `luminus_values` 12,600, `luminus_terms` 11,600, `luminus_universe_levels`
  2,500. The checker is six more (`checker_state` 7,700, `_report` 3,300,
  `_asking` 7,500, `_search` 15,300, `_tokens` 17,100, `luminus_checker`
  31,100) (counted from `compiler/crates/*/src`).
- Propose / decide: `Typed`, `Expected`, the steps and `Admitted` are made
  only by the rules; the checker writes no term (`compiler/architecture.md`,
  "Who runs the rules").
- Unknowns: open entries of the check, owed comparisons as rows of the
  check, steps that wait in `luminus_checker_state` (`unknowns.rs`).
- Values: `Value` is a public enum (`luminus_values/src/value.rs:121`).
  Files that name a variant `Value::X` by a text scan: 38 in the six
  checker crates, 23 in conversion, 9 in count, 7 in typing.
- Width: the facade `luminus_rules` re-exports 367 items and exports 31
  of its own; `luminus_checker` names 101 and 8 of them
  (`scratchpad/structure/facade.tsv`, measured by the compiler at
  `eacc77d56`). Beside it, the public methods of every layer reached
  through `Deref`.
- Honesty: the crate graph, private fields, traits not re-exported
  (`for_rules.rs`), and `luminus_cli/tests/structure.rs`.

## What several of them have that we lack

1. **A view that settles before it shows a head.** Rocq enforces it by an
   abstract type (`EConstr.kind sigma`); rustc and rust-analyzer
   (`structurally_resolve_type`), Lean (`instantiateMVars`, `whnfR`) and
   Agda (`reduceB`, `Blocked`) offer it as a function a reader must
   remember. We have neither the type nor one named function every reader
   is held to.
2. **An independent re-checker of the output.** Lean (`LeanChecker`,
   lean4lean), Rocq (`rocqchk`, depending on the kernel alone; MetaCoq,
   verified). lean4lean found real kernel bugs.
3. **A narrow door to the decider.** Lean's kernel: five externs. Matita:
   21 `val`s. Rocq's `safe_typing.mli`: 83. Andromeda's nucleus: 159. Ours
   is 398 items on the facade plus the public methods of six layers.
4. **A capability for the state of unknowns carried by a type.** Idris 2
   (`Ref UST UState`, 262 signatures) and rustc (the tables private to
   `rustc_infer`). We have it in part: the checker's layers are structs
   with private fields.

## What we have that none has, and whether it earns its cost

1. **The rules write every term and run during elaboration, with
   unknowns open, as the one check.** Lean and Rocq elaborate, then the
   kernel re-checks: two walks. Agda and Idris 2 trust the elaborator.
   Matita is nearest: its kernel's conversion takes the unknowns, but the
   refiner still writes terms and the kernel re-checks. Earns: Matita's
   authors argue that handling unknowns in the kernel adds nothing
   trusted, since it is "dead code when the type checker is called on
   ground terms"; the drift between two copies is real (lean4lean's level
   operations). Costs: the trusted part is 84,500 lines against Lean's
   8,100 and Matita's 4,200. Matita's authors give a second reason for a
   small kernel than trust: "the structure of the refiner essentially
   mimics that of the type-checker; hence, a simpler type-checker will
   likely result in a simpler … refiner" (Asperti et al., "A compact
   kernel for the calculus of inductive constructions", Sādhanā 2009,
   p. 3). Ours has no refiner to mimic it; the argument that remains is
   trust.
2. **The count of uses as a log replayed inside the rules.** Idris 2
   counts during elaboration and walks the finished term again
   (`linearCheck`). Earns by the same argument as 1: one walk, one text.
3. **Layers of the rules and of the checker as separate crates, kept by
   a structure test.** No one else layers inside the checker with
   enforced units. rustc splits for compile time and would prefer fewer
   crates; Agda wanted to split its monolith and did not in twelve years;
   GHC found its violations accidental and hard to see without tooling.
   Their experience says enforced units stop the cycles (Lean's `Meta` →
   `Elab`, Agda's 53 boot files are what happens without them), and
   nothing on whether six layers of the rules are the right number.
4. **Owed comparisons as rows only conversion can discharge.** Agda keeps
   its constraints in a state anyone in `TCM` may write; Lean's postponed
   universe constraints are a list in `Meta.State`. Ours is closer to
   rustc's single undo log over all tables, with a narrower writer.

## What none of them enforces, and all keep by convention

1. **Settling before reading a head.** All but Rocq. Agda writes the
   reason beside the read (`Conversion.hs:638`); rustc and Lean write it
   in the guide and the docstrings; rustc's lint on `TyKind` checks the
   path, not the resolution.
2. **Layers inside a build unit.** Lean's directories are not layers;
   Agda's modules form cycles broken by boot files; Rocq's `(wrapped
   false)` libraries expose every module; Andromeda's nucleus exposes its
   internals and no one uses them; rust-analyzer's top crate reaches past
   its own facade.
3. **Writing an unknown with a checked value.** Lean's `assign` checks
   nothing (122 files call it); Agda's `assignTerm`; Idris 2 updates a
   global definition. Only a capability (Idris 2's `Ref`, rustc's private
   table) limits who writes, never what.
4. **Escape hatches, named.** Lean: `addDeclWithoutChecking`,
   `debug.skipKernelTC`, `import all`. Rocq: `EConstr.Unsafe` (211
   lines). rustc: an `allow` at a crate's root. Each is kept small by
   review and a warning in its documentation.

## What the papers add

| Account | What it argues for | What it cost them | Technique we lack |
|---|---|---|---|
| CEP 10 (Pédrot) and `econstr.md` | An abstract term type for terms with unknowns, read through `kind sigma` | Boilerplate in the transition; duplicated code and data for plain and evar terms; an overhead on each observation | Parameterising kernel structures over the term type so both instances share them |
| Mazzoli and Abel, "Type checking through unification" (arXiv 1609.09709, 2016; pp. 1-3, 9-10, 17) | Elaboration that never inspects a possibly blocked type: each form becomes a fresh unknown and a heterogeneous constraint, in "a single traversal"; "we have clearly separated type checking from unification, allowing for greater modularity" | More constraints, "linear in the size of the input term"; run time dominated by unification and η-expansion | Heterogeneous constraints `Γ ⊢ t : A = u : B`, which make an answer well formed before the type's shape is known |
| Gundry, McBride and McKinna, "Type inference in context" (MSFP 2010; pp. 1-2, 5) | Unknowns as entries of one ordered context, each depending only on earlier ones ("well-founded contexts"); unification as "information increase" | Hindley-Milner only in the paper; dependent types left to later work | *Stable* statements: a statement may be concluded while unknowns are open exactly when every information increase preserves it. That is a criterion for which answers may be given before an unknown is solved |
| Asperti, Ricciotti, Sacerdoti Coen, Tassi, "A bi-directional refinement algorithm for CIC" (LMCS 2012; pp. 2, 24, 39) | A kernel that handles unknowns, so the refiner reuses its reduction; the extensions are dead on ground terms. "The kernel does not alter metavariables since no instantiation takes place during reduction, conversion or type checking." Type inference built on unification | — | — |
| Same authors, "A compact kernel for the calculus of inductive constructions" (Sādhanā 2009; pp. 1, 3, 7) | A 2,300-line kernel, rewritten from scratch; "although we allow the presence of metavariables in the kernel, no unification is running up in it (in particular, nothing in the kernel depends on heuristics)" | A rewrite: the first prototype was 70,000 lines, its complexity "due to a myriad of minor design choices not sufficiently meditated"; the rewrite found bugs in the old kernel | An explicit substitution on each unknown, with the identity and a shift as fast cases |
| Carneiro, "Lean4Lean" (arXiv 2403.14064 v3; pp. 1-2, 6) | Independent reimplementation as one of three ways to keep a kernel right (with testing and verification) | 20-50% slower than the C++ kernel | One term type, `Expr`, shared by the elaborator, the C++ kernel (through FFI) and the second checker |
| Sozeau et al., "Coq Coq Correct!" (POPL 2020; pp. 1-3, 20-21) | "From a trusted code base to a trusted theory base"; the universe graph's acyclicity check kept orthogonal to the rest | The extracted checker "about 1 order of magnitude slower than Coq's kernel"; no modules or template polymorphism | — |
| Liesnikov and Cockx, Agda Core (APLAS 2024; pp. 1-2, 10-11, 18) | A core checker that "produces evidence of well-typedness for each term it accepts"; well-scoped syntax | Untyped conversion, so no η or irrelevance yet | Termination and positivity taken as certificates from the compiler, checked by the core |
| Bauer and Petković Komel (LMCS 2022, §5) | Equality checking outside the nucleus, each step validated; the alternative, "placing equality checking into the trusted nucleus, as many proof assistants do" | "The overhead of such a policy is significant" | Judgements that carry the set of assumptions they used |
| Henry, Ericson, Young, "Modularizing GHC" (2022) | A configuration per component, built above it; layering kept by a module hierarchy and tooling | Years of work; violations "still not fixed at the time of writing" | A road map of the components to convert, in dependency order |
| de Moura and Ullrich, Lean 4 (CADE 2021) | An open elaborator over a small kernel | — | — |
| Kovács, `smalltt` README | Unknowns frozen per top-level definition, as Agda does | — | An occurs check bounded by the active solutions |

## Layerings to consider for ours

Options, each with its evidence. None is chosen here.

1. **A settled view of values (Rocq's `EConstr`).** Make the variants of
   `Value` private to `luminus_rules_conversion` and below; above, a value is read
   through one view that takes the check and answers a head or the unknown
   it waits on. For: Rocq made the move after the same class of bugs and
   reports many fixed; CEP 10 measured the alternative, eager
   normalization, at up to 30% of tactic time; 4 of the 8 fixes read in
   `conventions.md` were this defect. Against: Rocq's escape is on 211
   lines, most of them in pretyping itself; observing costs a lookup each
   time.
2. **Never read a head where an unknown may stand (Mazzoli and Abel),
   with stable answers as the rule (Gundry et al.).** The checker would
   answer a form whose type is open by an unknown and a constraint the
   rules own, never by reading the type's head; a reader above the rules
   could conclude only what is stable under every solution. For: it
   removes the reader rather than guarding it; the paper reports the
   elaborator "considerably simpler and shorter than Agda's". Against:
   more unknowns and constraints, linear in the input; no system read
   does it at scale (tog covers a subset of Agda).
3. **Fewer crates for the rules, layered by module privacy inside one.**
   For: rustc's guide prefers fewer, more cohesive crates; Rocq's kernel
   is one library of 35,600 lines with 71 signatures; the `for_rules.rs`
   traits exist only to cross crate lines. Against: every system without
   enforced units grew cycles (Lean, Agda), GHC found its violations
   accidental and invisible without tooling, and Rust's module privacy,
   unlike an OCaml `.mli`, does not stop a cycle between modules.
4. **A narrow door.** Cut what the facade and the `Deref` chain show a
   driver to a counted list, as Lean's five externs and Matita's 21
   `val`s. For: every system with a decider has a door an order of
   magnitude narrower than ours. Against: theirs are narrow because the
   kernel runs after elaboration; ours runs during it and must answer
   steps. Lean 4 opens its elaborator on purpose and guards soundness
   with the kernel alone.
5. **A small independent re-reader of frozen blocks** (lean4lean,
   `rocqchk`, MetaCoq, Agda Core), depending on `luminus_terms` alone. For:
   it found kernel bugs in Lean; lean4lean runs within 20-50% of the
   kernel it checks; Agda Core shows the shape for search: certificates
   checked, not searched again. Against: a second implementation of every
   rule, which the root `CLAUDE.md` forbids inside the compiler; it would
   be a checker of the output, not part of the compiler.
6. **One writer of the state of unknowns, private to its crate (rustc's
   `rustc_infer`), ordered as a context (Gundry et al.) and frozen per
   block (smalltt, Agda).** For: rustc writes a type variable from one
   crate only, under one undo log; an ordered context makes scope a
   structure rather than a check. Against: rustc still lets other crates
   reach two of its tables through a public `RefCell`.
7. **A lint in place of a list, as rustc's `DIRECT_USE_OF_RUSTC_TYPE_IR`.**
   Confining a crate or a type to named users, the allow-list being an
   attribute at each user's root. For: rustc does it for its type IR, and
   the allow is beside the code it excuses. Against: rustc writes its
   lints in its own compiler; for us that means Clippy's
   `disallowed_types`/`disallowed_methods` (RECALLED) or the structure
   test we have.

## What I could not read, and what I tried

- "Stretching the Glasgow Haskell Compiler" (Young, Henry, Ericson,
  FUNARCH 2023): only the abstract. Tried: a plain fetch of the ACM PDF
  (403), the same with browser headers (403), the page in a browser
  (stopped at the Cloudflare check), the IOG research page (no PDF link),
  Unpaywall and dblp (both point back to ACM), the FUNARCH 2023 page and
  the conference-publishing table of contents (no copy).
- "Correct and Complete Type Checking and Certified Erasure for Coq, in
  Coq" (JACM 2025): HAL refuses automated access (Anubis, also in a
  browser) and ACM refuses as above. Its POPL 2020 predecessor was read.
- Agda's issue tracker on the `TCM` monolith: not searched; the README in
  `Monad/Base` is the first-hand account used.
- That rustc's CI denies the warnings `-Wrustc::internal` raises, and
  that rustc reads inference results as `TypeckResults`, are RECALLED.
