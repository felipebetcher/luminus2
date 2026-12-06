# How comparable checkers divide themselves, read from their sources

The outside view for the structural analysis of the compiler, at
`5720a014a`. For each system: the units its build enforces, the
boundary between what proposes and what decides, the state of unknowns,
values and the width of the layer of evaluation, what keeps the layering
honest, and what its authors regret. It decides nothing.

Each claim is marked **READ** (with the path, under
`/Users/me/dev/luminus2/reference/repos/` unless a URL) or **RECALLED**
(from memory, not opened). Line counts are `wc -l` of the sources in the
clone, comments included. Several clones are sparse; a count over a
sparse clone is a lower bound and says so.

## Bottom line

- Every system keeps the reading of an unsettled value right by
  convention, except Rocq. Rocq's tactic-level term `EConstr.t` is an
  abstract type, and its head is read only through
  `EConstr.kind sigma c`, which substitutes solved unknowns first. Rocq
  made that change in 8.7 because the convention had failed: its own
  document says the change "fixed a lot of eisenbugs linked to lack of
  normalization everywhere". This is the same defect as our wait read as
  "no", and the same remedy the conventions inventory proposes (a
  `Value` whose variants no crate above conversion can name).
- None of them divides its checker into as many enforced units as we do.
  Lean, Agda and Idris 2 are each one build unit, layered by directory
  only, and the directories are not layers: 14 files of Lean's `Meta`
  import `Elab`, and Agda carries 46 `.hs-boot` cycle breakers in the
  part cloned. Rocq is the only one with enforced libraries in the
  checker (kernel, engine, pretyping, each a dune library). rustc has
  about 50 crates and says it would prefer fewer, more cohesive ones,
  split today only for compile time.
- Lean and Rocq keep a small kernel and a second, larger implementation
  of conversion in the elaborator. Matita alone shares one reduction and
  one conversion between its kernel and its refiner, the kernel taking
  the unknowns as an argument. That is our "one implementation of each
  rule". The price we pay for it is a trusted part ten times Lean's
  kernel: our six layers of the rules are 84,000 lines; Lean's kernel is
  8,100, Matita's 4,200, Rocq's 35,600.
- Two systems re-check their output with an independent checker (Lean's
  `LeanChecker` and lean4lean, Rocq's `rocqchk`). lean4lean lists three
  kernel bugs it found and documents level operations that differ
  between Lean's elaborator and its kernel: the drift two copies of a
  rule produce. We have neither the second copy nor its drift.
- What crosses from a decider to a proposer is opaque in Lean (the
  kernel environment's constructor is private), Rocq
  (`safe_environment`, `econstr`), Andromeda (every judgement type) and
  ours (`Typed`, `Admitted`). It is open in Agda and Idris 2, which have
  no decider apart from the elaborator.

## The systems

### Lean 4

| Question | Answer |
|---|---|
| Units | One Lake package of libraries (`Init`, `Std`, `Lean`, `Lake`, …) built from `src/lakefile.toml.in` (READ). The unit of import is the module (file); the graph is acyclic per module, with no rule about which directory may import which. The module system marks `module`, `public import`, `import all` and `private` (READ, `lean4/src/Lean/Meta/Basic.lean:6-18`). Sizes: `Lean/Meta` 115,000 lines, `Lean/Elab` 80,000, `Lean/Compiler` 27,000, top-level `Lean/*.lean` 22,000, C++ kernel `src/kernel` 8,100 (READ, counted). |
| Propose / decide | The kernel is C++ reached through five externs: `lean_add_decl`, `lean_add_decl_without_checking`, `lean_kernel_is_def_eq`, `lean_kernel_whnf`, `lean_kernel_check` (READ, `Lean/Environment.lean:336,347,3322,3334,3343`). What crosses is a `Declaration`, open data the elaborator builds freely; the kernel re-checks it whole. What the kernel answers is a `Kernel.Environment` whose constructor is private "to protect against modification that bypasses the kernel" (READ, `Environment.lean:213-218`). The elaborator cannot make a checked constant except through two escape hatches it ships: `addDeclWithoutChecking` and the option `debug.skipKernelTC` (READ, `Environment.lean:73-77,340-348`). The elaborator's own environment (`Lean.Environment`, line 612) wraps the kernel's to let declarations elaborate concurrently; the kernel's stays linear (READ, the note at `Environment.lean:33-75`). |
| Unknowns | One `MetavarContext` with open fields: declarations, and three assignment tables (`eAssignment`, `lAssignment`, `dAssignment`) (READ, `Lean/MetavarContext.lean:364-397`). Anyone in a monad with `MonadMCtx` may write it. `MVarId.assign` "does not check whether `mvarId` is already assigned, nor … whether a cycle is being introduced, or whether the expression has the right type" (READ, `MetavarContext.lean:563-569`); 264 call sites of `.assign`/`assignExprMVar` in 122 files (READ, a text count). Postponed universe constraints are a second list in `Meta.State.postponed`; a defeq that cannot decide throws `isDefEqStuck` (READ, `Meta/Basic.lean:35,611-644,858`). A postponed elaboration is a third structure, the synthetic metavariables of `Elab/SyntheticMVars.lean` (READ, file exists, 744 lines; not read whole). Reading a blocked value as settled is prevented by convention: `instantiateMVars`, `whnfR`/`whnfD`/`whnfI` (READ, `Meta/Basic.lean:2365-2373`, `MetavarContext.lean:657`) and `getStuckMVar?` (READ, `Meta/WHNF.lean:365`) are functions a reader must remember to call. |
| Values | No separate value type in the elaborator: `Expr` is an open inductive (READ, `Lean/Expr.lean:307`) read by every layer. The kernel's interface to Lean is the five externs above; the C++ `type_checker` class has 26 public declarations (READ, a count of `kernel/type_checker.h`). The elaborator's defeq is its own: `Meta/ExprDefEq.lean` 2,658 lines, `Meta/WHNF.lean` 1,201 (READ, counted). |
| Honesty | The import graph is acyclic by the build. Privacy by the module system, pierced by `import all` in 4 files of 1,076 (READ, e.g. `Meta/Basic.lean:18` "for accessing `Environment.synthCacheRaw?`"). No test of which directory imports which in the clone (READ, by absence in `src`; the `tests` folder is not cloned). An independent replay: `LeanChecker.lean` re-adds an exported environment through `Lean.Replay` (READ, `src/LeanChecker.lean`). |
| Regrets | Lean 3's elaborator was C++; Lean 4 rewrote it in Lean and kept the kernel in C++ (RECALLED). The recent split of `Kernel.Environment` from `Lean.Environment` was made so that elaboration could branch while the kernel stays linear (READ, the note cited). lean4lean, a second kernel in Lean, lists three kernel bugs found by formalization (READ, `lean4lean/bugs-found.md`) and states that Lean's library level operations and the C++ kernel's "differ", with a pull request to align them (READ, `lean4lean/divergences.md`). |

### Agda

| Question | Answer |
|---|---|
| Units | One cabal `library` (READ, `agda/Agda.cabal:469`) of 433 exposed modules (READ, counted in `exposed-modules`), plus executables. Everything in the checker is one unit. Sizes in the sparse clone: `TypeChecking` 87,000 lines, `Syntax` 15,000, `Termination` 4,000 (READ, counted; `Interaction`, `Compiler`, `Utils` are not cloned). 46 `.hs-boot` files in the part cloned (READ, counted): each breaks an import cycle between modules. |
| Propose / decide | No kernel. The elaborator's output is trusted. `CheckInternal` is "a bidirectional type checker for internal syntax" (READ, `TypeChecking/CheckInternal.hs` header) used inside the checker, not as a separate authority. Everything runs in `TCM`, which may read and write all state. |
| Unknowns | Several structures in one record: `stPostOpenMetaStore`, `stPostSolvedMetaStore`, `stPostAwakeConstraints`, `stPostSleepingConstraints` (READ, `TypeChecking/Monad/Base.hs:323-338`), plus imported metas (line 294). Assignment is written in `MetaVars.hs` and called from 6 files of the clone (READ, `assignTerm`). A reduction that may block answers `Blocked' t a = Blocked {theBlocker, ignoreBlocking} \| NotBlocked {…}` (READ, `Syntax/Internal/Blockers.hs:178-181`). It is opt-in: `reduceB` has 118 uses, plain `reduce`, which returns no blocking status, 399; `ignoreBlocking` 129 uses in 19 files (READ, text counts, sparse clone). A reader that drops the status says so in a comment: "`MetaV y yArgs <- ignoreBlocking nb -> -- envCompareBlocked check above.`" (READ, `TypeChecking/Conversion.hs:638`). Convention. "Pure conversion" is a flag in the environment set by `localTC` (READ, `Conversion/Pure.hs:22`), checked at run time, not a type. |
| Values | One open `data Term` (READ, `Syntax/Internal.hs:346`), no separate value type. Reduction runs in `ReduceM`, a reader of a read-only copy of the state (`ReduceEnv`: "Read only access to state (signature, metas...)") (READ, `Monad/Base.hs:6408-6446`): the one place a type restricts what a layer may do. `Conversion` exports everything (`module Agda.TypeChecking.Conversion`), 49 top-level signatures; `Reduce` 44 (READ, counted). |
| Honesty | Haskell module export lists and the cabal unit. No test of layering seen in the clone. |
| Regrets | "On the long run, we might want to split the monolithic Monad.Base into smaller modules collected here." (READ, `TypeChecking/Monad/Base/README.txt`, dated 2014-03-22.) Today `Monad/Base.hs` is 7,610 lines and the folder beside it holds 315 (READ, counted). The split was wanted twelve years ago and has not happened. |

### Rocq

| Question | Answer |
|---|---|
| Units | Dune libraries, linked in order `clib`, `lib`, `kernel`, `library`, `pretyping`, `interp`, `proofs`, `printing`, `parsing`, `tactics`, `toplevel` (READ, `rocq/dev/doc/rocq-src-description.txt`). Read in the clone: `kernel` (35,600 lines of `.ml`, 71 `.mli`) depends on `boot lib coqrun dynlink`; `engine` (12,700) on `library`; `pretyping` (28,700) on `engine` (READ, `kernel/dune`, `engine/dune`, `pretyping/dune`). `checker` (3,800) depends on `boot` and `kernel` only (READ, `checker/dune`). Libraries are `(wrapped false)`, so every module of a library is visible to its dependents unless hidden by an `.mli`. |
| Propose / decide | The kernel's door is `Safe_typing`: `safe_environment` is abstract (READ, `kernel/safe_typing.mli:27`); 83 `val`s in that file (READ, counted). Pretyping builds kernel terms (`Constr.t`, open) and declaration entries; the kernel re-checks them. The kernel's `Environ.add_constant` is public and adds without checking to an `env` (READ, `kernel/environ.mli:181`), but not to the abstract `safe_environment`. The checker `rocqchk` re-reads compiled files against the kernel alone (READ, `checker/dune`). |
| Unknowns | One `evar_map` (`Evd`), threaded by value. The unsettled term is the abstract `type econstr` (READ, `engine/evd.mli:30`; `= constr` in `evd.ml:21`). `EConstr.kind : Evd.evar_map -> t -> …kind_of_term` "expands evars and normalizes universes on the fly" (READ, `engine/eConstr.mli:112-114`). So a reader cannot see the head of a term without passing the map: enforced by the type. `to_constr` normalizes fully; `to_constr_opt` answers `None` where an unknown remains (READ, `eConstr.mli:119-128`). The escape is a module named `Unsafe` whose `to_constr` "does not care for defined evars" (READ, `eConstr.mli:516-557`); 74 uses in the sparse clone (READ, counted). Sorts and universe instances have the same views (`ESorts.kind`, `EInstance.kind`). |
| Values | The kernel's `Constr.t` is open; the tactic layer's `EConstr.t` is read through views. Kernel interface: 2,061 `val`s across the kernel's `.mli`s; conversion 12 and reduction 15 (READ, counted). Pretyping has its own unification (`evarconv`) beside the kernel's conversion (RECALLED; `pretyping` is in the clone but I did not open `evarconv.ml`). |
| Honesty | `.mli` signatures and the dune library graph. Stricter warnings on the kernel in the dev profile (READ, `kernel/dune` last stanza). |
| Regrets | The move to `EConstr`, 8.7, CEP #10: "This normalization is critical for the soundness of tactics. Before EConstr, a lot of bugs were lurking in the code base, a few still are … failure to respect the guidelines thereafter may result in nasal demons." The cost: "We now pay an overhead when observing a term, but at the same time a lot of costly upfront normalizations were removed." On the escape: "Do not use it because it is easier than stuffing evar-maps everywhere. You've been warned." (READ, `rocq/dev/doc/econstr.md`.) |

### Idris 2

| Question | Answer |
|---|---|
| Units | One package (`idris2api.ipkg`, READ). Directories `Core` (27,300 lines) and `TTImp` (17,300) in the clone (READ, counted; the clone holds `src/Core`, `src/TTImp` and `Algebra.idr` only). |
| Propose / decide | No kernel. The elaborator writes the global context. Linearity is checked again after elaboration: the elaborator calls `linearCheck` on the finished term once holes are checked (READ, `TTImp/Elab.idr:157-171`), and on both sides of a clause (`ProcessDef.idr:747-751`). |
| Unknowns | Holes are global definitions (`Hole`, `Guess`, `BySearch`, `Delayed` constructors of `Def`) in the same context as real definitions (READ, `Core/Context/Context.idr:75-131`). The unification state `UState` holds several maps: `holes`, `guesses`, `currentHoles`, `delayedHoles`, `constraints`, `polyConstraints`, `dotConstraints`, `delayedElab` (READ, `Core/UnifyState.idr:80-108`). Who may write is carried by a type: a function touches it only with an auto-implicit `Ref UST UState` (262 signatures; 101 in `Core`, 161 in `TTImp`) (READ, counted). A meta head is the constructor `NMeta` of `NHead` (READ, `Core/Value.idr:115`); readers match it by convention. |
| Values | `NF`, `NHead`, `Closure` are `public export` data (READ, `Core/Value.idr:94-121`): open. Exports: `Normalise.idr` 23, `Normalise/Eval.idr` 16, `Normalise/Quote.idr` 8, `Normalise/Convert.idr` 1, `Unify.idr` 23 (READ, counted `export`/`public export`). |
| Honesty | Idris visibility (`export` vs `public export`) and the `Ref` capabilities. |
| Regrets | None read. |

### rustc and rust-analyzer

| Question | Answer |
|---|---|
| Units | rustc: "around 50 interdependent crates" (READ, `rustc-dev-guide/src/compiler-src.md`). Most depend on `rustc_middle`, which "defines a lot of central data structures" and the query system (same file). rust-analyzer: crates `syntax`, `base-db`, `hir-def`, `hir-ty`, `hir`, `ide*`, `rust-analyzer` (READ, `rust-analyzer/docs/book/src/contributing/architecture.md`; the crates themselves are not cloned). |
| Propose / decide | rustc has no kernel. Inference (`rustc_hir_typeck`) writes through `InferCtxt`; the results are read as `TypeckResults` by later passes (RECALLED). rust-analyzer's boundary is the facade `hir`: "While internal `hir-*` crates _compute_ things, `hir`, from the outside, looks like an inert data structure" (READ, architecture.md). |
| Unknowns | The tables are private to the crate: `TypeVariableTable`, `TypeVariableStorage`, `TypeVariableValue`, `instantiate` are `pub(crate)` in `rustc_infer` (READ, `rustc-extracts/rustc_infer_src_infer_type_variable.rs:59-197`). One undo log covers every table: type, const, int, float and region variables, opaque types, the projection cache (READ, `rustc_infer_src_infer_snapshot_undo_log.rs:18-32`). Pending obligations are a second structure, the obligation forest (READ, file present in extracts). Reading: `Ty::kind()` may answer an inference variable to anyone; the remedy is a function, `structurally_resolve_type`, which resolves one level, selects pending obligations where useful, and reports E0282 and returns the error type where the variable is still unknown (READ online, `https://github.com/rust-lang/rust/blob/master/compiler/rustc_hir_typeck/src/fn_ctxt/_impl.rs`). It never waits. The guide: "It should generally be used whenever inspecting the kind of a type" (READ, `rustc-dev-guide/src/normalization.md:236-249`). Convention. |
| Values | `Ty<'tcx>` is interned and open; `TyKind` is a public enum (RECALLED). The type IR has been extracted into `rustc_type_ir`, generic over an interner, so the new trait solver is shared with rust-analyzer: rust-analyzer's tidy test exempts `crates/hir-ty/src/next_solver` as "ported from rustc" (READ online, tidy.rs below; the sharing itself RECALLED). |
| Honesty | rustc: internal lints confine the type IR: `USAGE_OF_TYPE_IR_INHERENT`, `USAGE_OF_TYPE_IR_TRAITS`, `DIRECT_USE_OF_RUSTC_TYPE_IR` flag its use outside the trait solver and named crates; `BAD_OPT_ACCESS` is the one `Deny` by default (READ online, `https://github.com/rust-lang/rust/blob/master/compiler/rustc_lint/src/internal.rs`; that the compiler crates turn the `Allow` ones on is RECALLED). rust-analyzer: invariants in prose ("**Architecture Invariant:** `syntax` crate is completely independent from the rest of rust-analyzer") and "all code invariants are tested by `#[test]` tests" (READ, architecture.md). Its tidy test checks Cargo manifests, doc comments at the top of every file, marks, licences and trailing space, and no crate graph (READ online, `https://github.com/rust-lang/rust-analyzer/blob/master/xtask/src/tidy.rs`). |
| Regrets | On `rustc_middle`: "It is a really large crate, leading to long compile times. Some efforts have been made to move stuff out of it with varying success. Another side-effect is that sometimes related functionality gets scattered across different crates." And: "Ideally there would be fewer, more cohesive crates, with incremental and parallel compilation making sure compile times stay reasonable. However, incremental and parallel compilation haven't gotten good enough for that yet, so breaking things into separate crates has been our solution so far." (READ, `rustc-dev-guide/src/compiler-src.md`.) The query system "has been retrofitted into the compiler" (READ, `overview.md`). rust-analyzer: a format stabilized before anyone decided to ("`rust-project.json` … was definitely stabilized implicitly") (READ, architecture.md). |

### GHC (no clone)

| Question | Answer |
|---|---|
| Regrets | Henry, Ericson and Young, "Modularizing GHC" (2022, `https://hsyl20.fr/home/files/papers/2022-ghc-modularity.pdf`), and "Stretching the Glasgow Haskell Compiler" (FUNARCH 2023, `https://dl.acm.org/doi/10.1145/3609025.3609476`): the command-line flags are "a 191 field record called DynFlags", which "had proliferated into the Cmm and the ASM layers"; the work refactors functions taking `DynFlags` and `HscEnv` "into functions that take narrower, component-specific inputs" (READ, the abstract and excerpts through a web search; the paper itself not opened). The cost they name: every module that takes the record depends on every type in it. |

### Systems that do something the others do not

| System | What | Mark |
|---|---|---|
| Matita | Kernel (`ng_kernel`, 4,200 lines; `ng_refiner`, 3,900) and refiner are separate libraries. The kernel's `whd` and `are_convertible` take the unknowns (`~metasenv`, `~subst`) as arguments: one reduction and one conversion serve both. The kernel's interface is narrow: 11 `val`s for reduction, 10 for the type checker. Untrusted helpers are a module named so, `nCicUntrusted`, inside the kernel's folder. | READ, `matita/matita/components/ng_kernel/nCicReduction.mli`, `nCicTypeChecker.mli`, `nCicUntrusted.mli`, `nCic.ml:35` (`Meta` is a term constructor) |
| Andromeda | The nucleus (4,200 lines) is a library whose signature makes every judgement type abstract: "The datatypes for judgements are abstract. Their deconstruction is controlled through the various inversion functions" (159 `val`s). Its internal modules are visible to clients (`(wrapped false)`, no `private_modules`), and no client names them, except `Nucleus_types` (3 files) for the read-only `expose_*` views. | READ, `andromeda/lib/nucleus/nucleus.mli:10-16,130-134`, `lib/nucleus/dune`, a scan of `lib/{runtime,equality,typing,parser}` |
| cooltt | One `Core` library (8,600 lines) holds both the refiner (`Refiner`, `Tactic`, `RefineMonad`) and the semantics (`Semantics`, `Conversion`, `Quote`, `Domain`). No kernel split. | READ, `cooltt/src/core/` listing and `src/*/dune` |
| Narya | `core` (21,600 lines) is one library; `dim`, `modal`, `util` beneath; `parser` above. | READ, `narya/lib/*/dune` |

## Ours, in the same terms

- Units: 24 crates; the rules are six (`luminus_work` 3,900,
  `luminus_conversion` 28,900, `luminus_count` 12,000, `luminus_typing`
  28,000, `luminus_writer` 3,900, `luminus_rules` 7,800: 84,500 lines),
  over `luminus_values` 12,600, `luminus_terms` 11,600, `luminus_levels`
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
  checker crates, 23 in conversion, 9 in count, 7 in typing (the scan
  also catches other types named `Value`).
- Width: `luminus_values` 327 `pub fn`; `luminus_conversion` 189;
  `luminus_rules` 53 `pub fn` and 100 `pub use` lines, plus the public
  methods of every layer reached through `Deref` (counted by text).
- Honesty: the crate graph, private fields, traits not re-exported
  (`for_rules.rs`), and `luminus_cli/tests/structure.rs`.

## What several of them have that we lack

1. **A view that settles before it shows a head.** Rocq enforces it by an
   abstract type (`EConstr.kind sigma`); rustc (`structurally_resolve_type`),
   Lean (`instantiateMVars`, `whnfR`) and Agda (`reduceB`, `Blocked`) offer
   it as a function a reader must remember. We have neither the type nor a
   single named function every reader is held to.
2. **An independent re-checker of the output.** Lean (`LeanChecker`,
   lean4lean) and Rocq (`rocqchk`, depending on the kernel alone). It found
   real kernel bugs (lean4lean, three).
3. **A narrow door to the decider.** Lean's kernel: five externs. Matita:
   21 `val`s. Rocq's `safe_typing.mli`: 83. Andromeda's nucleus: 159. Ours
   is the facade's 53 functions and 100 re-export lines plus every public
   method on six layers reachable by `Deref`: wider by an order of
   magnitude than Lean's or Matita's, near Andromeda's at best.
4. **A capability for the state of unknowns carried by a type.** Idris 2
   (`Ref UST UState`, 262 signatures) and rustc (`pub(crate)` tables in
   `rustc_infer`, written through `InferCtxt`). We have it in part: the
   checker's layers are structs with private fields.

## What we have that none has, and whether it earns its cost

1. **The rules write every term and run during elaboration, with
   unknowns open, as the one check.** Lean and Rocq elaborate, then the
   kernel re-checks: two walks, two conversions. Agda and Idris 2 trust the
   elaborator. Matita is nearest: the kernel's conversion takes the
   unknowns, but the refiner still writes terms and the kernel re-checks.
   Earns: the drift between two copies of a rule is real (lean4lean's
   level operations; Rocq's `evarconv` beside kernel conversion, RECALLED),
   and we avoid it and the second walk. Costs: the trusted part is 84,500
   lines, against Lean's 8,100 and Matita's 4,200. The argument "a small
   kernel anyone can audit" is given up; nothing in the sources says how
   the others would judge that trade.
2. **The count of uses as a log replayed inside the rules.** Idris 2
   counts during elaboration and then walks the finished term again
   (`linearCheck`). Earns by the same argument as 1: one walk, one text.
3. **Layers of the rules and of the checker as separate crates, kept by
   a structure test.** No one else layers inside the checker with
   enforced units. rustc says it splits only for compile time and would
   prefer fewer crates; Agda wanted to split its monolith and did not in
   twelve years. Their experience says enforced units do stop the cycles
   (Lean's `Meta` → `Elab`, Agda's 46 boot files are what happens
   without them), and says nothing on whether six layers of the rules
   are the right number.
4. **Owed comparisons as rows only conversion can discharge.** Agda
   keeps its constraints in a state anyone in `TCM` may write; Lean's
   postponed universe constraints are a list in `Meta.State`. Ours is
   closer to rustc's single undo log over all tables, with a narrower
   writer.

## What none of them enforces, and all keep by convention

1. **Settling before reading a head.** All but Rocq. Agda writes the
   reason beside the read (`Conversion.hs:638`); rustc and Lean write it in
   the guide and the docstrings.
2. **Layers inside a build unit.** Lean's directories are not layers
   (`Meta` imports `Elab` in 14 files); Agda's modules form cycles broken
   by boot files; Rocq's `(wrapped false)` libraries expose every module;
   Andromeda's nucleus exposes its internals and no one uses them.
3. **Writing an unknown with a checked value.** Lean's `assign` checks
   nothing (122 files call it); Agda's `assignTerm`; Idris 2 updates a
   global definition. Only the type of the capability (Idris 2, rustc's
   `pub(crate)`) limits who writes, never what.
4. **Escape hatches, named.** Lean: `addDeclWithoutChecking`,
   `debug.skipKernelTC`, `import all`. Rocq: `EConstr.Unsafe` (74 uses).
   Each is kept small by review and a warning in its documentation.

## Layerings to consider for ours

Options, each with its evidence. None is chosen here.

1. **A settled view of values (Rocq's `EConstr`).** Make the variants of
   `Value` private to `luminus_conversion` and below; above, a value is read
   through one view that takes the check and answers a head or the unknown
   it waits on. Evidence for: Rocq made the same move after the same class
   of bugs and reports it fixed many; 4 of the 8 fixes read in
   `conventions.md` were this defect. Evidence against: Rocq kept an
   `Unsafe` escape and it grew to 74 uses; observing costs a lookup each
   time (Rocq names that overhead).
2. **Fewer crates for the rules, layered by module privacy inside one.**
   Evidence for: rustc's guide prefers fewer, more cohesive crates; Rocq's
   kernel is one library of 35,600 lines with 71 signatures; the
   `for_rules.rs` traits exist only to cross crate lines. Evidence against:
   every system without enforced units grew cycles (Lean, Agda), and Rust's
   module privacy, unlike an OCaml `.mli`, does not stop a cycle between
   modules.
3. **A narrow door.** Cut what the facade and the `Deref` chain show a
   driver to a counted list, as Lean's five externs and Matita's 21 `val`s.
   Evidence for: every system with a decider has a door an order of
   magnitude narrower than ours. Evidence against: theirs are narrow
   because the kernel runs after elaboration; ours runs during it and must
   answer steps, so its door carries the steps.
4. **A small independent re-reader of frozen blocks** (lean4lean,
   `rocqchk`), depending on `luminus_terms` alone. Evidence for: it found
   kernel bugs in Lean; it is the only way the systems read get a small
   trusted base. Evidence against: it is a second implementation of every
   rule, which the root `CLAUDE.md` forbids for the compiler; it would have
   to be a checker of the output, not a part of the compiler.
5. **One writer of the state of unknowns, private to its crate (rustc's
   `rustc_infer`).** The tables `pub(crate)`, one undo log, writes only
   through methods. Evidence for: rustc does it and its undo log covers
   every table. We have the parts in `luminus_checker_state`; the option is
   to check that nothing above writes around them.
6. **A lint in place of a list, as rustc's `DIRECT_USE_OF_RUSTC_TYPE_IR`.**
   Confining a crate or a type to named users by a lint. Evidence for:
   rustc does it for its type IR. Evidence against: rustc writes its own
   lints in its own compiler; for us that means a Clippy configuration
   (`disallowed_types`, `disallowed_methods`, RECALLED) or the structure
   test we have.

## What I could not read

- rustc's sources: only the seven extracts in `rustc-extracts` and two
  files online (`_impl.rs`, `internal.rs`). How `TyKind` is matched across
  the compiler, the crate count today and `rustc_type_ir`'s sharing with
  rust-analyzer are RECALLED.
- rust-analyzer's crates: the clone holds only `docs/book/src/contributing`;
  `tidy.rs` was read online.
- Agda's `Interaction`, `Compiler`, `Utils`, `Interaction/Imports` and its
  tests; counts over Agda are of the cloned part.
- Rocq's `lib`, `library`, `interp`, `proofs`, `tactics`, `vernac`;
  `evarconv.ml` was not opened.
- Lean's `tests` folder; any first-hand account of Lean 3 to 4.
- The GHC papers themselves (abstracts and excerpts only).
- Agda's issue tracker on the `TCM` monolith; the README in `Monad/Base`
  is the only first-hand account read.
