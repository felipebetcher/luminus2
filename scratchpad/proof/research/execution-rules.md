# How comparable systems run waiting, attempts and choice

Notes of the round. What each system does where work cannot go on, where
a speculative branch may conclude, where a choice may fire, how reuse
meets cycles, and what a failure reports; with the reason its authors
give. `R` was read in the source this round, `C` is recalled and not
verified. What is taken from here goes to the top of `Design.v`.

## What a read and a write may be

- **LVars** (Kuper, Newton, FHPC 2013; Kuper, Turon, Krishnaswami,
  Newton, POPL 2014). R. A write is the join; reaching the top is an
  error. A read is a threshold read: it names a set of states pairwise
  incompatible (the join of any two is the top), unblocks once the state
  is at or above one, and returns that member, never the state. "Absence
  of information is transient, presence is forever." Freezing returns
  the exact value; a later write that would change it is an error, and
  that is the only source of nondeterminism. Determinism (FHPC Thm 1):
  two runs that can step no further end in the same configuration up to
  the names of locations. Quasi-determinism (POPL Thm 1): the same, or
  one of them is the error. Both rest on Independence (a step from store
  S is a step from S joined with any S'' that does not reach the top nor
  clash with new names) and on strong local quasi-confluence: a
  small-step argument. Not proved: termination alike in every run.
  https://users.soe.ucsc.edu/~lkuper/papers/lvars-fhpc13.pdf
  https://www.cl.cam.ac.uk/~nk480/lvish-popl.pdf
- **Propagators** (Radul's thesis; Revised Report). R. A cell merges
  (commutative, associative, idempotent) and alerts its neighbours only
  where the content changed. A propagator is run again whenever an input
  changes, in any order; it must be monotonic and its job idempotent. A
  contradiction carries the premises that caused it. Search (`amb`,
  truth maintenance) is not monotone and sits on top as a separate
  layer. No determinism theorem is given.
  https://dspace.mit.edu/handle/1721.1/49525
- **CALM** (Hellerstein, Alvaro, "Keeping CALM"). R. A program has a
  consistent coordination-free implementation iff it is monotonic. A
  conclusion from absence may not hold later; such a point must wait
  for a seal or be ordered. Stratified negation (C): negation is read
  only on a stratum that is finished. https://arxiv.org/pdf/1901.01930

## What a speculative branch may see, write and conclude

- **Concurrent constraint programming** (Saraswat, Rinard, POPL 1990).
  R. One store; tell adds, ask blocks until the store entails the
  constraint or its negation; both are stable: once answered, answered
  alike later. The determinate fragment gives one answer (POPL 1991, C).
  What breaks it (C): choice, and any ask that depends on absence.
  https://people.csail.mit.edu/rinard/paper/popl90.pdf
- **AKL** (restated by Haridi et al. and by Montelius and Ali; Janson's
  thesis not reachable). R. A guard has its own store; a constraint on
  an outside variable is conditional, seen only inside the guard. A
  guard is quiet where the stores above entail its constraints on
  outside variables, solved where it has no goals left. Committing needs
  solved and quiet. A box is stable where no determinate step is
  possible in it even if a satisfiable constraint on an outside variable
  is added; choice splits only in a stable state, the leftmost first,
  because splitting duplicates work.
  https://people.kth.se/~johanmon/papers/haridi.pdf
- **Oz computation spaces** (Schulte, Smolka, ILPS 1994; Schulte, PADL
  2000; Mehl, Scheidhauer, Schulte, RR-95-08). R. The parent's
  constraints flow into the child; the child's reach the parent only at
  merge. A space is entailed where it is not failed, has no task left
  and the parent entails its local constraints; a conditional waits for
  that or for failure. A space is blocked where nothing in it can
  reduce, stable where it stays blocked under any tell from above; a
  failed space is stable. A stable space that is neither failed nor
  solved is stuck, "usually a programming error", and is reported as a
  status. `choose` waits for stability. Failing a space discards every
  task in it and below it. A woken thread executes its wait instruction
  again. One exception: a disjunction may commit to its last alternative
  before it is stable.
  https://www.ps.uni-saarland.de/Publications/documents/MSS_RR-95-08.pdf
- **Constraint Handling Rules** (Duck et al., refined semantics). R. A
  tell wakes a subset of the store; a woken constraint is reactivated
  from its first occurrence, and a history keeps a propagation rule from
  firing twice on the same constraints. Confluence is decided by
  critical pairs for terminating programs.
  https://users.monash.edu.au/~mbanda/papers/refined.pdf
- **Software transactional memory** (Harris, Marlow, Peyton Jones,
  Herlihy, PPoPP 2005). R. `retry` abandons the transaction and runs it
  again from the start once a variable it read is written; the thread is
  parked on what it read, and the log, kept anyway, says what that is.
  A body must do nothing irrevocable, which the type `STM` holds.
  `orElse`: if the left retries its effects are discarded and the right
  runs; if both retry the whole waits on the union of what both read.
  Waiting for ever is not detected.

## The elaborators

All four run postponed work again; none resumes. R, from the sources.

- **Lean 4** (`Elab/SyntheticMVars.lean`, `Elab/Term/TermElabM.lean`,
  `Meta/SynthInstance.lean`, `Meta/Basic.lean`). A postponed elaborator
  keeps its syntax and saved context and is elaborated again
  (`resumePostponed`). A stuck instance problem records the unknowns it
  is stuck on and is retried only once one is assigned. The loop of
  `synthesizeSyntheticMVars`: resume while there is progress; resume
  without postponing; default instances, by priority then reverse
  creation order, one per round; resume, logging errors; tactics; report
  what is stuck. Instance search runs at a new depth of unknowns, so
  outer unknowns are read-only; needing to assign one is "stuck", a
  wait. `checkpointDefEq` restores the state where a comparison or its
  postponed universe constraints fail. The source admits that default
  instances try one class at a time without regard to the others, and
  that a joint search was judged too costly. The kernel sees a closed
  term (C).
- **Agda** (`TypeChecking/Constraints.hs`, `Syntax/Internal/Blockers.hs`,
  `TypeChecking/InstanceArguments.hs`). A constraint is kept with its
  blocker (on a meta, on all or any of several) and solved again from
  scratch when woken. Instance search: blocked while the target is
  unknown; commits where exactly one candidate fits; a candidate may not
  solve metas of the goal. Speculation rolls the whole state back.
  Defaults (sizes, levels) at the end of a declaration or mutual block.
  No separate kernel (C).
- **Idris 2** (`TTImp/Elab.idr`, `TTImp/Elab/Delayed.idr`,
  `Core/Unify.idr`). Fixed steps: check; solve constraints; retry the
  delayed elaborators, sorted by their reason, while there is progress;
  solve again; defaults; last chance, where any failure is thrown; check
  the holes. Alternatives of an overload each run from a saved state
  that is restored after.
- **Rocq** (`pretyping/pretyping.ml`, `evarconv.ml`, `engine/uState.ml`).
  Stuck conversion problems are kept and run again; classes, then
  heuristics, then a check of what is unsolved. Universe constraints go
  to the kernel as a set with the finished term, so the order they were
  made in does not matter (C for the kernel's side).

## The solvers of two compilers

- **GHC** (Notes in `GHC/Tc/Solver`, read; OutsideIn(X), C). A work list
  and an inert set. A new equality kicks out the inert constraints it
  can rewrite, which are processed again; nothing is stored per waiting
  constraint. A variable of an outer level may not be unified inside an
  implication that has a given equality between the two levels, since
  the solution might not be the most general; with no given equality it
  may. An implication is solved from the outer givens and its own
  wanteds; what is left is its residual. A unification at a level makes
  that level be solved again whole. Defaulting runs only at the top,
  after the solver is done, in a fixed order of four kinds, and the
  solver runs again after each; defaulting inside the solver was tried
  and failed. Errors are reported from the residual at the end, since
  only then are unification and defaulting done; errors of ambiguity are
  suppressed after a real one.
- **rustc** (`rustc_trait_selection/src/traits/fulfill.rs`,
  `rustc_type_ir/src/search_graph/mod.rs`, read). A pending obligation
  stores the inference variables it is stalled on and is selected again
  from scratch once one changes. In the new solver a goal's result goes
  to the global cache only where it depended on no goal still on the
  stack; otherwise it is provisional, kept with its heads and valid
  while their provisional results stand. A global entry is used only
  where running it now would meet neither a goal on the stack nor an
  applicable provisional entry: "the cycle ABA may have different final
  results from the cycle BAB depending on the cycle root". A cycle
  iterates from a result fixed by its kind until nothing changes. A
  result that met a limit depends on the depth it was found at.

## Run again or resume

- **Build Systems à la Carte** (Mokhov, Mitchell, Peyton Jones, ICFP
  2018). R. Restarting schedulers (Excel, Bazel) abort a task that
  fetches a key not ready and run it again; "not minimal": a task may do
  meaningful work and abort. Suspending schedulers (Shake, Nix) build
  the dependency and go on, by green threads or continuations. Early
  cutoff and reuse come from traces of what was read and do not depend
  on the scheduler.
- **Bazel Skyframe** (design doc; state machine guide). R. A function
  that lacks a value returns null and is "completely restarted instead
  of resuming where it left off"; "although this has quadratic
  complexity, functions written this way eventually complete". Fine
  where dependencies are learned after little work; where not, state is
  kept across restarts (`SkyKeyComputeState`), as an optimisation that
  may be evicted, so the function must be right under a plain restart.
  https://bazel.build/contribute/statemachine-guide
- **Shake, Buck2 DICE.** R. Shake suspends by continuations since 2014,
  for the memory of thread stacks; DICE awaits a shared future per
  dependency.
- **Salsa** (`src/cycle.rs`, the book). R. A query is executed again
  when invalidated; an equal result is backdated (early cutoff). A cycle
  panics unless the query gives an initial value and a function to
  iterate; a value computed in a cycle is provisional while it has
  heads; the function must be deterministic and monotone over an order
  of fixed height.
- **Tabling.** R for linear tabling (Zhou, Sato, Shen, TPLP 2008) and
  the SLG-WAM with delaying; Chen and Warren 1996 not read. Suspension
  (XSB) consumes each answer once and keeps frozen stacks: 21 to 109
  times more stack on four benchmarks. Re-evaluation in rounds keeps
  only the tables: 1.1 to 1.9 rounds on average, 6 at most, and
  quadratic against linear on one example until answers already
  recorded are used.
- **Coroutining in Prolog** (SWI, SICStus manuals). R. A goal frozen on
  a variable is called when it is bound; bindings are undone on
  backtracking and suspensions with them; goals left suspended are not
  detected, only listed on inspection. The order of woken goals is not
  documented.
