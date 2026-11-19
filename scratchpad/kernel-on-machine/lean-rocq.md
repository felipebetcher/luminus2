# Lean 4 and Rocq elaboration, against the engine's channels

Read from the Lean 4 and Rocq sources on master (2026-11-18); papers as
recalled where their PDFs could not be read (marked).

| Technique | How they do it | State and backtracking | Fit |
|---|---|---|---|
| Postponing (Lean synthetic metavariables, `SyntheticMVars.lean`) | an elaborator throws `postpone`; a pending list is re-run in passes: all, all with errors as "not yet", default instances, report errors, tactics, report stuck; restart after any success | whole state saved and restored, O(1) (persistent maps); progress found by polling (`isStuckTCUnchanged`); worst case O(P^2) passes | a rule waiting in place on the head it read: better than re-run and poll; the phases are stages |
| Metavariable context (`MetavarContext.lean`; Rocq `evd.ml`) | persistent hash maps: decls, assignments, delayed assignments; a depth discipline: only holes of the current depth are assigned | save and restore O(1); read O(log n) whatever the nesting | a rule fills only holes it made, reads the rest |
| Filling a hole twice | never a conflict: the second value is unified with the first (`synthesizeInstMVarCore`); Rocq never defines twice | | a hole's second producer reads its final value and asks definitional equality |
| Definitional unification (`ExprDefEq.lean`; Rocq `evarconv.ml`) | lazy delta by definition height, heuristics tried in a fixed order, first success wins | `checkpointDefEq` / `ise_try`: O(1) save and restore; a per-call cache cleared at each checkpoint; caching results that mention holes was tried and abandoned in Lean | an attempt per alternative; the cache is local to the rule; hole-free comparisons memoize well as questions |
| Higher-order pattern unification | Miller patterns, pruning by restriction, delayed assignments, approximations | Rocq wakes a postponed problem by scanning every pending one when an evar is defined: O(pending) | a rule waiting on its head hole: O(waiters of that hole) |
| Typeclass resolution (Lean tabled, `SynthInstance.lean`; Rocq `typeclasses eauto`) | Lean: generators and consumers, a table keyed by the goal with open holes abstracted, each node with its own metavariable context, answers abstracted as values; priorities, out-params; a result cache with hand-recorded dependencies and a self-check mode. Rocq: SLD with depth limit, modes, stuck goals retried after others | several states alive at once, resumed out of order | one rule with local state (its own forkable store); the query a question; the record of reads replaces the hand-recorded dependencies |
| A blocked alternative | if an earlier alternative needs an outer hole, the whole search answers "not yet" | | a wait inside an ordered choice blocks the whole choice |
| Coercions (`Coe.lean`; Rocq `coercion.ml`) | Lean: through type classes, postponed when the types are not known yet; Rocq: at once, one retry after type classes | | a rule waiting on both types' heads |
| Unification hints, canonical structures | indexed by head; tried when first-order unification fails; first success wins | as unification | a question tried in an attempt, inside the unifier's rule |
| Universe levels (Lean `LevelDefEq.lean`; Rocq `uState.ml`, `acyclicGraph.ml`) | Lean: levels as terms, constraints postponed, approximations at the end; Rocq: a graph with union-find and incremental cycle detection (Bender, Fineman, Gilbert, Tarjan), minimized at the end | persistent | the cleanest fit: facts that only grow, a cycle a conflict, minimization a final stage |
| Tactics in terms (`by`) | run at a late phase on the goal, may fill outer holes | | a rule run at a late stage, reading the goal's holes |

Cross-cutting: neither system has a trail; both keep the hole store
persistent, so a read costs O(log n) whatever the nesting of attempts.
