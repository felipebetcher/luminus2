# Holes in checkers built on evaluation, against the engine

Read from the code of elaboration-zoo (9626d6c: `03-holes`, `05-pruning`,
`06-first-class-poly`, `GluedEval.hs`), smalltt (ea99b0f), Agda (789fc68:
`Blockers.hs`, `Constraints.hs`, `MetaVars.hs`, `Conversion.hs`), Idris 2
(95c980f: `Core/Unify.idr`, `UnifyState.idr`, `Normalise/Eval.idr`,
`TTImp/Elab/Check.idr`) and Gundry–McBride (`adamgundry/type-inference`,
`PatternUnify`); the long version of Abel–Pientka (TLCA 2011) as text, with
Abel's errata and Gundry's thesis errata. Miller 1991 only recalled: its
PDFs are scans. Lean 4 and Rocq are in `lean-rocq.md`.

| Point | elaboration-zoo | smalltt | Agda | Idris 2 | Gundry–McBride, Abel–Pientka |
|---|---|---|---|---|---|
| A hole in a value | `VFlex m spine` | `VFlex`, and `VUnfold` once solved | `MetaV x elims` in a term | `NApp (NMeta …)` | a meta under a suspended substitution |
| A computation that meets one | stops, a neutral to force again | the same | reduction returns the stuck term and its `Blocker` (all of / any of) | stays neutral | stays |
| What wakes it | forcing again on each read; in `06` a set of checks per meta | forcing again | a scan of every sleeping constraint per assignment, O(sleeping) | polling every guess until nothing moves | a sweep of every entry per solution |
| Filled twice | cannot be: every consumer forces first; `06` compares a producer's result with the placeholder by unification | cannot be | after `instantiate`, a comparison; a blocked term returns a twin meta | through the definition | the solution is substituted away, a second constraint an equation |
| Pattern case | `invert` builds a map of the spine, O(n log n); `rename` checks scope and occurrence in one walk of the forced right side | the inverse is an array of the scope, O(Γ + n); the occurs check cached per solved meta, the earlier blocks frozen | occurs check, inversion, linearity; pruning where it fails | quote with a size bound, occurs check deferred | inversion with the occurs check by rigidity |
| Pruning | of renamings only, by a new meta | none | yes | none | yes; both errata correct the rule |
| Quote | forces at every node: the normal form, which may be exponential | glued values: quote of the folded form, O(its size) | | | |

Taken: a hole is a head of a value with a spine (`VFlex`); a solution is
computed whole and written once (smalltt, the zoo); a producer's result is
not written into the hole but compared with its solution where there is
one (the zoo's `unifyPlaceholder`, Agda's twin meta); pattern solving by a
map of the spine and one walk of the right side (the zoo, O(spine log
spine + right side), not smalltt's array of the scope, whose cost follows
the scope); pruning of renamings only (the zoo; the errata show the
general rule has been wrong in print); quote of the folded value, which
the store of values already keeps beside its unfolding (smalltt's glued
evaluation).

Not taken: a scan or a poll of what waits (Agda, Idris, Gundry–McBride):
the engine keeps the waiters of each question, so a hole answered wakes
what waits on it and nothing else. smalltt's 64-variable mask of a meta's
scope: a limit no rule may depend on.
