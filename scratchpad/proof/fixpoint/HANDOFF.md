# Contract revision 5: handoff

Branch `explore/engine-model-contract-5-wip`. Not tagged. It does not build
yet (below). The search passes on its model.

## Done

The model (`Engine.v`):
- No walk takes a fuel of the store. The language has `depth` and a law
  that a value's parts lie below it. Walks end on their own measure:
  - `holes_in` walks to `S (depth v)`; a value the measure does not bound
    faults with `Unmeasured`;
  - `settled_in` and the cycle search (`grown`, `reached_from`) take the
    values of the store, `universe`, as their measure;
  - `equate` goes as deep as `meeting_depth`, through `equated`, and
    `meet` at 0 hands its pair to the language's equation.
  `tell_fuel` is gone, and the equation's run is a relation (`runs_to`,
  `ends_at`). `equation_law` is restated over it, with an added clause:
  two values of one class do not refuse.
- `cycle_in` takes a cyclic side only where its class holds a hole.
- A decision is named by the side its hole is on (`decided_side`,
  `decision_in`, used by `decision_of` and `own_decision`).
- `told_in` reads the whole view (`view_join`) and reaches the views of
  the groups inside: a clash there is that group's conflict.
  `fact_tell_in` keeps one entry per fact, and the start keeps the first
  value of a fact given twice (`first_each`).
- `takes_tell` skips failed groups. A `Ret` whose top frame is a block's
  waits, whatever is below it.
- Names are points.
  - Every step of a task advances its name; `stays` is gone, for
    `goes_on`.
  - A trial is named under the mark 5, and a `Require`'s check runs at
    `0 :: P`.
  - A round's waiter comes back at its return point with the caller's
    continuation. A round's body runs at `0 :: group`.
- `well_formed` adds `root_held`, `rounds_standing`, `facts_apart`,
  `decisions_name_holes`, `decisions_agree`, `views_bounded` and
  `names_owned`. Under `names_owned`, no two holders own a name in common,
  which makes `wf` an invariant a step can keep.

The contract (`EngineStatements.v`, `fixpoint/Information.v`, `Ends.v`,
`Meeting.v`, `Assembly.v`):
- `alike` reads a failed group as the top.
- `covered` reads a decided equality with no hole by its closure.
- `covered_by_run` places a passed task by its name.
- `rises` asks cover only of the items it reads: no tasks, and nothing
  inside a group the larger state has failed.
- Restated: `covered_transitive`, as `covered_moves` without tasks;
  `ends_covered`, which now takes a running state; `wf_steps` and
  `wf_reached`, for running runs, with `laws`; `ends_grow` and
  `meeting_grows`, over what is covered; `meeting_joins`, through
  `equated`; and `start_kept_from_grows`, which now takes `wf_steps`.
- New statements: `left_by_its_step`, `names_are_points` and
  `wf_clash_free`, and a `wf_<part>` lemma for each new part.

The search (`search/holes.ml`):
- The language has `depth`.
- It counts ill-formed states per program.
- New programs: L1 (a tell 300 deep), and D9 to D9d (two decisions).
- Every program passes, 0 ill formed: 113 named and 200 drawn, and 600
  with `SEED=11`.

The tooling, cherry-picked from a subagent:
- `check.sh` rebuilds only what a change reaches, through `rocq makefile`.
- `lemmas.sh` lists the lemmas.
- `.githooks/pre-push` builds before a push of `scratchpad/proof`. The hook
  runs only once `main` has it.
- The README's Building, Helpers and Editing paragraphs.
- `fixpoint/lemmas/General.v`.

Proofs:
- Done here:
  - `wf_start` and `wf_items` are re-proved, and `well_formed_parts` is
    proved clause by clause (`WellFormed.v`).
  - `Foundations.v` has the cycle search's lemmas over groups, the new
    `meet` 0, `covered_with_tasks` and `holds_task_in`.
  - `through_keeps` and `same_class_same` moved there from
    `lemmas/Assembly.v`.
  - The mode lemmas now cover `equated` and `told_in`.
  - `grows_of_replace` now takes `covered_refl` and `wf_clash_free`.
    `grows_of_kept` asks that a step keep what is covered.
- Removed, to be re-proved against the new statements:
  - `sound_tell_holds` and `lemmas/TellAndRet.v` (C1);
  - the `grows_` of Ask, MakeHole, MakeDecided and Post, and the `rises_`
    of AtLeast, FinalValue and Bound with `rises_*_from_chains` (B).
- Removed because the revision resolves their findings:
  - `WellFormedCounterexamples.v` (now `names_owned`);
  - the falling layer and the failed round in
    `FoundationsCounterexamples.v` (now `facts_apart` and
    `rounds_standing`).

## Left, in order

1. Make it build: run `sh check.sh`, then
   `opam exec --switch=luminus-model -- make -k -f Makefile.proof`. That
   lists every file that fails. A file whose finding the revision resolves
   goes; a proof the revision breaks is removed and listed for its track.
2. Search checks of every layer-1 statement (the new process: no statement
   goes to a track until the search has failed to break it). An opus
   subagent was building them on branch `search-checks`, from `aef07566`
   (an earlier commit of this work). It ran in a worktree under
   `/Users/me/dev/luminus2/.claude/worktrees/`, and I don't know if it
   finished. Take its branch if it is there; otherwise build the checks
   again. Fix every statement they break before the tag.
3. `FINDINGS.md`: one file per entry, in `fixpoint/findings/`, so tracks
   in parallel don't collide. Remove the entries this revision resolves.
   Add causes 10 and on: limits, names as points, failed groups in
   `alike`, and what `rises` reads.
4. The README map: owners of the new statements (`left_by_its_step` and
   `names_are_points` to D; `wf_*` and `wf_clash_free` to the model's
   track). `ends_grow` is A's `ends_keep_covered`. `chains_nest` and
   `chains_rise` can be proved now that `wf` holds Root as its own parent.
5. Check every changed statement for a reachable counterexample, then tag
   `engine-model-contract-5`, and report per track what to re-prove.
6. Still to write: the orchestrator's request for a proposal of the proofs
   necessary before the Rust, per layer.

## Broken now

- `fixpoint/lemmas/Covering.v`, line 121 (D's). It reads a decision by
  `is_side`; `decision_of` now reads `decision_in`, by `decided_side`.
- `fixpoint/lemmas/TellAndRetCounterexamples.v`. It needs
  `fixpoint.lemmas.Foundations` for `same_class_same`. Its three
  counterexamples look resolved; confirm each, then remove it:
  - the block frame: `BlockOf _ :: _` now waits;
  - the falling layer: `facts_apart`;
  - the tell's limit: the walk by depth.
- Files after these in import order have not been built against the new
  model; `make -k` skips them. Expect more of the same kind in
  `Chains.v`, `Transitive.v`, `Runs.v`, `Classes.v`,
  `HeadsCounterexamples.v`, `AssemblyCounterexamples.v` and the verb
  files.
