# The catalogue written in the model

Each entry of the catalogue of what the real kernel and elaborator ask
of an engine (Board file `f_xy1mt8feku`) is checked against the model of
`scratchpad/proof/`: its smallest case is written as a program of the
model's verbs, and a theorem says what the program gives and leaves.
`./check.sh` builds every file in seconds; it copies the model's files it
imports into `build/` and builds them there. No theorem rests on an axiom
or on anything admitted (`Assumptions.v`).

A theorem says `run join rule s p r s1`. By `deterministic` (Model.v)
that is the only answer and the only state the program can end in.
Most are proved by computing: `computes` (Library.v) turns a run of the
evaluator of Bounds.v into a run of the model.

The catalogue checks that the criteria the model is built from leave out
nothing a real checker does. An entry has one of three outcomes:

1. **Written**: a program of the present verbs, with its theorem.
2. **Not sayable**: what the model lacks, and the least extension.
3. **Implementation**: about how a design is built, not what it does.

## Group 1: context that flows down a walk (`Context.v`)

| Entry | Outcome | Theorem |
|---|---|---|
| 1.1 position stamped on a part | 1 | `positions` |
| 1.2 modes that must not leak | 1 | `modes`, with `extent` (Model.v) and `record_is_minimal` (Reuse.v) |
| 1.3 innermost frame, one-shot token | 1 | `frames` |
| 1.4 run hooks with defaults | 1 | `languages` |
| 1.5 one rule text, two drivers | 1 | `languages` |
| 1.6 a capability one run lacks | 1 | `languages` |

## Group 2: remembering (`Remembering.v`)

| Entry | Outcome | Theorem |
|---|---|---|
| 2.1 memo valid while what it read is the same | 1 | `kept_while_read_same`, with `reuse_is_sound` |
| 2.2 memory switched off changes no answer | 1 | `reuse_is_sound` (Reuse.v): memory is not part of the state |
| 2.3 stuck until what it waits on changes | 1 | `stuck_until_told` |
| 2.4 kept only where its refinement is in force | 1 | `refinement_read` |
| 2.5 leaning on an outer cycle assumption | 1 | `cycles` |
| 2.6 forgotten when the position moves | 1 | `position_moves` |
| 2.7 made once per key, outliving an undo | 1 | `made_once` |
| 2.8 what a block read of others, by part | 1 | `reads_by_part` |
| 2.9 a walk's memo kept only where no guard was met | 1 | `modes`: a guard is a context in force |

## Group 3: improving in place (`Improving.v`)

| Entry | Outcome | Theorem |
|---|---|---|
| 3.1 a neutral opened by steps | 1 | `opened_by_steps` |
| 3.2 least so far, rising to final | 1 | `least_then_final` |
| 3.3 the strongest fact for a pair | 1 | `strongest_fact` |
| 3.4 a value defined at the end | 1 | `defined_at_the_end` |
