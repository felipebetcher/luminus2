# What it costs to require the comparisons (measurement, not to merge)

Base `origin/explore/one-store` (5cb4b671) against this branch, checker
instructions from `LUMINUS_MEASURE`, release build, programs net, two runs
each, on one machine.

| | Run 1 | Run 2 |
|---|---|---|
| base | 220.16G | 220.30G |
| required | 235.80G | 235.82G |

Mean difference: +15.58G (+7.1%).

Engine counters, programs net (`requirements`, `requirements_waited` in
`Counts`):

- requirements made: 1,275,738;
- of them that stopped to wait at least once: 59,324 (4.7%);
- so 1,216,414 (95.3%) ran from their start to their answer without a wait.

The difference over the requirements is about 12.2k instructions each; it
holds the task, its frames, its recording and its rule's own entry, and
what the comparison did before as a call inside its asker.

Other counts, base to required: rules run 5.29M to 6.24M, taken from
memory 2.09M to 2.44M, steps 25.4M to 31.4M, computations 22.34M to
22.43M.

Verdicts: programs net and meetings net unchanged. Oracle net: no block
changes between admitted and refused; 8,404 of the 35,322 mutants refused
by both are now refused by the kernel and stopped by the checker with
`Reason(Conflicted)`, no fault. Mismatch 4,206 + 229 + 42 + 28 and more,
Mark 3,108 + 83, KnownShape 450, `MarkDoesNotFit` 103, MissingBranch 40,
FieldCount 40.
