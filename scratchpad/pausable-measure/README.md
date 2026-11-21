# Whether the computations can always be coroutines

What a call of a computation costs where every computation is a
coroutine whose calls push frames on a byte stack. The runs are on the
programs net, 6 threads (`LUMINUS_THREADS=6`), with the checker's
measure (`LUMINUS_MEASURE`), which now counts the instructions and
cycles of each check per thread (`luminus_structures::thread_counts`).

## The calls among computations (`probe.py`, `graph.py`)

`probe.py` puts a probe in each of the 316 functions that take the work
of a computation; `--remove` takes them out. The probe
(`luminus_structures::probe`) counts calls by caller and callee and the
depth of each path, and moves with the work to a grown stack.
`graph.py` reads what it wrote: the strongly connected components, and
the fewest calls whose edges break every cycle (Eades, Lin and Smyth's
order, then each function moved to its best place). With those edges
(`LUMINUS_PROBE_STACKED`), a second run counts how many of them stand on
each path. `results/calls.txt` is the analysis; `results/calls.probe`
the counts.

## The bench (`bench/`)

A tree evaluator in five shapes: plain functions, and coroutines on a
frame stack where every call or only the calls that close a cycle push,
each driven by a trampoline or resumed at once by the caller.
`run.py TARGET` runs each in three profiles and solves what a pushed
call and a nested call cost over a plain one (`results/bench.txt`).

```text
cd bench && CARGO_TARGET_DIR=/tmp/bench cargo build --release
cargo build --profile dev; cargo build --profile unoptimized
python3 run.py /tmp/bench
```

## Evaluation as coroutines (`convert_evaluate.py`)

The 21 functions of `evaluate.rs` that take the work become coroutines
of a thread's frame stack (`luminus_checker/src/pausable.rs`), each
beside the plain function that drives it; the script reads evaluate.rs
as commit 701f8dd2 has it. A stop is still a result and
replay is unchanged, so every verdict and every count of the measure
must be as before; they are, in each form and profile (the lines of the
measure, sorted, compared whole). The forms:

- `convert_evaluate.py`: every call pushes; the callee runs at once in
  place, and is copied to its frame only where it yields (`IN_PLACE`);
- built with `LUMINUS_PAUSABLE_PUSH=1`: pushed first, then resumed at once;
- built with `LUMINUS_PAUSABLE_DRIVER=1`: every call yields to the driver;
- `convert_evaluate.py --nest results/evaluate-stacked-edges.txt`: only
  the calls `subgraph.py` finds must break a cycle push; the others nest.

`results/real-test-profile.txt` and
`results/real-release-and-unoptimized.txt` hold the totals.
