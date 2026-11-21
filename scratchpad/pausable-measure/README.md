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

## The reductions (`forms_*.py`, `tools/`)

`tools/form.sh ARGUMENTS` writes evaluate.rs from commit 701f8dd2
through `convert_evaluate.py ARGUMENTS`; `tools/net.sh NAME PROFILE
[VARIABLE=VALUE...]` builds the programs test with the variables set at
compile time, runs the net twice, and compares what each block was
said and the counts that no form may move with the first run of the
session; `tools/summary.py DIRECTORY` makes the table of
`results/reductions.txt`; `results/reductions-runs.tsv` holds every
run. The measure counts the instructions of every run after a
computation's first stop (`again_instructions`), each count a pair of
calls that costs 3502 instructions, which `summary.py` takes off.

- Replay's records off: built with `LUMINUS_NO_RECORDS=1`
  (`waiting.rs`, `RECORDS`); a stop takes the rule's step again from
  its start.
- Start form: `--forms forms_start.py`. A call runs as plain code
  until the first statement that awaits, and pushes a frame only from
  there; a tail await forwards the callee's start.
- Fewer levels: `--forms forms_merged.py` (coroutine form), and
  `forms_start.py forms_merged_start.py` (start form).
- Copy frames: then `forms_copy.py`. Lists go on the frame stack's
  value stack (`pausable::Values`); `begin_copy` proves every frame
  `Copy`. `forms_outlined.py` then makes and runs each coroutine in a
  frame of its own, so a plain part holds no coroutine's state.
- Waiting in place: then `forms_wait.py`, built with
  `LUMINUS_NO_RECORDS=1 LUMINUS_WAIT=1`. The rules of a computation that
  is evaluation alone (`features::evaluated`, `features::weak_head`,
  `head_answered`) drive their frames (`waiting::waited`); a kept
  value's answer read again that the rule has no reply to waits in
  place, its frames kept as bytes in the world's `Kept` until the reply.
  The checker as committed is this form. `features/mod.rs` and
  `waiting.rs` call the merged starts, so the forms before
  `forms_merged_start.py` build only without their `WAIT` branches.

## The comparison in start form

`convert.rs` is written by hand in start form, as the committed checker
has it: each comparison runs plain up to its first call that may wait.
What it reads under is a `Copy` value each frame holds (`Comparing`); the
needs it makes are a stack in the run (`Work::make`), which `waited`
carries across a pause. `Converting` is the plain entry the other modules
call. The conversion rule (`features/conversion.rs`) drives its frames
through `waited`, and a read of a one-value property or of a class waits
in place (`Reader::answered_start`). `tools/plain.sh` writes the plain
checker of the baseline, and `tools/plain.sh restore` puts HEAD back.
`results/convert.txt` holds the numbers.
