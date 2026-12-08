# Benchmarks

Each program here is written in the language beside its C, which does the
same work and gives the same exit status. They are measured, not tested:
no runner reads this folder, so a change of the language is checked here
by building each program again.

- Build one from `compiler/`:
  `./target/debug/luminus build --root std=../library --root examples=../examples ../bench/NAME.lus -o target/probe/NAME`,
  and its C with `clang -O2 -ffp-contract=off ../bench/NAME.c -o target/probe/NAME_c`.
- The measure is the instructions retired, `/usr/bin/time -l`, which the
  machine's load does not move. A time is no measure.
- A program slower than its C is a finding: read the IR `--emit-ir`
  gives, optimized by `clang -O2 -S -emit-llvm`, beside clang's of the C.
