# Benchmarks

Each program here is written in the language beside its C, which does the
same work and gives the same exit status. They are measured, not tested:
no runner reads this folder, so a change of the language is checked here
by building each program again.

- Build one from `compiler/`:
  `./target/debug/luminus build --root std=../library --root examples=../examples --root bench=../bench ../bench/NAME.lus -o target/probe/NAME`,
  and its C with `clang -O2 -ffp-contract=off -I../bench ../bench/NAME.c -o target/probe/NAME_c`.
  `data.lus` and `report.lus` are what the programs share, as `bench.h`
  is for C: the generator of the inputs, and the result printed as
  sixteen hex digits. The two builds of a program print the same lines.
  A program that declares `keep` links `../bench/kept.c` in both, after
  the file, so that the address it is given escapes where LLVM cannot
  see.
- The results are in `table.md`.
- The measure is the instructions retired, `/usr/bin/time -l`, which the
  machine's load does not move. A time is no measure.
- A program slower than its C is a finding: read the IR `--emit-ir`
  gives, optimized by `clang -O2 -S -emit-llvm`, beside clang's of the C.
