# Unit 53: the order of work of a run

## Measured before

`compiler/check.sh`, warm build, on the Mac beside two other sessions:
112 s wall, 496 s of CPU, 2.1 GB at most. The run of `programs` alone:
45 s wall, 285 s of CPU, 650 MB. Each of the ~3,500 checks of a run
(programs, fixes, four tunings each, meetings, oracle) checks
`tests/std` again.

## What a module's check depends on

A file's check reads its text, its name (and so `knows`), the modules
its paths reach (the edges of `sources.rs`, the bare modules among them),
the limits, and the set of admitted blocks. Three things read more, and
are made to read only that:

- `Header::position`, the file's number in the run, ranks a definition
  for LUS2051 (`rule_stands`, `Rank`). It becomes the module's height
  and name: a height is a fact of what the module reaches, a name is
  unique in a run, so the order is the same in every run that holds the
  two modules, and it still puts a module after those it reaches.
- `Program::library_module` answers for `std.memory` and `std.bytes`
  wherever the run reached them, even from a file that reaches neither:
  today a wave hides one of the same height. It becomes the library
  modules the file reaches, directly or through a module it reaches
  (`Below`, in the `Header`). No program can hold a value of a type of
  `memory` without reaching it, and a string or a cell adds the edge
  already (`writes_cells`).
- `Program::any_rules` is true once any module of a lower height states
  a rule. It is a shortcut, but it changes the steps a check takes, and
  so an answer at the bound. It becomes whether a module the file
  reaches, directly or through another, states one (`Below`).

So a module is a function of (text, name, the modules its edges reach,
limits). Two runs whose file has the same text and name, and whose
edges reach the same `Arc<Module>`, check it the same: the key is
inductive, by identity of what is below, as a build system keys an
action by its inputs (Bazel, Shake; `cache.md`).

## The base: modules checked once and taken by later runs

- `luminus_cli::Base`: a run checked once and frozen, its modules each
  with its text, its edges (path and module reached), what its file
  reported, and the blocks the run admitted. `Base::new(sources,
  limits)` checks; `Base::none(limits)` is empty.
- A run over a base takes a file's module from it where the name, the
  text and each edge's module are the same (pointer equality); its
  diagnostics are moved to the file's number in this run. Otherwise the
  file is checked. A base that the kernel does not stand on is not
  read: it may save work, never change an answer.
- `luminus_kernel`: `Kernel::finish` freezes what a kernel and those
  beside it admitted (`AdmittedBlocks`, shared by `Arc`, no lock);
  `Kernel::over(&AdmittedBlocks, limits)` admits into a set of its own
  and reads that one beneath it. So the blocks of a program are dropped
  with its run, and `admitted()` is what this run admitted.
- The test runner keeps one base of `tests/std` for each set of limits
  it checks under, made on first use (`OnceLock`, so a thread that asks
  while it is made waits for it). A tuning is a different check, so
  `std` is checked once per tuning per run: five times, in place of
  ~3,500. The oracle mutates the blocks of the base once, as a program
  of their own.

## The queue of the modules whose imports are done

`check` today takes the modules a height at a time: a height waits for
its slowest module. In its place, a queue (cargo's `DependencyQueue`,
GHC's parallel upsweep): each file counts the files it waits on; a file
whose count reaches zero is ready, first taken where the longest chain
of files above it is longest (the critical path first, as cargo ranks
by dependents). Threads are started when more files are ready than
threads work, up to the threads of the machine, once per run: a chain
of modules starts none, and a ladder of two per height at most one.

The elaborator's `Program` becomes a value: its modules and the home of
each block are `PersistentMap`s, and a file is given the snapshot taken
when it became ready, which holds every module it reaches. What is
added after is not seen through it, so no lock is read while a block
is elaborated.

A panic in a check stops the queue, wakes every thread, and is the
panic of the caller, as `in_parallel` does.

## What the plan has to change

- **The queue of blocks is not built here, and not possible yet.** A
  block is given the names and the rules of every block before it in
  its file (`Names`: "whoever elaborates a block gives it the names of
  exactly the blocks before it"), so inside a file it waits on all of
  them, and across files it needs the modules its file reaches, whole.
  A queue of blocks gives nothing until a block waits on what it read,
  which is unit 54's records. The item moves to 54, or goes.
- The row "each module of `std` checked once per run" holds per set of
  limits: once for the run as written and once for each tuning, since
  a tuning is the check of `std` under other limits.
- Size: about 1,000 lines, not 3,000.

## Rows and their tests

- The suite runs with each module of `std` checked once per set of
  limits: `Report::taken`, the modules a run took from its base, and a
  test in `luminus_cli/tests/modules.rs` that a program over the base of
  `tests/std` takes every one and reports what a run with none reports.
- A chain of modules pays no start of threads per link: the chain of
  thousands in `modules.rs` stays, and a ladder of thousands of modules,
  two per height, checks in about the time of the chain.
- `check.sh` measured after, against the numbers above.
