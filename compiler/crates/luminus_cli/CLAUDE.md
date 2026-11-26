# The command

The program `luminus`, and the library it is made of.

- `sources`: the files of a run and the graph of its modules. The files
  the paths name are read, each is scanned for the paths it writes from a
  root, and the files those end in are read in turn, a wave at a time on
  every thread. It reports a path that reaches no file (LUS1002) and a
  clash of roots or of a file with a folder (LUS1013). The modules bare
  in every file are read before any other, and a root named as one of
  their `public` names is refused (LUS1013) before a path is followed
  through it (`luminus_elaborator::exported`). Every module of roles, a
  file under `std` that declares one, is loaded in every run, and a file
  that no module of roles reaches waits on each (`waits_on_roles`); the
  one declaration of each role is read from their syntax (`Sources::roles`).
  A run is a build
  where `Sources::build` names its root module, the file whose `main`
  the program runs.
- `order`: the order of the modules, by height and then by path, and the
  cycles among them, by strongly connected parts with a stack of its
  own.
- `check`: the check of the sources and its `Report`. It orders the work
  of a run: what the graph refuses (LUS1003, and each file not checked
  for the module it imports), then a queue of the modules whose imports
  are done, each file into its blocks, each block elaborated and shown
  to the kernel where it was elaborated, and a root module with no
  `main` (LUS6005). A file reached only through a root says an error only
  where a file of the paths rests on it (`reached_failures`). A stage of the compiler enters
  here. `check_syntax` reads the files and goes no further, and
  `check_within` takes the bounds of each check. A `Base` is modules
  checked once; a run over it takes each that is the same (its name,
  its text, and each path reaching the same module) and checks the
  rest. `dump_core` is a check that writes each file the paths name as
  the core holds it, through the elaborator's printer
  (`luminus_elaborator::dump_core`). Once every module is checked, the run reads the externals each
  kept, in the order it reports, and a symbol whose C type differs
  from its first declaration is LUS6006 (`symbols_agree`): a symbol is
  of the program, so no module's answer holds it.
- `record`: the record of a base checked by the elaborator's core: its
  blocks, each once and after those it imports, and the record of each
  block of each module (`luminus_names`, `record.rs`).
  `Base::new_recorded` writes it; `Base::from_record` takes each module
  from it where the run would elaborate it, so what follows is made by
  the code that follows an elaboration, and elaborates again beside its
  record a block it is asked to (`Again`). The net `core` keeps the
  record of the library, so the library is checked once for a compiler
  and a library.
- `arguments`: the command line, read by hand. A command is a variant of
  `Command` and a line of `USAGE`.
- `command`: `run`, from the arguments to what is written and the exit
  status: 0, 1 for an error in the files, 2 for a wrong use.
- `parallel`: `in_parallel`, the same work over many things on several
  threads, and `in_order`, the same where a thing waits on others: a
  queue of the things whose waits are over, the longest chain first,
  with a thread started only where a thing is ready and none waits. A
  walk that nests grows its own stack, so no thread is sized.

`tests/programs.rs` is the run of the programs of `tests/`
(`tests/CLAUDE.md`): `cargo test -p luminus_cli --test programs --
[net=NAME]... [FILTER]...`. It checks each program once and holds three
nets over that check: the marks, fixes and tunings of each program;
`tests/meetings/`, the test of meetings, each program rewritten so that
a part of it passes through one more feature, and answered as it was
(`tests/CLAUDE.md`, The test of meetings); and `tests/oracle/`, the
test of the kernel alone, every block admitted, written again with one
change that makes it wrong, must be refused (`tests/CLAUDE.md`, The
oracle). The work of the three is one queue over the threads.
`tests/runner/` is what they share: which programs there are, what one
is to a run, one check of it, the tunings each is checked again
under, and the base of the library for each set of limits, made once
a run, which every program is checked over: what every run loads of
`library/`, the modules bare in every file and the modules of roles.
`tests/elaboration/` is the net `core`, which runs alone: what the
elaborator's core says of each program against its marks, over the
library taken from its record in the cache every worktree shares
(`luminus_cache`), and `compiler/core.py` its runner.
`tests/measure/` is the net `measure`, which runs alone: the
elaborator's core measured against today's, the base of the library
once and each program over it (`Base::measure`).
`tests/structure.rs` holds the recursions that pass no guard, the
integer constants, and the places that decide a question
(`DECIDERS`), each with its reason. `check_with` checks with a
kernel the caller gives, which then reads what was admitted.
`tests/modules.rs` holds what no program shows of a run of
many modules: a chain and a ladder of thousands, a module of thousands
of names read by one, the order of a report, what a run takes from a
base, and the threads of the queue.
