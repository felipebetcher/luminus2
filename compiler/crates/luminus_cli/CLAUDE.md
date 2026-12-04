# The command

The program `luminus`, and the library it is made of.

- `sources`: the files of a run and the graph of its modules. Each file
  is parsed into its syntax tree and held as a `ReducedFile`
  (`luminus_reduced`), whose statements the scan and the checker read;
  the tree itself is read here for its text and its syntax errors. The
  files the paths name are read, each is scanned for the paths it writes from a
  root, and the files those end in are read in turn, a wave at a time on
  every thread. It reports a path that reaches no file (LUS1002) and a
  clash of roots or of a file with a folder (LUS1013). The modules bare
  in every file are read before any other, and a root named as one of
  their `public` names is refused (LUS1013) before a path is followed
  through it (`luminus_names::exported`). Every module of roles, a
  file under `std` that declares one, is loaded in every run, and a file
  that no module of roles reaches waits on each (`waits_on_roles`); the
  one declaration of each role is read from their syntax (`Sources::roles`).
  The path `std.target` ends in the module the compiler writes for the
  target of the run (`target.rs`), and no `target.lus` under `std` is
  read. `Sources::written_at` is where a fix may write a file: a file a
  path names, held by the file system.
  A run is a build
  where `Sources::build` names its root module, the file whose `main`
  the program runs, and is checked on the threads its files were read
  on (`Sources::threads`): on one, its modules are checked in the order
  of the run, which a test that forces an order asks.
- `order`: the order of the modules, by height and then by path, and the
  cycles among them, by strongly connected parts with a stack of its
  own.
- `check`: the check of the sources and its `Report`. It orders the work
  of a run: what the graph refuses (LUS1003, and each file not checked
  for the module it imports), then a queue of the modules whose imports
  are done, each file into its blocks, each block checked_block and
  admitted where it was checked_block, and a root module with no `main`
  (LUS6005). A file reached only through a root says an error only
  where a file of the paths rests on it (`reached_failures`). A stage of the compiler enters
  here. A place a diagnostic holds is turned into its bytes in its file
  here, read from the origin of its statement (`bytes_of`).
  `check_syntax` reads the files and goes no further, and
  `check_within` takes the bounds of each check. A `Base` is modules
  checked once; a run over it takes each that is the same (its name,
  its text, and each path reaching the same module) and checks the
  rest, and the base keeps each of those no path of the run names,
  with the blocks its check admitted, for the runs after it. `dump_core` is a check that writes each file the paths name as
  the core holds it, through the checker's printer
  (`luminus_checker::dump_core`). Once every module is checked, the run reads the externals each
  kept, in the order it reports, and a symbol whose C type differs
  from its first declaration is LUS6006 (`symbols_agree`): a symbol is
  of the program, so no module's answer holds it.
- `arguments`: the command line, read by hand. A command is a variant of
  `Command` and a line of `USAGE`. `--target` names the target,
  this machine by default where it is one; `--fix` applies the fixes, in
  at most `--budget rounds=N` rounds.
- `command`: `run`, from the arguments to what is written and the exit
  status: 0, 1 for an error in the files, 2 for a wrong use.
- `fix`: `--fix`, the fixes of a run in rounds (`language/errors.md`,
  Fixes). `round` is one round over a check the caller gives, held
  against the check before it, and `fix` the rounds: the command checks
  each over a base of its first check, and the net of programs runs one
  round of the same. The texts are written once the rounds end.
- `target`: `Target`, the machines a run is for, the host, and the text
  of the module `std.target` of each.
- `parallel`: `in_parallel`, the same work over many things on several
  threads, and `in_order`, the same where a thing waits on others: a
  queue of the things whose waits are over, the longest chain first,
  with a thread started only where a thing is ready and none waits. Both
  draw on one budget of threads for the process, `LUMINUS_THREADS` or
  the cores, however they nest. A walk that nests grows its own stack,
  so no thread is sized.

`tests/programs.rs` is the run of the programs of `tests/`
(`tests/CLAUDE.md`): `cargo test -p luminus_cli --test programs --
[net=NAME]... [FILTER]...`. It checks each program once and holds two
nets over that check: the marks, fixes and tunings of each program; and
`tests/meetings/`, the test of meetings, each program rewritten so that
a part of it passes through one more feature, and answered as it was
(`tests/CLAUDE.md`, The test of meetings). The net of programs also
asks that each diagnostic names the one section of its rule. The work of
the two is one queue over the threads.
`tests/runner/` is what they share: which programs there are, what one
is to a run, one check of it, the tunings each is checked again
under, the base of the library for each set of limits, made once
a run, which every program is checked over: what every run loads of
`library/`, the modules bare in every file and the modules of roles,
and each other module of it once a program reached it; and what the
run cost (`Costs`).
`tests/structure.rs` holds the recursions that pass no guard, the
integer constants, and the places that decide a question
(`DECIDERS`), each with its reason. `check_with` checks with
admissions the caller gives (`Admissions`), which then read what was
admitted.
`tests/modules.rs` holds what no program shows of a run of
many modules: a chain and a ladder of thousands, a module of thousands
of names read by one, the order of a report, what a run takes from a
base, and the threads of the queue.
