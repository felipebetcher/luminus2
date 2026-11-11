# The command

The program `luminus`, and the library it is made of.

- `sources`: the files of a run, read and parsed.
- `check`: the check of the sources and its `Report`. A stage of the
  compiler enters here.
- `arguments`: the command line, read by hand. A command is a variant of
  `Command` and a line of `USAGE`.
- `command`: `run`, from the arguments to what is written and the exit
  status: 0, 1 for an error in the files, 2 for a wrong use.
- `parallel`: `in_parallel`, the same work over many things on several
  threads.

`tests/programs.rs` is the runner of the programs of `tests/`
(`tests/CLAUDE.md`): `cargo test -p luminus_cli --test programs --
[FILTER]...`. It is the one test of this crate.
