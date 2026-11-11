# The command

The program `luminus`, and the library it is made of.

- `sources`: the files of a run, read and parsed.
- `check`: the check of the sources and its `Report`. It orders the work
  of a run: each file into its blocks, each block elaborated and handed to
  the kernel, which admits on a thread of its own. A stage of the compiler
  enters here. `check_syntax` reads the files and goes no further.
- `arguments`: the command line, read by hand. A command is a variant of
  `Command` and a line of `USAGE`.
- `command`: `run`, from the arguments to what is written and the exit
  status: 0, 1 for an error in the files, 2 for a wrong use.
- `parallel`: `in_parallel`, the same work over many things on several
  threads, and `in_parallel_with_stack` for work that nests as deep as what
  it reads.

`tests/programs.rs` is the runner of the programs of `tests/`
(`tests/CLAUDE.md`): `cargo test -p luminus_cli --test programs --
[FILTER]...`. It is the one test of this crate.
