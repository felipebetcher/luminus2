# The names

The names of a run, which both elaborators read and the driver fills
(`luminus_cli`): what each name of a file stands for, given by the blocks
before, the module a file is once checked, the modules of a run and the
paths that reach them, the table of instances, and the roles the compiler
reads (`roles.rs`), with the run's table of who declares each. Each is
complete before the block that reads it is elaborated, and is read by
lookups. Visibility is checked here and nowhere else.

What `luminus_elaborator` gives a block (`Elaborated`) is added to the
names of its file (`Names::add`), so the rules of computation in force,
the symbols of declared functions and the roles a block states are
held here too. Whether a lemma of a frozen block states a rule of
computation (LUS2051) is one loop, which whoever elaborates a block
runs (`rules.rs`).

The record of a block (`record.rs`) is its `Elaborated` written as
bytes, each block it names by a number its writer gives, and read back
in place of elaborating it, with the names and the modules an
elaboration of it is given; the rules its lemmas state are asked again
then, since a rule is derived from its block.
