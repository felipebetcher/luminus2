# Tests

A test is a program in Luminus and what the compiler must say of it. There
are three kinds:

- the program is accepted;
- the program is refused, with a given code at a given line, written on
  that line as `//~ ERROR LUS2051`;
- the program runs and prints a given output.

No test reads the text of a message, so a message can be reworded and no
test changes.

Each `.lus` file under this folder is one test, in the folder of what it
is about, but for the two cases below. Its marks say its kind: with none,
the program is accepted and nothing is reported. A warning is marked `//~ WARNING LUS2053`, and a
line with several errors has a mark for each. The marks are exactly what
is reported, each with its line and its code: one more or one fewer fails
the test. Where the compiler gives a fix, the runner applies it and
checks again, and the test fails if the fix leaves its error or brings an
error that has no fix. So a fix is tested by the program whose error it
fixes, with nothing more written.

**When a program is added.** A program is written for what the language
says: a rule, a form, an error. Every program is checked once per
rewrite in the test of meetings, so one that guards nothing is paid on
every run. For a defect:

- fixed by making its wrong state one the compiler's types cannot
  write: no program. The type guards it, and a program would test what
  can no longer happen.
- fixed at a rule of the language, so that a program is now accepted or
  refused where it was not: the statements that show it go into the
  program of that rule's folder, as part of what that program says of
  the rule.
- fixed only where it appeared, because no change of the structure fit:
  a program, with a comment that names the shape of the defect. It goes
  when a later change makes that shape impossible to write.

A program under `syntax/` is about what the parser says of it: it is read
and not checked further, so it may mention names nothing defines. Every
other program is checked in full.

**A test of several files** is a folder that holds a `main.lus`. Every
`.lus` file under the folder is a file of that one test, with its own
marks. The folders in it are the roots of the run, each under its own
name: `app/shapes.lus` is the module `app.shapes`. The files that stand
in the folder itself, `main.lus` among them, are the paths the run
names: they are under no root, so nothing reaches them, and they are
where the warnings of the run are said. A file under a root that no
path reaches is not loaded, and a mark in it fails the test.

Where a test is about the roots themselves, its `main.lus` lists them,
one on a line, relative to the folder, and the run has exactly those:

```text
//~ ROOT outer=tree
//~ ROOT inner=tree/deep
//~ ROOT outer=other //~ ERROR LUS1013
```

An error of a root is marked on the line that lists it.

**The prelude.** Every test has the root `std` at `tests/std`, unless
its folder has a folder `std` of its own or lists its roots. So a
program writes `Equal`, `Unit` and the other names of the prelude bare
and declares none of them. `tests/std/prelude.lus` holds the
declarations of `library/prelude.lus` that the compiler reads today, as
they are written there; a phase that makes more of the library readable
adds here what its programs need. `tests/std/fixed_integers.lus` holds
those of `library/fixed_integers.lus` the same way, and its `public`
names are bare in every program too, below those of the prelude,
among them the externals behind the operators of the machine, with
their keys and what each owes. When the compiler reads the library
whole, the runner's root becomes `library/` and `tests/std` goes. No file under `tests/std` is
a test.

Run them all, one folder or one program, by a part of the path:

```text
cd compiler
cargo test -p luminus_cli --test programs
cargo test -p luminus_cli --test programs -- syntax/recovery
cargo test -p luminus_cli --test programs -- a_stray_brace
```

The compiler builds no program yet, so no test of the third kind exists.

Each program is checked again under each tuning of `Limits` at its
extremes (`luminus_cli/tests/runner`, `tunings`): a collection at every
turn, none at all, no shortcut taken (`Shortcuts`), and the smallest
stacks on a thread of that size. No answer depends on how a check runs,
so the report must be the same; where a run has a smaller bound, a
budget passed may stand for an answer. A memo or a shortcut added to the
kernel gets its switch in `Shortcuts`, and a knob added to `Tuning` does
not compile in `tunings` until it is run there.

## The oracle

The kernel alone must refuse what is wrong, whatever the elaborator
does. `luminus_cli/tests/oracle/` checks each program, takes every block
the kernel admitted, and writes it again with one change that makes it
wrong by construction: a value of a type nothing else has at any place,
a kind, a mark, a branch, an argument, a use of a value used once, a
fact the block states. Each mutant is shown to the kernel and must be
refused, with every shortcut and with none. Each operator says, in
`mutants.rs`, why what it writes cannot stand, read off the block alone;
a mutant the kernel admits is a defect of the kernel or of that
argument, and is read once.

```text
cd compiler
cargo test -p luminus_cli --test oracle
cargo test -p luminus_cli --test oracle -- usage/ operator=exchange
```

`refusals.rs` says, for every reason the kernel refuses for, the mutant
that reaches it, the one owed, or why no block can. A reason added to
`Wrong` or `FaultKind` does not compile there until it is said, and a
whole run fails where a reason said to be reached is reached by none.
A phase that adds a rule adds the operator that breaks it, or the
program that gives an operator a place to.

`luminus_cli/tests/structure.rs` holds what the code must keep: every
recursion of the compiler that passes no guard of depth, with its bound,
and every integer constant, said a bound or a tuning. A new one fails
there until it is listed with its reason.

## The test of meetings

A defect lives where two features meet, and a program is written for
one feature at a time. So every program here is also put through
rewrites of its source that keep its meaning, each of which makes a part
of it pass through one more feature: under a `match`, under a default
branch, behind a name, through a tuple, declared ahead, in another
module, and so on (`luminus_cli/tests/meetings/rewrites.rs` lists them,
each with the places it applies at and why). The compiler must say of
the rewritten program what it said of the program: the same codes on the
same top-level statements, each counted once, and the same definitions
left not checked. Lines are not compared, since a rewrite moves them. So
LUS7001, a fault of the compiler (LUS9003) or a panic that the program
itself did not give is a failure, and so is a valid program refused. A
statement the compiler refuses is not rewritten.

```text
cd compiler
cargo test -p luminus_cli --test meetings -- matching/ rewrite=tuple
cargo test -p luminus_cli --test meetings
cargo test -p luminus_cli --test meetings -- pairs
```

The first is for while you work: a part of a path and a part of the
name of a rewrite, a second or two. The second is every rewrite over
every program, about 1,300 checks in 7 seconds. The third adds each
rewrite applied to what another gave, on the three smallest programs
that have a place for both, 2,100 checks in 20 seconds: run it once
before a commit, with the suite. `pairs=all` takes every program for
every pair, 14,800 checks in a minute and a half, and is for when a
block of phases closes.

A failure is written with the fewest places of the rewrite that still
fail, as the statements that changed. Read it. It is one of two things:

- a defect of the compiler. Fix it at its cause, as a rule and not as a
  case for the program that showed it. The program and the rewrite that
  showed it stay in the suite and would show it again, so it needs no
  program of its own (When a program is added, below);
- a rewrite that does not keep the meaning there. Tighten what it asks
  of a place, and say why beside it.

`tests/meetings/` holds what the test keeps beside the programs:

- programs written for a meeting that no rewrite reaches, each a test as
  any other;
- `pairs.txt`, the table of which pairs of features stand together in a
  statement the compiler accepts: a row for each feature and a letter
  for each feature before it, `p` where a program as written has such a
  statement, `r` where only a program a rewrite gave has one, `.` where
  none has. The test computes the table at each whole run and fails
  where the file differs; `write-table` writes it. A `.` is a program
  to write;
- `waits.txt`, the failures that are known and owed, one on a line as
  `program rewrite statement code phase`: the code reported in that
  statement of that program under that rewrite, and the phase that fixes
  it. The rewrite is `-` where the program itself is marked with a code
  that is a fault of the compiler. A line that no longer fails is a
  failure, so the list holds only what is still wrong. It is no place
  for a defect to rest: a line is written only where the fix is the
  work of a phase to come, and that phase takes it out.

**What a phase that adds a feature owes.** The test says most of it
itself:

- a folder of `tests/` that no feature claims fails the test, which
  names the folder. Add the feature to `Feature`
  (`luminus_cli/tests/meetings/features.rs`): its name, how a statement
  shows it from the syntax, and the folders that are about it. A form
  the parser gains does not compile there until it is given a feature or
  said to be plain;
- the table then has a new row, and `pairs.txt` differs. Read the row:
  write a program for each `.` that a real program would write, the
  likeliest meetings first, and then `write-table`;
- where the feature can be put around any typed place, or made from a
  form that exists, write the rewrite: a variant of `Rewrite`, its
  places, and what it declares at the top of a file. Run it over the
  suite and read each failure once;
- take out of `waits.txt` the lines that name the phase, by fixing them.
