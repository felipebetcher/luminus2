# Tests

A test is a program in Luminus and what the compiler must say of it. There
are three kinds:

- the program is accepted;
- the program is refused, with a given code at a given line, written on
  that line as `//~ ERROR LUS2051`;
- the program runs and prints a given output.

No test reads the text of a message, so a message can be reworded and no
test changes. What a message names is its `data` (`language/errors.md`),
and a mark may name fields of it after the code, each with the text its
value writes, `\"` and `\\` for `"` and `\`:
`//~ ERROR LUS2001 expected="u32" found="u64"`. A field the mark does not
name is not compared.

Each `.lus` file under this folder is one test, in the folder of what it
is about, but for the two cases below. Its marks say its kind: with none,
the program is accepted and nothing is reported. A warning is marked `//~ WARNING LUS2053`, and a
line with several errors has a mark for each. The marks are exactly what
is reported, each with its line and its code: one more or one fewer fails
the test. Where the compiler gives a fix, the runner applies it and
checks again, and the test fails if the fix leaves its error or brings an
error that has no fix. So a fix is tested by the program whose error it
fixes, with nothing more written.

**When a program is added.** A program is for what the language says: a
rule, a form, an error. A defect the compiler's types now rule out, or
one a program and rewrite already in the suite would find again, needs
no program of its own. Each program is checked once per rewrite in the
test of meetings, so one that guards nothing is paid on every run.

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

**A build.** A program marked `//~ BUILD`, in its `main.lus` where it
has several files, is checked as the root module of a build: it defines
`main`, of one of its three types (`language/library.md`, `main`).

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
their keys and what each owes. `tests/std/memory.lus` holds the
`Part` of `library/memory.lus`, its functions, orders, laws and instances,
`Pointer`, `size` and `align`, the accesses, `Piece` and `Shell`, reads and writes,
`retype`, `outer`, the addresses inside an array (`at_offset`, `at_cell`, `index`), `Frozen`,
the moves by part, `Text` and what the checker writes for read-only data, which a program imports as `(Part) =
std.memory;`, and
`tests/std/rationals.lus` the `Rational` of `library/rationals.lus` the
same way, and `tests/std/floats.lus` is `library/floats.lus` whole, and
`tests/std/effects.lus` holds `Event`, `Effects` and `Exited` of
`library/effects.lus`, which the type of `main` names.
`tests/std/bytes.lus` holds `library/bytes.lus` as it is written there
but the moves over cells (`bytes_of` to `copy_bytes`, `freeze_bytes`),
and `array_of_plain_is_plain`, which the compiler does not read yet,
and `packing_keeps_bytes` and `every_address_is_aligned_for_unaligned`; its first line imports of `std.memory` only what it names.
`tests/std/invariant.lus` holds `library/invariant.lus` but `create`,
whose `NoMask` the compiler does not read yet, and
`tests/std/atomic.lus` holds `library/atomic.lus` but the laws of the
order of views and the two that pair what they read
(`pending_pair`, `released_pair`), whose proofs need a goal split on a
`match`. When the compiler reads the library
whole, the runner's root becomes `library/` and `tests/std` goes. No file under `tests/std` is
a test. `tests/std` is checked once a run for each set of limits a
program is checked under, and each program takes its modules from that
check (`luminus_cli::Base`); a program with a `std` of its own checks
its own.

**Entries.** A program writes the entries of each call, constructor,
tuple and pattern in the order of the declaration, named where the callee
runs (`language/syntax.md`, Application). A program written before that
rule is brought in line by its fixes, applied in rounds:
`python3 scratchpad/foundation/fix_entries.py PATH...` over programs or
folders, and `--std` for `tests/std`, after `cargo build -p luminus_cli`.
What it prints as `NOFIX`, the bare name of another binder, is written by
hand with the meaning it had.

Run them all, one folder or one program, by a part of the path:

```text
cd compiler
cargo test -p luminus_cli --test programs
cargo test -p luminus_cli --test programs -- syntax/recovery
cargo test -p luminus_cli --test programs -- net=programs a_stray_brace
```

One run holds three nets over the programs: their marks (this section),
the oracle and the test of meetings (below). Each program is checked
once as written, and that check serves the three; then the work of all
three is one queue over the threads, the costliest first. A run takes
the nets it names with `net=`, or else those its options are of, or
else all three (`luminus_cli/tests/programs.rs`).

The oracle and meetings make one check of each kind, on the smallest
place that has it: about a thirtieth of the mutants and a fortieth of
the checks of rewrites and pairs. What a kind is, and what one of each
can miss, is said below for each. So the three nets cost less than
twice the net of programs alone and run before every commit, and the
run that closes a phase makes every check. The smallest of a kind over
every program is also the smallest in a run that names its program, so
a failure is repeated by that name.

The compiler builds no program yet, so no test of the third kind exists.

Each program is checked again under each tuning of `Limits` at its
extremes (`luminus_cli/tests/runner`, `tunings`): a collection at every
turn, none at all, no shortcut taken (`Shortcuts`), and the smallest
stacks on a thread of that size. No answer depends on how a check runs,
so the report must be the same; where a run has a smaller bound, a
budget passed may stand for an answer. A memo or a shortcut added to the
kernel gets its switch in `Shortcuts`, and a knob added to `Tuning` does
not compile in `tunings` until it is run there. A collection at every
turn costs about seven times the check, so the run before a commit
takes it only on the programs of `computation/` and `loops/`, and
`tunings=all` on every program.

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
cargo test -p luminus_cli --test programs -- net=oracle
cargo test -p luminus_cli --test programs -- usage/ operator=exchange
cargo test -p luminus_cli --test programs -- net=oracle tunings=all
```

A mutant costs a check of its whole block, so a block of one large
member is most of the oracle: its work is put in the queue by runs of
mutants, not by program. Most mutants are one change written again at
every place of every block, so a run shows the kernel one mutant of each
kind, on the block of the fewest mutants that has it, and every change
to a whole member. The kind of a mutant is its operator, what it
writes, the form it changes, the form that is a term of and which term,
and whether it stands in a type and where code runs (`MutantKind`):
what decides which rule must refuse it. One of each kind can miss a
rule that is wrong only for some values of a kind (a type that is
known, a binder far out, a term shared with another place) or only in a
large block. `tunings=all` shows every mutant, each to a kernel with no
shortcut too, which costs about three times as much again and finds a
rule that is wrong only where a shortcut stands in for it.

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
cargo test -p luminus_cli --test programs -- matching/ rewrite=tuple
cargo test -p luminus_cli --test programs -- net=meetings
cargo test -p luminus_cli --test programs -- matching/ pairs
```

The first is for while you work: a part of a path and a part of the
name of a rewrite, a second or two. The second is every rewrite and
each rewrite applied to what another gave, one check of each kind, and
the suite runs it. The third adds the pairs to a run that names programs
or rewrites. A rewrite makes a part of a statement pass through one more
feature, so the kind of its check is that feature met with each feature
of a statement it writes in, the meetings the table is of; a pair of
rewrites is a kind of its own. Each kind is checked on the smallest
program that has it. One of each kind can miss a defect that needs the
rewrite and two features of the statement, or a pair and a feature, a
shape no feature tells (a type, a depth, which part of the statement),
or only a larger program. `pairs=all` takes every rewrite and every
pair on every program, and is for the run that closes a phase. Each
check of a rewrite is a piece of the work of the run.

A failure is written with the fewest places of the rewrite that still
fail, as the statements that changed. Read it. It is one of two things:

- a defect of the compiler. Fix it at its cause, as a rule and not as a
  case for the program that showed it;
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
  where the file differs; `write-table` writes it. A rewrite the run
  does not check is written and its statements counted all the same,
  so the table is that of every rewrite. A `.` is a program to write;
- `waits.txt`, the failures that are known and owed, one on a line as
  `program rewrite statement code phase`: the code reported in that
  statement of that program under that rewrite, and the phase that fixes
  it. The rewrite is `-` where the program itself is marked with a code
  that is a fault of the compiler. A line that no longer fails is a
  failure, so the list holds only what is still wrong, and every run
  checks each rewrite of a program a line names. It is no place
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

## The run that closes a phase

Before each commit `compiler/check.sh` runs the three nets over every
program (`CLAUDE.md`), each check of the oracle and of meetings once of
each kind. Every check, and what each net leaves out for its cost, run
when a phase closes, before its report, so the phase that broke it
finds it:

```text
cd compiler
cargo test -p luminus_cli --test programs -- tunings=all pairs=all
```

It adds a collection at every turn on every program, every mutant,
each shown to a kernel with no shortcut too, and every rewrite and every
pair of rewrites on every program that has a place for it.
