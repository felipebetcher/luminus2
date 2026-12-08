# Tests

A test is a program in Luminus and what the compiler must say of it:

- accepted: no mark, and nothing is reported;
- refused: a code at a line, written on that line as `//~ ERROR LUS2051`.
  A warning is `//~ WARNING LUS2053`; a line with several has a mark for
  each. The marks are exactly what is reported: one more or one fewer
  fails the test.

No test reads the text of a message. A mark may name fields of the
message's `data` after the code (`language/errors.md`):
`//~ ERROR LUS2001 expected="u32" found="u64"`. Where the compiler gives a
fix, the runner applies it and checks again, so a fix is tested by the
program whose error it fixes.

Each `.lus` file under this folder is one test, in the folder of what it
is about. A program under `syntax/` is only read by the parser. A folder
that holds a `main.lus` is one test of several files; the folders in it
are its roots (`app/shapes.lus` is `app.shapes`), or `main.lus` lists
them, `//~ ROOT outer=tree`. A program marked `//~ BUILD` is checked as
the root of a build and defines `main`; with no error, its copies hold no
node the walk leaves unwritten (`luminus_cli/tests/runner/written.rs`).

**Programs that run.** A program marked `//~ RUN` is a build too, and is
made into a program for this machine and run. It must exit with status
0, or with `N` where it is marked `//~ RUN status=N`, and print exactly
the lines it marks, in the order of the file, each `//~ PRINTS text` one
line of standard output: a program that marks none prints nothing. The
mark stands on the line that prints, where one does. This is how Go's
tests marked `// run` are held, with the lines in the program rather than
in a file beside it. A machine that is no target runs no program.

**The rule a program is for.** A program names the rules of `language/`
it is for, each by a mark `//~ RULE syntax.md#match/refinement`.

**When a program is added.** A program is for what the language says: a
rule, a form, an error. A defect the compiler's types now rule out, or
one a program already in the suite would find again, needs none. Show a
defect of the library with a small program that does not need the
library, where one can.

**The library.** Every test has the root `std` at `library/`. A program
writes the names of the prelude bare and imports the rest,
`(Part) = std.memory;`. Each file of `library/` and of `examples/` is a
program of the suite too, named by its folder (`library/mutex.lus`), and
an example is built. An error of the library is said at its place in
`library/`, in the programs that reach it.

**Entries.** A program writes the entries of each call, constructor,
tuple and pattern in the order of the declaration
(`language/syntax.md`, Application). `luminus check --root std=library
--fix PATH...` brings an older program in line.

## Running

```text
cd compiler
cargo test -p luminus_cli --test programs -- net=programs a_stray_brace
cargo test -p luminus_cli --test programs -- matching/ rewrite=tuple
cargo test -p luminus_cli --test programs -- tunings=none
cargo test -p luminus_cli --test programs
cargo test -p luminus_cli --test programs -- tunings=all pairs=all
```

A filter is a part of a path. `except=PART` leaves out each program
whose path holds `PART`. What to run when:

- While you work: the program or the folder you work on, the first two
  lines, a second to a few.
- Before a push that changes behaviour: the folders the change reaches,
  or the quick run, the third line: every program once as written
  against its marks and its fixes, and nothing else, under a minute.
- Once, when the task is whole: the whole run, the fourth line, both
  nets and the tunings of a commit, about two minutes.
- Once, when a phase closes: the closing run, the last line.
- Once, when a task that reaches the search for tokens, the count or
  a check that compares the two is whole: every meeting of the folders
  it reaches, `scratchpad/structure/pairs.sh matching` (45 s), `tokens`
  (3 min), `memory` (4.5 min, its costliest program left out). It compares with the failures of `main`
  held in `scratchpad/structure/pairs/`, so no run of `main` is made
  beside it. A whole run makes one meeting in seventy.
- A commit that changes no behaviour (a move, a visibility, a comment)
  needs the build and the tidy, and no run of the programs.

At its end a run writes where its cost went: how many times each module
of the library was checked, the time of each kind of piece of work, and
its costliest pieces.

A loop of the check that does not end spends the budgets of `Limits`,
and its program is refused with LUS9002. A piece of work that runs past
the bound of its run is held by a loop that the budgets do not end in
time: the run writes each piece still running, by program and tuning,
and fails at once. The bound is 200 s in the quick and the whole run,
about three times the costliest piece of the whole run under the load
of another session, and 800 s in the closing run, ten times its
costliest piece (`programs.rs`, `hung`). Whoever runs a command takes
one at three times its usual time as hung and does not wait on it:
`sample <pid> 2`, then `kill <pid>`. The loop the sample shows is the
finding.

One run holds two nets. The first is the marks. It also checks each
program again with each field of `Tuning` at its extremes
(`luminus_cli/tests/runner`, `tunings`), since no answer depends on how a
check runs: the whole run puts the fields that are no values of one
another in one check, two checks in all, and the closing run checks
each field in a check of its own, so that a difference names its field.
A memo or a shortcut added to the rules gets its switch in `Shortcuts`.
The second net is the test of meetings, below. `net=` names one.

The whole run tunes what each program of `tests/` writes, over the
library as written; the closing run alone tunes the library: each file
of `library/` and of `examples/` under every tuning, each module of the
library a program reaches checked again under each, the program a round
of fixes makes, and a collection at every turn on every program, not
only those of `computation/` and `loops/`. Where a change reaches a shortcut or the library, run
`tunings=all` on the folders it reaches, `library/` among them.

## Owed

`OWED` (`luminus_cli/tests/runner`) is the one list of the programs known
to fail as written, each with its cause and the lines where what it says
differs from its marks. A listed program that says anything else fails,
and one that passes says to take it off. `Taken::KeptOut` is a program
that runs a budget out: it is left out of every run but one whose filter
names it. A line comes off in the commit that closes its cause.

A mark LUS9002 says that the program passes a budget of the default
limits, a setting of the run and not of the language.

## The test of meetings

A defect lives where two features meet, and a program is written for one
feature at a time. So every program is also put through rewrites that
keep its meaning: under a `match`, behind a name, through a tuple, in
another module (`luminus_cli/tests/meetings/rewrites.rs` and
`reductions.rs`). The compiler must say of the rewritten program what it
said of the program: the same codes on the same top-level statements.

A failure is written with the fewest places that still fail. It is one of
two things:

- a defect of the compiler: fix it at its cause;
- a rewrite that does not keep the meaning there: tighten what it asks of
  a place, and say why beside it.

`tests/meetings/waits.txt` holds the failures known and owed, one on a
line, `program rewrite statement code phase`. A line that no longer fails
is a failure, so the list holds only what is still wrong.
`tests/meetings/pairs.txt` is the table of which pairs of features stand
together in a statement; `write-table` writes it again.

A run makes one check of each kind of meeting, on the smallest program
that has it. `pairs=all` makes every check, and with `tunings=all` it is
the run that closes a phase.

## Other tests

- `coverage.rs`: every rule of `language/` has a program, every code is
  expected by one, and every `lus` block of the text checks.
  `RULES_OWED` lists the rules no program can show yet.
- The tidy (`compiler/tidy`, `cargo test -p luminus_tidy`): what the
  code must keep, read from the sources with no build. A refusal names
  its rule, whose module says the reason to read.
- `depth.rs`: programs nested deep or long, whose cost must follow their
  size.
