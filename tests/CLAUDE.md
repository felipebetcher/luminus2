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
the root of a build and defines `main`.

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
cargo test -p luminus_cli --test programs
```

A filter is a part of a path. The first line is one program, a second or
two, and is what to run while you work. The last is every program, about
six minutes. At its end a run writes where its cost went: how many times
each module of the library was checked, and its costliest pieces of work.

One run holds two nets. The first is the marks. It also checks each
program again under each tuning of `Limits` at its extremes
(`luminus_cli/tests/runner`, `tunings`), since no answer depends on how a
check runs. A memo or a shortcut added to the rules gets its switch in
`Shortcuts`. The second net is the test of meetings, below. `net=`
names one.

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
