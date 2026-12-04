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

**The rule a program is for.** A program names the rules of `language/` it
is for, each by a mark `//~ RULE syntax.md#match/refinement`: a section, or
a lead-in of one (`language/README.md`). On a line of a top-level
statement the mark is for that statement, and on a line outside every
statement for the whole file; the statement, or the file, shows the rule
accepted where it holds no mark of an error.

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

**The library.** Every test has the root `std` at `library/`, unless
its folder has a folder `std` of its own or lists its roots. So a
program writes `Equal`, `Unit` and the other names of the prelude, and
the `public` names of `std.fixed_integers`, bare, and declares none of
them; it imports what it uses of another module, `(Part) =
std.memory;`. There is one copy of the library: a phase that changes it
changes `library/`. A declaration of the library the compiler refuses
fails the programs that rest on it, its own file's among them, and no
other: the run says its
error, at its place in `library/`, with a note at the definition of the
program that reached it (`language/errors.md`, What a run reports). The
root with no path, what every run loads (the modules bare in every file
and the modules of roles, with what they reach), is checked once a run
for each set of limits a program is checked under, and each program
takes its modules from that check (`luminus_cli::Base`). A module no
role module reaches is checked by the first program that reaches it,
once for each set of limits, and kept in that base for every program
after it; a program with a `std` of its own checks its own. The run
says how many times each module of the library was checked so, and a
module checked twice within one set of limits fails it.

**The library and the examples.** Each file of `library/` and of
`examples/` is a program of the suite too, checked whole, named by its
folder: `library/mutex.lus`, `examples/flag.lus`. It is accepted unless
its marks say otherwise; an example is a whole program, so it is built,
with no mark. A file of the library checked so is the module of `std` it
is, so its errors are said there and in the programs that reach it. The
net of programs alone takes them, each under its tunings only in the
run that closes a phase: a definition of the library that passes a
budget runs it out at each tuning, and a rewrite would check the whole
module again at each of its places.

**Owed.** The programs known to fail as written, which the compiler
owes, are one list, `OWED` (`luminus_cli/tests/runner`), each with a
few words of its cause and the group of
`scratchpad/specification/failing.md` that says it whole, and the
lines where what it says differs from its marks: each a file, a line
and a code, said and not marked or marked and not said. The net of
programs passes where exactly those fail, each at exactly its lines: a
program listed that says one more error, or another, or no longer says
one of its lines, is a failure as a program not listed is, and one that
passes says to take it off, so the list holds only what is still wrong.
A tuning that does not say what a listed program says as written fails
it as any other. A run writes each listed program in a line with its
cause, and what it says at its lines where a filter names it. Of them,
those that run a budget of the default limits out today, which spend
the whole budget at each place they pass one, are kept out
(`Taken::KeptOut`); a program that reaches one is too. Such a program
lists no lines: what it says is a budget passed, and a run whose filter
names it takes any failure of it as owed. Every run leaves
those out, `check.sh` and the run that closes a phase too, but a run
whose filter names one. It is no place for a defect to rest: a line is
written only where its cause is known and owed, it comes off in the
commit that closes its cause, and the list goes when it is empty.

**Entries.** A program writes the entries of each call, constructor,
tuple and pattern in the order of the declaration, named where the callee
runs (`language/syntax.md`, Application). A program written before that
rule is brought in line by its fixes, applied in rounds: `luminus check
--root std=library --fix PATH...`, with the roots the program has, where
each file to write is a path, `library/` among them. An entry that is the
bare name of another binder has no fix, and is left as an error: it is
written by hand with the meaning it had.

Run them all, one folder or one program, by a part of the path:

```text
cd compiler
cargo test -p luminus_cli --test programs
cargo test -p luminus_cli --test programs -- syntax/recovery
cargo test -p luminus_cli --test programs -- net=programs a_stray_brace
```

One run holds two nets over the programs: their marks (this section)
and the test of meetings (below). Each program is checked once as
written, and that check serves both; then the work of both is one queue
over the threads, the costliest first. A run takes the nets it names
with `net=`, or else those its options are of, or else both
(`luminus_cli/tests/programs.rs`). At its end a run writes its costs:
how many times each module of the library was checked outside the
base, and the costliest pieces of work, each a program as written,
under a tuning, or under a rewrite or a pair, with the time of all of
them on every thread (`runner::Costs`). A count is exact; a time only
ranks.

Meetings make one check of each kind, on the smallest place that has
it: about a fortieth of the checks of rewrites and pairs. What a kind
is, and what one of each can miss, is said below. So the run before
every push makes those, and the run that closes a phase makes every
check. The smallest of a kind over
every program is also the smallest in a run that names its program, so
a failure is repeated by that name.

The compiler builds no program yet, so no test of the third kind exists.

Each program is checked again under each tuning of `Limits` at its
extremes (`luminus_cli/tests/runner`, `tunings`): a collection at every
turn, none at all, no shortcut taken (`Shortcuts`), the smallest
stacks on a thread of that size, what a solution wakes taken up the
first woken first, and held to the end of its statement (`Woken`), the
count replayed once each definition is whole rather than over each
statement as it is finished (`Replayed`). No answer depends on how a check runs,
so the report must be the same; where a run has a smaller bound, a
budget passed may stand for an answer. A memo or a shortcut added to the
rules gets its switch in `Shortcuts`, and a knob added to `Tuning` does
not compile in `tunings` until it is run there. A collection at every
turn costs what the check holds at each turn: two or three times
another tuning on most programs of `computation/` and `loops/`, and
thirty times on one that holds much, so the run before a push
takes it only on the programs of `computation/` and `loops/`, and
`tunings=all` on every program.

**Limits.** Every program is checked under the default limits of the run,
`Limits::default()`. A mark LUS9002 says that the program passes a budget
there, which is a setting of the run and not the language
(`language/errors.md`, Limits): a larger budget may give the program
another verdict.

## The map

`luminus_cli/tests/coverage.rs` holds the map from `language/` to the
programs, derived at each run and stored nowhere:

- every mark `RULE` names a rule that exists;
- every rule of the files that say what is accepted, all but `README.md`
  and `errors.md`, has an accepting program, or a `lus` block of its own;
- every `lus` block of `language/` checks, as `language/README.md` says;
- every code is expected by some program, but those of phases 7 and 9;
- every section the table of codes cites names the code, and every code a
  section names is reported by some program for that section.

```text
cd compiler
cargo test -p luminus_cli --test coverage
```

A rule the text adds fails there until a program names it, and a code until
a program expects it. The rules that no program can show yet are one
list, `RULES_OWED` (`coverage.rs`), each with why: the test passes where
exactly those have no program, and a listed rule that gains one fails
it, to be taken off. A line comes off in the commit that writes its
program, and the list goes when it is empty. The map cannot tell whether a program shows a rule
in more than its simplest shape, nor which sentences of a rule no program
refuses: that is read in a round.

## The structure test

`luminus_cli/tests/structure.rs` holds what the code must keep: every
recursion of the compiler that passes no guard of depth, with its bound,
and every integer constant, said a bound or a tuning. A new one fails
there until it is listed with its reason. A variant the test lists
(`QUESTIONS`), asked by `matches!`, `if let`, `while let` or `let ...
else` outside the modules of its enum, fails there too: it asks the
method beside the enum. Every variant is listed of the reduced form, of
the forms and declarations of terms, of the nodes of literals and rows
and of what takes a value or a shape apart; of `Value`, the `Head` of
values, `Shape`, `HeadShape` and `LiteralShape` only some.

## The test of meetings

A defect lives where two features meet, and a program is written for
one feature at a time. So every program here is also put through
rewrites of its source that keep its meaning, each of which makes a part
of it pass through one more feature: under a `match`, under a default
branch, behind a name, through a tuple, declared ahead, in another
module, and so on (`luminus_cli/tests/meetings/rewrites.rs` lists them,
each with the places it applies at and why). Others, the reductions,
write a form as what the text says it stands for, with the forms that
remain: a binding as a `match`, `self` and `Self` as a label, `_` as a
name nothing reads, `p as n` as `p` and a binding of `n`, and so on
(`meetings/reductions.rs`, each with its places, and the sentence of
`language/` for each place it leaves out). The compiler must say of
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
  statement of that program under that rewrite, or no longer reported
  there, and the phase that fixes it; a line of a statement stands too
  for that statement left not checked, which follows from what it
  reports. The rewrite is `-` where the program itself is marked with a code
  that is a fault of the compiler, and a pair `first+second` where only
  the pair fails, held by the runs that take pairs. A line that no longer fails is a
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

Before each push `compiler/check.sh` runs both nets over every
program (`CLAUDE.md`), each check of meetings once of each kind. Every
check, and what each net leaves out for its cost, run
when a phase closes, before its report, so the phase that broke it
finds it:

```text
cd compiler
cargo test -p luminus_cli --test programs -- tunings=all pairs=all
```

It adds a collection at every turn on every program, and every rewrite
and every pair of rewrites on every program that has a place for it.
