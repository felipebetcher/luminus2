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

**The library.** Every test has the root `std` at `library/`, unless
its folder has a folder `std` of its own or lists its roots. So a
program writes `Equal`, `Unit` and the other names of the prelude, and
the `public` names of `std.fixed_integers`, bare, and declares none of
them; it imports what it uses of another module, `(Part) =
std.memory;`. There is one copy of the library: a phase that changes it
changes `library/`. A declaration of the library the compiler refuses
fails the programs that rest on it, and no other: the run says its
error, at its place in `library/`, with a note at the definition of the
program that reached it (`language/errors.md`, What a run reports). The
root with no path, what every run loads (the modules bare in every file
and the modules of roles, with what they reach), is checked once a run
for each set of limits a program is checked under, and each program
takes its modules from that check (`luminus_cli::Base`); a module no
role module reaches is checked in the run of each program that reaches
it, and a program with a `std` of its own checks its own.

**Entries.** A program writes the entries of each call, constructor,
tuple and pattern in the order of the declaration, named where the callee
runs (`language/syntax.md`, Application). A program written before that
rule is brought in line by its fixes, applied in rounds:
`python3 scratchpad/foundation/fix_entries.py PATH...` over programs or
folders, and `--std` for `library/`, after `cargo build -p luminus_cli`.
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

The oracle shows every mutant, each by a try in one walk of its block
and one of each kind checked whole too; meetings make one check of each
kind, on the smallest place that has it: about a fortieth of the checks
of rewrites and pairs. What a kind is, and what one of each
can miss, is said below. So the three nets cost less than
twice the net of programs alone and run before every commit, and the
run that closes a phase makes every check. The smallest of a kind over
every program is also the smallest in a run that names its program, so
a failure is repeated by that name.

The compiler builds no program yet, so no test of the third kind exists.

Each program is checked again under each tuning of `Limits` at its
extremes (`luminus_cli/tests/runner`, `tunings`): a collection at every
turn, none at all, no shortcut taken (`Shortcuts`), the smallest
stacks on a thread of that size, and what a solution wakes taken up the
first woken first, and held to the end of its statement (`Woken`). No answer depends on how a check runs,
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
fact the block states, a part of evidence more than its rule reads.
Each mutant is shown to the kernel and must be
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

A mutant costs what its change costs. The kernel walks a block once,
and where its walk first reaches the term around a change, it walks the
mutant's term in its place, from the state it has there, and comes back
to that state (`luminus_kernel`, `Kernel::admit_trying`): a try. A
mutant is refused by the rule of the form it changes, a few steps after
its change, so the run shows every mutant of every block in about the
time of one check of each. A try answers for its mutant where the term
was read first where the driver walks it and is not read while the try
walks; a mutant a try cannot answer for, or that its try does not
refuse, is checked whole. As evidence that a try is the check of its
mutant, a run checks whole one mutant of each kind too, on the block of
the fewest mutants that has it, and every change to a whole member, and
the two must answer the same. The kind of a mutant is its operator,
what it writes, the form it changes, the form that is a term of and
which term, and whether it stands in a type and where code runs
(`MutantKind`): what decides which rule must refuse it. `tunings=all`
shows each mutant to a kernel with no shortcut too, which finds a rule
that is wrong only where a shortcut stands in for it.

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

## The core against the marks

The elaborator's core is checked against the same marks, with nothing of
today's elaborator or kernel run: the library is checked by the core,
each program over it, each block proposed by the core and admitted by the
checker, and each block given the names the core gave the blocks before
it (`luminus_cli::Elaborator::Core`, `luminus_elaboration::elaborate`).

The library is checked once for a build of the compiler and a library,
and kept: the record of its blocks and of what the core said of each is
kept in `~/.cache/luminus/core-library/`, under the key of the test
program and the library's files, and every later run of that build takes
the library from it in about a tenth of a second, the library that was
checked (`luminus_cli`, `record`). A change to the compiler or to the
library checks it again. `library=fresh` checks it and reads no record.

A program passes where the core reports exactly what its marks say. A
fault is said under the code the language gives its kind
(`luminus_elaboration`, `said.rs`, `code_of`); a kind no one code says, a
form no rule of the core reads yet, and a run with no verdict are said
apart, never under a code. The net writes the programs that pass in each
folder, then each way the others fail, with the programs that fail so: a
code reported and not marked, marked and not reported, or with other
data, and what is said apart, `library:` where it is a definition of the
library the program rests on. Its fixes and tunings are not checked. The
count is how far the core is from the compiler.

`compiler/core.py` runs it, each run under a limit in seconds chosen
from what the same run took last, and keeps one count for each commit in `~/.cache/luminus/core-counts/`, which every
worktree reads:

```text
python3 -I compiler/core.py run matching/              # a folder, or a program
python3 -I compiler/core.py run definition=u32         # a block of the library alone
python3 -I compiler/core.py run matching/ seeds=1,2,3  # and in three drawn orders
python3 -I compiler/core.py run library=failing       # the library's blocks that fail, and why
python3 -I compiler/core.py count                      # the worktree's count
python3 -I compiler/core.py compare BASE               # what moved since BASE
```

`run` says the instructions it took, and keeps its whole output, whose
path it says: a run of the same build over the same sources and options
is answered from it, so another part of what a run said is read from the
file, never by running again. With `definition=NAME` the library
block that writes `NAME` is elaborated again beside its record, and what
it says is written; with no filter no program runs, so the engine's
traces (`LUMINUS_MEASURE`, `LUMINUS_TRACE`, `LUMINUS_NUMBERING`,
`LUMINUS_CHECK_EVERY_STEP`) are of that block alone. With `seeds=A,B`
each program is checked again in the order drawn from each seed, and
each block `definition=` names elaborated again so: the engine says the
same in every order, so a program whose report differs from the
engine's order fails, `says otherwise in a drawn order`, with what each
order says that the other does not. `count` makes the
count of the worktree's head once and keeps it, or reads it where it is
kept; a worktree that differs from its head is counted and not kept. A
task's before is the kept count of its base, and its after the count of
its commit: `compare` says how many programs pass and how many of the
library's blocks stand in each, and every program whose line moved.

A count runs each program in a process of its own, on one thread, four
at a time, under the cap of 4 GB: a program the cap stops is counted
`past the cap`, one its limit stops `past its limit`.

## A trace of a run

What the engine did in a run is written to a file where
`LUMINUS_TRACE` names one when the process starts (`luminus_machine`,
`trace.rs`), with no rebuild: it is no part of the key of the kept
library, so a run traced checks nothing again, and it changes no
answer. The variable is the file, then words that select the lines:

- a class: `run`, `ask`, `answer`, `read` (what a read was answered
  with), `tell`, `hole` (a hole made, and what its maker said), `post`,
  `group`, `choice` (a barrier's decision; a trial opened, kept or given
  up), `conflict` (what met, on what, from which runs and reads), `root`
  (each root of a refused block and what the world says of it);
- `block=NAME`: the runs of the block that writes `NAME`;
- `hole=N`: the lines that name the hole `?N`;
- `has=TEXT`: the lines that hold `TEXT`, such as a choice's name.

Words of one kind take any of them, of two kinds both. Each line is
`trace`, the block, the order, the pass (`running`, or `explaining`
where the run is explained), the step, the class and what happened, with
the run that did it and its place in brackets. A value is written as a
term, a hole as `?N` by the engine's number, which names one hole in one
run and one order, and a place as the name its statement writes, the
byte the node starts at and the node's text. `LUMINUS_MEASURE` writes
what the run cost through the same sink, so the two may name one file.

A worked example. `decide_order_of_natural` stands, but gives up
fifteen trials on its way. Which, and why?

```text
LUMINUS_TRACE='/tmp/t choice conflict root block=decide_order_of_natural' \
  python3 -I compiler/core.py run definition=decide_order_of_natural
grep -B1 'is given up' /tmp/t | cut -f5-
```

Each trial given up is preceded by its conflict:

```text
12608 conflict  in g539 (trial g539 of FromHypothesis(?194)): Unify(Handle<Unifying>) found no answer: Mismatch found=i?.0fn(v0, v1) expected=i?.0(hole, hole, hole) at
12609 choice    the trial g539 of FromHypothesis(?194) is given up: taken back
```

What is `?194`, and what did the trial try? Its hole, every class:

```text
LUMINUS_TRACE='/tmp/h hole=194 block=decide_order_of_natural' \
  python3 -I compiler/core.py run definition=decide_order_of_natural
```

```text
2382  hole      make ?194: what is left out, Binder { index: 3, within: ?151 }, of the type ?193 @ decide_order_of_natural byte 36847 `.Less`
12562 read      read ?193 as g1 froze it: NaturalLess(#5, #4)  [g1 FromHypothesis(?194) @ …]
12567 choice    open g539, the trial of FromHypothesis(?194), in g538 …
12574 tell      tell ?194 = #0  [g539 FromHypothesis(?194) @ …]
12608 conflict  in g539 (trial g539 of FromHypothesis(?194)): Unify(Handle<Unifying>) found no answer: Mismatch …
12609 choice    the trial g539 of FromHypothesis(?194) is given up: taken back
12617 tell      tell ?194 = #1  [g542 FromHypothesis(?194) @ …]
14889 group     in g538 (trial g538 of FromHypothesis(?194)): kept into the group around
```

So `?194` is the proof that `.Less` leaves out, of
`NaturalLess(#5, #4)`. The search of a hypothesis tries the variable
`#0` first; it is a function, where the proof's type asks for a value of
three parts, so `Unify` meets a mismatch and the trial is given up. The
next candidate, `#1`, is kept. One build, two runs of a second each,
and no print added.

What it does not show yet: a question or an action is written by
`Debug`, so what it holds in the world is a handle (`Handle<Asked>`); a
value the checker describes in a fault names an imported member by its
block's way (`i?.0`); a variable bound outside a term is `#i`; and the
runs of the checker that admits a block are labelled `-`, which
`block=` leaves out.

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

It adds a collection at every turn on every program, each mutant shown
to a kernel with no shortcut too, and every rewrite and every pair of
rewrites on every program that has a place for it.
