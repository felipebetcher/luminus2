# Units

What is left of the compiler is built a unit at a time. `audit/plan/plan.md`
lists the units in order: for each, its subject, the rows it closes with
their programs, what it changes in the library and the model, and what it
needs built first. `audit/` holds what the plan cites:

- `a1` to `a7`: the maps of the specification against the compiler, each
  `map2.md` with its programs, and the judgement of each rule
  (`rules.md`);
- `decisions/decisions.md`: the decisions the specification was rewritten
  from, with what each asks of the compiler;
- `s1` to `s3`: the reviews of the compiler's structure;
- `owed.md`: what the phases before the plan owed.

Session #494 coordinates: it starts the sessions, reads their plans, and
lands what they build.

## How a unit runs

You are the session of one unit; the first message names it. `README.md`
says what the language is for and what comes first, and `CLAUDE.md` how a
design is judged. `language/` is the specification.
`compiler/architecture.md` and the `CLAUDE.md` of each crate say what
exists: read what your unit touches. `README.md`, `cache.md` and
`levels.md` beside this file hold what was measured and what the user
asked, as hypotheses to weigh.

A unit closes the rows the plan gives it, all of them. It is done when
the program of each row passes and stands in `tests/`, in the folder of
what it is about (`tests/CLAUDE.md`), and the run that closes a phase
passes. Where a row needs what a later unit builds, the cut of the plan
is wrong: say so in your plan, before anything is built, and the
coordinator moves the row. The size of the work is no reason to leave a
row. A rule the text leaves open that no row names goes in your report
with its program.

A defect you meet is fixed at its cause, in the unit that met it,
whichever part of the codebase the cause is in and whoever wrote it. A
way around it is not written: a helper lemma, an entry spelled out, a
test changed to avoid the case each hide the defect from the next
program that reaches it, and you are the one who holds the program that
shows it. Find the cause before you decide its size.

A fix is done when writing the defect again fails, in the commit that
writes it, with nobody remembering to look. Merging two copies into one
function leaves the third to be written tomorrow by a session that does
not know the function exists; so does a principle in a `CLAUDE.md`. What
fails is one of: a type that cannot hold the wrong state (a constructor
private to its one maker, a value a function must be given), a lint
(`compiler/clippy.toml`), or a line of the structure test
(`luminus_cli/tests/structure.rs`: `DECIDERS` lists each question that
has one answerer and who may match its pattern). The report names, for
each defect, which of these now refuses it; a defect with none is not
fixed, and says why none can be written. #1011 reads the diff of each
closing unit for this.

Where it is another
unit's subject and too large to carry, tell the coordinator the cause
and the program before you go on, and the plan gives it a unit that
yours then waits for where it needs it.

Research the best known way to do each part before you design it, and
design for every program that can be written, not for the library. The
plan shows it: for each mechanism it adds, what established projects or
papers do there, what you weighed against what you chose, and its cost
in time and space. A part that only joins what exists says so.

`library/` was written before any compiler checked it, so an error the
compiler gives there is a defect of either side. Weigh which one against
`language/`: when the library is wrong, fix the library; when the rule
is wrong, change the rule with the argument.

`library/` is the root `std` of the tests, and its only copy: a
declaration the compiler refuses there fails the programs that rest on
it and no other (`tests/CLAUDE.md`, The library). An `external` it adds gets
its row and its lemma in `model/` in the same commit, which the commit
hook refuses without them (`model/CLAUDE.md`).

A second way to do what the compiler already does is a defect, and two
units that each build the same thing do not combine. So your plan names,
with their paths, the mechanisms on `main` it stands on, and each
mechanism it adds that another unit will call, with the shape it is
called by. What exists is in `compiler/architecture.md` and in the
`CLAUDE.md` of each crate, a line per module; where the one that exists
falls short, change it rather than write one beside it or work around
it. Every part of the codebase is yours to change, whichever unit built
it: the right change at its cause, in the kernel or in another unit's
module, is the work. No one's leave is needed. What is needed is that
the others hear of it: when you change the shape or the meaning of
something another unit calls, tell the coordinator in a line as soon as
you know, and it tells the sessions that build on it, so they meet a
change they expect and not a conflict. The plan (`audit/plan/plan.md`,
"What is shared") says which units build on each shared mechanism. What
you add for others gets its line in those documents in the commit that
lands it.

Send your plan to the coordinator (#494) when it is written, and go on
building: it reads the plan, and writes only where something in it is
unclear or seems off course; it does not decide for you. The decisions
are yours, including which programs the language accepts: research,
decide, and write the decision and its reason where it belongs. Ask the
user, through the coordinator, only where what you would decide
contradicts what the user said.

`unit-N.md` beside this file holds your plan while the unit runs. When
the unit closes, what is still true moves next to the code or the rule
it is about, and the file is deleted. Every file here says what is true
now: what was done, moved or tried is in git.

Units run side by side, each on its own branch, `unit/N`, cut from
`main`. Commit there as you go, and rebase often while you work
(`sh scratchpad/foundation/ask.sh --stand`, on `main` with what is about
to land), which costs no test and lets you meet the others' changes
early. A list every unit adds to (`DECIDERS` and its like, a table of a
document) is kept in order, and a new entry goes at its place in the
order and not at the end: entries added at the end by two units conflict
every time. Land once, when the rows of the unit pass: a landing takes 15 to
40 minutes in which your machine tests and you build nothing, so a unit
that lands in three steps spends most of its time waiting. A part lands
before the rest only where another unit that is running waits for it,
and the coordinator says so. A change that renames across files lands
with the script that does it, beside its plan, runnable from the root
and safe to run twice: a branch still open runs it on its own tip before
it rebases over it.

A queue lands the work (`land.py` beside this file); no session and no
coordinator moves `main` by hand. The queue only orders: every test runs
on the machine of the session that asks. To land a step, with it
committed:

    sh scratchpad/foundation/ask.sh unit N, <what lands>

Run it in the background, with the longest limit a background command
takes (two hours: a request behind others can wait past one), and go on
with what needs no build: it leaves your tree and your branch as they
are, and its end wakes you with what happened. While it tests, the
machine's cores are its own. A build or a test of yours beside it makes
both several times slower, and a place whose result does not come in 45
minutes is refused. It pushes
the branch that is checked out; where the branch you were given to push
has another name, give it (`BRANCH=unit/N-suffix sh ...`). It holds that
branch on origin until it ends, so commit as you go and push nothing
meanwhile: a push withdraws the request. Where the end of a turn counts
commits not pushed while it runs, they are the request's: that is
expected, and asks for no push and no report.

It works in a tree of its own (`~/land-test`), with its logs in
`~/land-check.log` and `~/land-closing.log`:

1. It rebases your commit on the top of the stack (`origin/round`:
   `main` with the requests ahead of yours) and runs `compiler/check.sh`
   on it, which takes minutes. Where it does not rebase or does not
   pass, it ends there, `refused here`: nothing was asked, and no other
   session waited on it.
2. It asks.
3. The queue gives `ask.sh` the commit of its place to test: `main`
   with the work of the requests ahead of yours and yours. The test of
   a place is the closing run, after `check.sh` where the place holds
   more than step 1 checked. A place that passes lands, with every place
   under it. A place that fails over one that passed is refused, and
   what was above it is stacked and tested again without it.

So the closing run, which is most of a landing, runs once, and it is
`ask.sh`'s: run it yourself only to find a failure it reported, and do
not run `check.sh` before you ask, since step 1 is that.

`landed` gives the commit `main` is at: rebase on it and go on. `refused`
says why, a conflict with its files or the test that failed with its
lines; both are yours to fix. A conflict is with `main` or with a
request ahead of yours that has not landed yet, and you do not wait for
that one to land:

    sh scratchpad/foundation/ask.sh --stand

rebases your branch on the top of the stack, where the other work is.
Resolve there, reading what the other unit did before you choose, since
both changes have to stand, and ask again: your work is then tested
beside the requests it conflicts with. Under your commits it leaves an
empty commit, `stand: ...`, which marks where your work begins: what is
under it belongs to the others and lands with them, never through you.
Rebase with `--stand` from then on, while you work as well. A branch
refused for a conflict asks without `check.sh` first the next time, so
ask again soon. When the last part has landed, report; the coordinator
marks the unit done in the plan.

The report is read by someone who saw none of your work: what exists
now, what you decided and why, what the plan has to change, and the
defects you met with what in the structure let them be written.

- In the cloud the machine is yours: 4 cores. A build from nothing takes
  about a minute, `compiler/check.sh` about 3 and the closing run about 9,
  so run those in the background; a command waited on in place stops at
  10 minutes. There is no `/usr/bin/time`: time a step with `date`. A
  session there pushes only the branch it was given, which may carry a
  suffix after `unit/N`: push that one and name it in the report.
- On the Mac other work runs beside you, so run one build or test at a
  time there. `cargo` is in `~/.cargo/bin`.
- Research goes to in-process agents, not to other sessions: a session
  that starts sessions of its own pays two hand-offs for one question.
