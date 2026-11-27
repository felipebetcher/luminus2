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

The coordinator is the session that sends a unit its brief. It starts
the units, reads their plans, reads the diff of what each hands back,
and lands it.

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
fixed, and says why none can be written. The coordinator reads the diff
of what lands for this.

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
with their paths, the mechanisms on its branch it stands on, and each
mechanism it adds that another unit will call, with the shape it is
called by. What exists is in `compiler/architecture.md` and in the
`CLAUDE.md` of each crate, a line per module; where the one that exists
falls short, change it rather than write one beside it or work around
it. Every part of the codebase is yours to change, whichever unit built
it: the right change at its cause, in the kernel or in another unit's
module, is the work. No one's leave is needed. What you add for others
gets its line in those documents in the commit that lands it.

Send your plan to the coordinator when it is written, and go on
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

Up to three units run at once, never two of one lane (`plan.md`, What
may run side by side). A unit works in the worktree its brief gives, on
a branch cut there from the branch the brief names. Commit as you go
and push the branch.

While you iterate, run the one test a change concerns. When the work is
whole, run `compiler/check.sh`, about two minutes, and then the closing
run (`tests/CLAUDE.md`), seven to ten, each once and one at a time, in
the background. A unit does not land itself. With both passing on the
tip of its branch, the tree clean and the branch pushed, it hands back
and reports. The coordinator lands it on the branch it was cut from,
by a merge that is fast-forward, and runs the closing run on what landed
wherever it lands, a stage branch as `main`: `check.sh` checks each kind
of meeting once, on the smallest program that has it, and on the round
on the kernel's shape five pieces each broke a meeting of features that
showed only on a larger program. A commit on `main` by hand of a path a test reads is
refused by the hook: `main` moves only by such a merge.

A change that fixes a defect lands with what refuses it (above), in the
same commit. A list every piece adds to (`DECIDERS` and its like, a
table of a document) is kept in order.

The report is read by someone who saw none of your work: what exists
now, what you decided and why, what the plan has to change, and the
defects you met with what in the structure let them be written.

- The Mac has 10 cores, and other units share them: run one build or
  test of your own at a time. `cargo` is in `~/.cargo/bin`. A build
  from nothing takes under a minute.
- Research goes to in-process agents, not to other sessions: a session
  that starts sessions of its own pays two hand-offs for one question.
