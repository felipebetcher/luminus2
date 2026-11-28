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
the lanes, reads the plans and the diff of what each unit lands, and
asks. It decides nothing of a design and stands in no unit's way: a
unit never waits for it.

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

What you find, you fix, then and there, in a commit of its own: a
defect beside your subject, a name that is wrong, a duplicate, a
message with no data, a table that trails the code, a line of the plan
or of a document that is no longer true. You hold its cause in your
head now; a session sent for it later starts from nothing and pays two
whole runs of the tests to land a change of minutes. "Outside my unit"
is no reason to leave a thing.

**A unit makes no unit.** The plan is done when its rows are closed,
and it does not get there while each unit closes some of its rows and
writes the rest as an entry further down: four units landed and four
entries were added, two of them a unit's own rows under a new number.
So:

- Your rows are yours until they pass. A row is moved to another unit
  only where it needs a mechanism that unit builds, said in your plan
  before you build, not found at the end. "It is a design, not a line"
  is the work, not a reason.
- If you cannot finish (what you hold has worn thin, the unit is larger
  than one session), the unit stays open. Land what passes, write in
  `unit-N.md` exactly what is left, what you learned that the documents
  do not say, and what you would do next, and report "not finished".
  The coordinator starts a session on the same unit at once, which
  reads that file. The lane does not move on past a unit left open.
- A defect you meet that is not yours and is too large to fix in
  passing gets an entry only if the language is not whole without it: a
  row of the maps, a sentence of `language/` the compiler does not
  keep, a program refused that should pass. Write the entry with its
  program and that sentence. A structure that could be better, a cost,
  an idea go to the `README.md` beside this file, under Open, in three
  lines, and are no unit.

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
decide, write the decision and its reason where it belongs, and go on.
Never end a turn to wait for a decision, an answer or a go-ahead: where
two ways stand, take the one you would recommend and say why in the
report. A question the coordinator sends is answered in passing, in
the plan file or the report. What changes `language/` is said in the
report, with its program, since the user reads it as news. Ask the
user, through the coordinator, only where what you would decide
contradicts what the user said.

`unit-N.md` beside this file holds your plan while the unit runs. When
the unit closes, what is still true moves next to the code or the rule
it is about, and the file is deleted. Every file here says what is true
now: what was done, moved or tried is in git.

Up to three units run at once, never two of one lane (`plan.md`, What
may run side by side). A unit works in the worktree its brief gives, on
a branch cut there from `origin/main`. Commit as you go and push the
branch.

**Tests, at their cost.** Measured over two days of sessions: 40% of a
session's time was waiting on tests and builds. `compiler/check.sh`
whole takes about 2 minutes and the closing run (`tests/CLAUDE.md`)
about 6, each half as long again when another session's run overlaps.
So each is run whole as few times as the work allows, and the cheap
check comes first:

- While you iterate, run the one test a change concerns:
  `cargo test -q -p luminus_cli --test programs -- net=programs NAME`.
- After you add, move or rename a function, a constant or a table, run
  the structure test, 20 seconds, and edit the list it names
  (`cargo test -q -p luminus_cli --test structure`). It failed 29 times
  in whole runs, most often for a question not listed where it is
  decided and a constant not said a bound or not.
- After a change to something every program passes through (a net of
  the tests, a rewrite of the meetings, the printer, the form of a
  diagnostic, a role), run that one net over every program before
  anything whole: `-- net=programs`, 40 seconds, or `-- net=meetings`.
  One program hides what all of them show.
- A failure of a whole run is looked at on the one program that failed
  (`-- net=meetings pairs=all PROGRAM`, under a minute), never by
  running the whole again. `check.sh` stops at its first failure: fix
  it, rerun what failed, go through the rest of what `check.sh` runs
  by hand, each part once; `check.sh` whole is run again by the
  landing.
- A change in how rules meet (the count, the search, a `match`, a
  meeting of paths) is checked on the meetings with every pair before
  it is built upon, `-- net=meetings pairs=all`, about 4 minutes in the
  background: five such changes each broke a meeting that `check.sh`
  does not hold, and finding them later took a session two hours of
  halving. Only such a change needs it. For any other, the pairs on the
  programs it concerns are enough before a landing, and the whole is the
  closing run's, on `main` after it. Never run the whole on a commit of
  `main`: the closing run did, and its passes are in
  `/tmp/luminus-closing.passed`. And one whole run at a time on this
  machine: three at once took five times as long each. Look before you
  start one (`pgrep -f 'net=meetings pairs=all'`); if one runs, work on
  something else until it ends.
- A program you add to `tests/` or change is run with every pair
  after your last merge of `origin/main` and before you land
  (`-- net=meetings pairs=all PROGRAM`, under a minute each): the
  merge may have brought a rule your program meets for the first time
  under a rewrite, which `check.sh` does not hold. Twice in one night
  a new program of one unit broke the closing run on `main` under a
  rule another unit had just landed.
- `check.sh` whole is run by `./land.sh`, once, on the commit that
  lands, and the closing run follows on `main` (below). A whole run on
  a tip without `main` does not carry over, and five sessions paid both
  runs twice for it.
- A long run goes in the background, and you work meanwhile on what
  does not need its answer: the documents, the plan file, the report.
  No loop that sleeps and looks; the harness tells you when it ends.
- The machine has ten cores, and it is also the desk of whoever sits at
  it. A net over every program runs on every core, so put `nice -n 10`
  in front of one (`nice -n 10 cargo test -q -p luminus_cli --test
  programs -- net=meetings pairs=all`), and run one build or test of
  your own at a time. Five sessions that each ran one at full priority
  put the load at seven times the cores. A process of the compiler or
  its tests runs at most `LUMINUS_THREADS` threads at work, the cores by
  default: give a net over every program a share of them where others
  are at work (`LUMINUS_THREADS=4 nice -n 10 cargo test ...`).
- Start no session of your own that builds or tests (a delegate, a
  subagent with a checkout). How many sessions are at work on this
  machine is the coordinator's count, kept to what the machine holds,
  and each one you start is one it did not count. A subagent that only
  reads, for research or a search over the code, is fine.
- The shell is zsh: quote a pattern (`grep --include='*.rs'`), and there
  is no `timeout`.

**A unit lands itself, in its turn.** With your work committed and the
tree clean, run `./land.sh` from the root of your worktree, in the
background. It merges `origin/main` and builds, waits for its turn
among the sessions on this machine, runs `compiler/check.sh` on the
commit that lands, and moves `main` forward to it; it ends by saying
where `main` is, or what failed. One landing runs at a time, so no
session tests on a `main` that moves under it. The turn is short on
purpose, since every session waits behind it: land from the worktree
you built in, never from a new one, whose build from nothing would be
done inside the turn.

One machine lands, the one the sessions began on. A session on another
machine runs the same `./land.sh`: there it hands the branch over, and
`lander.sh` on the machine that lands takes it in the same turn. It ends
the same way, by saying where `main` is or why the branch did not land.

A unit of several parts lands each part when it passes, not all of them
at the end. A branch that holds a part for days pays for it: `main`
moves under it, each merge brings readers that must follow the part's
new rule, and what waits for the part waits for the whole unit. So the
plan of a unit orders its parts so that each can land alone, and no
branch holds more than one part unlanded.

So `check.sh` whole is the script's, and you do not run it before.
Before it you run what is cheap, above: the tests your changes concern,
the structure test, the net over every program for what every program
passes through, and the meetings with every pair for a change in how
rules meet. While it runs, write the report. Where it fails, fix what
it names, commit, and run it again. Where `origin/main` does not merge,
merge it by hand first: that is the one time you meet another unit's
change, and it is read with care.

The closing run is not in the turn. It runs on `main` after each
landing (`closing.sh`, which the coordinator keeps running), about six
minutes behind. It is what holds the meetings with every pair, which
`check.sh` checks once of each kind: on the round on the kernel's shape
five pieces each broke a meeting that showed only on a larger program.
Where it fails, it names the units that landed since it last passed,
and the one that broke it is open again: its session is told, and fixes
it before anything else. So a change in how rules meet is checked on
the meetings with every pair before it lands, as above; that is yours
to judge and to say in the report.

Then report, and delete your plan file and your entry in `plan.md` in
the commit that lands, with what the unit left open placed where its
next reader looks.

**Then the unit is over.** The next unit of the lane is started by the
coordinator in a session that reads from the documents: a new subject
is read best with nothing of the last one in the way. So what the next
unit needs of yours is written where it will read it, before you land:
`compiler/architecture.md`, the `CLAUDE.md` of the crate, the top of
the module, and its entry in `plan.md` where yours changed what it
stands on. A session goes on only with what continues its own work: a
thing it found and holds the cause of, a question on what it landed.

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
