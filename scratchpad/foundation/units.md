# Units

What is left of the compiler is built a unit at a time.
`audit/plan/plan.md` lists the units: for each, its subject, the rows it
closes with their programs, and what it needs built first. `audit/` holds
what the plan cites (the maps `a1` to `a7`, `decisions/decisions.md`, the
reviews `s1` to `s3`, `owed.md`).

You are the session of one unit; the first message names it.

- A unit closes every row the plan gives it. A row is closed when its
  program passes and stands in `tests/` (`tests/CLAUDE.md`).
- A defect you meet is fixed at its cause, where you meet it, in a commit
  of its own with the program that shows it. No way around it is written.
  A fix is done when writing the defect again fails: by a type, a lint, or
  a line of the structure test.
- A rule of `language/` you must decide, you decide, and write the
  sentence. An `external` added is an assumption: give the counts of
  `sh model/rows.sh --count` before and after.
- Research the best known way to do a part before you design it, and
  design for every program that can be written, not for the library.
- Keep `scratchpad/foundation/unit-N.md` true as you go: what stands and
  what you are on.

Tests. While you work, run what your change concerns: the one test; the
structure test after you add or move a function or a table; `-- net=programs`
after a change every program passes through; `-- net=meetings pairs=all
NAME` on the programs or the folder you touch. The whole of the meetings
and the oracle over every program are not yours to run. When an item is
finished, run `compiler/check.sh` once.

Handing over. When an item is finished, push the branch, push it again as
`ready/<branch>`, and go on with the next item on the same branch:

    git push origin HEAD
    git push -f origin HEAD:refs/heads/ready/$(git rev-parse --abbrev-ref HEAD)

One session joins the `ready/` branches to `main`. Start each item with
`git fetch origin main && git merge origin/main`.

On the Mac, which is shared: `LUMINUS_THREADS=4 nice -n 10` on a net, one
build or test at a time, and no session of your own that builds or tests.
