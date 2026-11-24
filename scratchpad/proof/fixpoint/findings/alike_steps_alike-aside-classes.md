# `alike_steps_alike`: a copy a trial sets aside is compared in its lists' order

**Statement.** `alike_steps_alike` (`EngineStatements.v`).

**Counterexample.** The search's TB1, `./holes.sh TB1`. The block's frame
`[10;0;1]` holds an attempt `[6;10;0;1]` whose layer has four equations,
and a choice. Reversing every list of the state gives a state `alike`
takes as one with it. The barrier opens the choice's trial in both, and
the trial sets the attempt aside as it stands: in one copy its equations
are in one order, in the other reversed. `saved_alike` compares the
groups of a copy by equality, so the two states the step reaches are
not alike. The search printed:

    BROKEN alike_steps_alike (every list reversed), in TB1. ...
      -- a step:
        group [5;10;0;1] up [10;0;1] trial [50 ...] main - binds  made 0
        group [6;10;0;1] up [5;10;0;1] frame main - binds ?0[0 2]=?0[600 0], (7 ?0[0 2])=(7 ?0[600 0]), ...
      reversed, its steps:
        group [6;10;0;1] up [5;10;0;1] frame main - binds ?0[0 0]=(7 (7 ?0[600 0])), ?0[600 0]=3, ...

**Cause.** New: `alike` reads the state's groups and tasks with their
lists as sets (`group_alike`, `task_alike`), and a copy set aside with
every list in the order it was told. The step copies a group as it
stands, so the order of a layer reaches the comparison. No earlier
program set aside a group whose own lists held two entries.
