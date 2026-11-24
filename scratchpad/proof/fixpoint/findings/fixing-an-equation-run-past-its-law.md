# Fixing: an equation's run steps verbs its law does not read

- Track: waits (`explore/necessary-waits`).
- Cause 3 of `../FINDINGS.md`: an equation task partway writes past its
  frame.
- Covers `alike_steps_alike` for `Ask`, `Require` and `Post` in an
  equation's run. The search's EQ1, with `PAIRS=1`: the equation of
  `checked(1)` and `checked(2)` requires question 71. In one reached
  state the task stands at its `require`; in an alike one it has ended,
  and the state holds it by its classes alone. The first steps and
  starts the check `ask [71]`, which no run of the second makes. `Ask`
  starts a rule's run whose stack no longer has the equation on top, and
  `Post` posts in the group.
- The fix: an equation's run steps the verbs its law reads (`runs_to`:
  `Ret`, `HeadOf`, `Tell`, `MakeHole`) and waits at any other, as
  `runs_to` ends there `Waiting`; a run that waits so is stuck, and the
  barrier refuses its group.
