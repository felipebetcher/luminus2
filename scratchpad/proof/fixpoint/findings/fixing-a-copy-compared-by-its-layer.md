# Fixing: a copy set aside compared by its layer, where alike reads views

- Track: classes (`explore/necessary-classes`).
- Covers `alike_steps_alike-barrier-given-back.md` (TB1, the barrier's
  step). Of a pair of reached states `alike` takes as one, the attempt
  the trial sets aside met a class through `wrap(...)` in one and through
  `List(List(?q))` in the other, so its own layer holds different
  equations while every view agrees. `saved_alike` compares a copy's
  equations layer by layer.
- The fix: `alike` reads a copy's classes as it gives them back, its
  layer and those set aside around it over the view of the trial's frame.
