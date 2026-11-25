# Fixing: whether a group runs its own equation follows the order

Session: the one that fixed A7 (`fix/engine-model-defects`), taking this
over from the order track, which now leaves E2 to it. It is built after
`fixing-an-equation-run-that-asks.md` lands, on its `kept_write`.

Covers `alike_steps_alike-kept-marks.md` (E2, a group's own step).

## What E2 needs of the equation's frame

- **Which layer a run writes into.** The layer of the group whose own
  layer posted the equation (`posted_here`), at the step that accepts,
  every `kept_write` at once, as now. Nothing a run keeps is written into
  a group around it or inside it. Two groups on one chain may each run
  their own copy of one equation at once; each copy's frame is its own,
  and the mechanism must not assume one run of an equation per chain.
- **When a group runs its own copy.** Where its own layer joins the two
  classes, whatever the layers around hold, as a group runs the actions
  its own layer posts (cause 25). A tell is kept in the group's own
  layer even where its view holds it already, and meets the classes as
  that layer joins them. So an attempt that told both sides of an
  equation runs its copy in every order, whether its frame told them
  first or not; an attempt that told neither never runs one, and reads
  its frame's run through its chain. A copy's run reads its own view,
  which holds more than the frame's, so it may accept where the frame's
  waits.
- **What this asks of the waits track's fix.** That a kept write is
  found through the frames of the run it belongs to (as it says), never
  by the equation's two values alone, so two copies keep two frames;
  and that a run's end does not read whether another copy of its
  equation ran.

## WT3, in the same pass (`equation_law-search.md`)

The law's first clause, that an equation ends alike for any members of
its two classes, is restated for members that are values. A hole is a
member only where the engine hands one (`meet`: a class with a value
that waits and no head meets its least hole), and an equation with a
hole member is that hole told the other side: it reads nothing of the
hole. The checker's conversion keeps this as it stands: where it
requires (`Holes::Require`), a hole at a head is given to `Unify` and
not read; where it tests (`Holes::Wait`), it reads the hole's head and
waits (`luminus_checker/src/convert.rs`). The law reads no absence.
`holds_task_here` then holds an equation task with a hole member only by
a task of its group with the same hole member. The waits track's fix
keeps the law's `runs_to` running what the engine runs; this pass only
narrows the clause and adds the case of a hole member.

## EQ2 and EQ3, in the same pass: an asking run read by its top frame

The pair check breaks at `Ask` on EQ2 and EQ3. A run that asks a
question has the question's frames above its `EquationOf`, and every
reader but `keeping` finds the run by the top frame alone: `alike`
(`joined_by`), the settling of `TwoHeads`, the premise of
`one_head_parts_one`, the search's key of a state. So a run partway
through a question is read as a plain task, which a state with the same
run further on does not hold. The fix: one reading of the equation a
task's frames run, under the frames of the questions it asks, which
every reader uses.
