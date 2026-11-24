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
