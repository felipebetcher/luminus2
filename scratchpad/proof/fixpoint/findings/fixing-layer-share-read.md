# Fixing: a step reads a layer's own share where `alike` reads the view

Session: the one that fixed A7 (`fix/engine-model-defects`), taking this
over from the order track, which now leaves E2 to it.

Covers `alike_steps_alike-kept-marks.md`: keeping a group marks the holes
its own layer made (`kept_marks`), where `alike` reads the holes made by
the view. It also covers the cost of the search's pair check on E2, which
runs past a minute.
