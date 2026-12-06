# Evaluation

The state of one check and the machine of evaluation: from a term and
an environment to a value, one loop over a stack of its own.

- Nothing of evaluation nests on the stack of the thread. What waits
  for a value is pushed as a `Pending` and the loop goes on
  (`machine.rs`); a rule written as a call back into the machine makes
  the depth of a value the depth of the thread's stack.
- `opening.rs` runs the machine, and a turn of the machine runs it
  again only through `nested` (`argument`). The tidy reads a cycle of
  calls within one module only, so it does not see a cycle across the
  modules of this folder: a call from a turn into a function that runs
  the machine is a nested run, and goes through `nested`.
