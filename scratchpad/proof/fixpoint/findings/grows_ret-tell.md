# `grows_ret` misses a premise: the group a body returns to has no outcome yet

- Statement: `grows_ret` (fixpoint/Ret.v).
- Counterexample: `grows_ret_fails`
  (fixpoint/lemmas/RetCounterexamples.v). A well-formed state, for every
  language: a frame `[1]` that has answered `Ok 0`, and a task in it
  that returns `Ok 1` to the frame's body. The return writes the
  frame's outcome over the one it held (`with_main`, `back_to`), and
  the item `IMain [1] (Answered (Ok 0)) []` is covered no more.
- Cause: 1, a state the engine never reaches. A group's body is one
  task, and it ends where it returns; `well_formed` does not say so.
- Fix proposed: the premise `body_unanswered` (fixpoint/Ret.v): the
  group a returning task's top frame names has no outcome yet, or has
  failed. With it `grows_ret_given` is proved. The search checks the
  premise on every state it reaches (`body_unanswered`, search/holes.ml):
  it holds on 8,105 checks. The engine does not change; `well_formed`
  may take the premise as a part of its own.
