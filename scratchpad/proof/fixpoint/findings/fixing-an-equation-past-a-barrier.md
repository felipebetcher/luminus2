# Fixing: the law of an equation stops at a read at a barrier, where the engine goes on

- Track: waits (`explore/necessary-waits`).
- Cause: new. The engine answers a read at a barrier inside an
  equation's run (a fact read whole, a settled value, the head of a class
  of `Other` values) by a freeze and runs on, while `runs_to` ends there
  `Waiting`, so no clause of `equation_law` binds what the run does
  after. The search's WQ1: an equation that reads such a head and then
  takes two values as one where their numbers sum to at most 4 is lawful
  as the law stands, and the program ends refused in some orders and
  answering 0 in others.
- The fix: `runs_to` reads such a read as the engine answers it, by the
  value the view froze (`frozen_on`, one rule with the engine's
  `answered`), and waits where nothing is frozen yet; the law's `rises`
  clause keeps what is frozen. The answer "not proved", which a barrier
  gives with no record, is not given to an equation's run: it waits
  there. Only `runs_to`, the `rises` clause, `answered` and `reads_open`
  change; the restatement of the first clause (`fixing-layer-share-read.md`)
  is not touched.
