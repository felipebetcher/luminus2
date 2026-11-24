# Fixing: an equation's run that asks, tells a fact or posts

- Track: waits (`explore/necessary-waits`).
- Cause 3 of `../FINDINGS.md`, with the frame of cause 25 (`kept_write`).
- Replaces the fix that made such a run wait for ever: the language's
  equation is the checker's conversion, whose evaluation waits on the
  answers of questions and which tells level facts and posts `Unify`
  (`luminus_checker`, `evaluate.rs`, `features/conversion.rs`).
- The fix extends `kept_write` alone: a fact told, an action posted and
  a decision are kept in the equation's frame until it accepts, as its
  tells are, and dropped where it rejects. A write finds the frame
  through the frames of the questions the run asks, so a rule asked
  from an equation's run keeps its writes there too. What would open a
  task or a group outside the run (a check, an attempt, a round) waits.
  The law's `runs_to` runs what the engine runs.
- Where the run lives, and whether a group runs an equation its view
  holds, is `fixing-layer-share-read.md`'s; this fix does not touch it.
