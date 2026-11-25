# Fixing: one error for the whole run, and a question's run with no place

- Track: explanation (`explore/necessary-explanation`).
- Covers T5's two items to bring back (`scratchpad/kernel-on-machine/MIGRATION.md`
  on `explore/engine-rust`).
  - The explanation's roots are the run's, not a block's: two refused
    blocks get one error, and a member the elaboration needs reported on
    its own has no error of its own.
  - Only an action's run has a place, so the checker's errors, which come
    from questions, are ordered by structure and not by the source.
- The fix:
  - Each block has its own error, from the conflicts of its own work.
  - An explained group that kept a conflict ends refused once its work
    settles, as running would have failed it. Without this, a block that
    met a conflict leaves while explaining and a block reading its facts
    answers, which refuses as stuck while running.
  - A run's place is that of the innermost question or action it runs
    that the language places.
