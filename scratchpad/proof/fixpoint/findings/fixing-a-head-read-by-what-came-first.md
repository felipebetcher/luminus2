# Fixing: a class's head read by the value of it told first

- Track: waits (`explore/necessary-waits`).
- Cause 16 of `../FINDINGS.md`.
- Covers the first case of `reads_see_the_closure-waits.md`: `heads_in`
  keeps a head once, with the number of parts of the first value of it
  the class lists, so `HeadOf` reads `h()` or `h(h())` by the order told.
