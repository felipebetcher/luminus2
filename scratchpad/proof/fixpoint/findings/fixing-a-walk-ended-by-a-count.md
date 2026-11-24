# Fixing: a walk whose answer follows the count that ends it

- Track: waits (`explore/necessary-waits`).
- Cause 10 of `../FINDINGS.md`.
- Covers the second case of `reads_see_the_closure-waits.md`:
  `value_settled` walks down with a fuel counted on the values of every
  group, so a walk that meets its class again settles where that count
  says.
