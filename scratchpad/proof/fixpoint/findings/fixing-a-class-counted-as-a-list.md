# Fixing: a class read by how many values its list holds

- Track: classes (`explore/necessary-classes`).
- New cause: a class is a set, and `class_in` lists it with a value
  once for each equation of a round that reaches it. `holds_more` reads
  how many values two such lists hold, so a group inside that holds a
  value the view's class lacks can count the same, and a tell meets the
  class there not at all.
- Covers `one_head_parts_one-holds_more-classes.md` (the search's HM1),
  with `propagation_ends_alike` and `completeness` there.
