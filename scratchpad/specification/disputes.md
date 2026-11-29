# Disputes

Verdicts of the theory the text does not settle. Each has both readings;
no program states one.

- **A rule of a goal whose head no decider reads.** theory.md, Rules of a
  goal: "a goal (Decided holes) that matches `G`, where the decider of its
  head does not prove it, is proved by the lemma", and "any other goal, as
  `Filled(v)`, is a rule of a goal". With `external Sorted: function
  (items: List(u64)) -> proposition Type;` declared by the program and a
  lemma `sorted_merge: ... -> Gives(Sorted(merge(a, b)))` in its file, is a
  hole `_` of `Sorted(merge(x, y))` a goal the rule proves?
  - Yes: "any other goal" is any type a hole is asked at, and the program
    may state rules of a goal for its own formers as the library does for
    `Filled`, `Full` and `Valid`. The hole is accepted.
  - No: a goal is a type some procedure of Decided holes reads (the goal
    forms, the judgments, the forms of bytes), and a rule only extends a
    decider that exists. The hole is LUS2002, which the compiler says.
  Every head the text gives (`Full`, `Filled`, `FilledCells`, `Valid`) is
  of the library, and a rule stands in the file of its head, so on the
  second reading no program can state a rule of a goal at all.
