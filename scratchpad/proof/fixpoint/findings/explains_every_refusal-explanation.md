# explains_every_refusal: a refused run whose explanation has no root

- Statement: `explains_every_refusal` (`necessary/Explanation.v`).
- It changes the engine. A missing premise would not fix it: both
  counterexamples are runs the search reaches.

## EX1: two conflicts, each resting on the other

- Counterexample: the program EX1 of `search/holes.sh`. Block 0's try
  tells facts 5 and 6 (each can be told only once) the value 1. It then
  posts an action at 60 that reads 6 at least 1 and tells 5 = 2, and one
  at 61 that reads 5 at least 1 and tells 6 = 2. The search printed:

  ```
  BROKEN roots_order_free, in EX1. ...
    roots: clash 5 at -,60
    roots:
    roots: clash 6 at -,61
  BROKEN explains_every_refusal, in EX1. ...
  ```

  In the order where both reads come before both tells, each tell clashes.
  Clash 5's sources name `ReadOf 6`, and 6 met clash 6. Clash 6's sources
  name `ReadOf 5`, and 5 met clash 5. `read_through` reads each name as
  `AfterConflict` of the other, so neither conflict is a root. The block
  is refused when running, but the explanation ends with no root. In the
  other two orders, the second read waits for ever on what the first
  conflict met. Only one conflict is met there, and it is the root. So
  the roots are clash 5, clash 6 or none, depending on the order.
- Cause: new. Once two runs each read what the other later met, the
  "rests on" relation can hold a cycle. Whether the second conflict is
  met at all depends on whether its read came before the first conflict
  or after it.
- Fix proposed: a root is a conflict whose rests-on chain comes back to
  it: every conflict it rests on rests on it in turn, so it lies in a
  terminal strongly connected component of "rests on". Then every
  explanation that holds a conflict has a root, and EX1 has one in every
  order. This does not make the roots the same in every order: which
  conflicts are met at all still depends on whether a read came before a
  conflict or after it. `roots_order_free` needs that settled too.

## EX2: a rule's own refusal is the engine's

- Counterexample: the program EX2 of `search/holes.sh`. Block 0's rule
  refuses with the value 0 (`refuse 0`, as `asks` and `settled_at` do)
  and meets no conflict. `taken_back` is `Value 0`, so the verdict is
  `Refused taken_back` both running and explaining, with no conflict
  anywhere. The search counts it as a second failure of
  `explains_every_refusal`.
- Cause: new. The engine's own refusal is a value of the language, so a
  rule can give it.
- Fix proposed: the engine refuses with a result no rule can give, for
  example a constructor of `result` of its own, and the statement reads
  that.
