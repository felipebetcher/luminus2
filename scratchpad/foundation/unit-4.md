# Unit 4: rule 5, what can be built

## Steps

1. **Positivity** (done, in the queue). `Self` under a `positive`
   argument of a declared former is LUS5004 (`positive.rs`); `Delayed`
   moved to `tests/inductive/positivity_errors.lus`, beside a `type` that
   holds itself through a `Trade`. The oracle needs nothing: its
   `Negative` operator writes `Self` left of an arrow, which a stricter
   positivity still refuses.

2. **The property** `Built` on the walk (`walk.rs`, new module
   `luminus_kernel/src/rules/built.rs`). Answer: `Yes`, `Never`, `Waits`
   (Kleene's three values). A `type` is a sum of products: its
   constructors joined by "either", the fields of each by "and". The
   walk today flattens the fields of every constructor into one join, so
   it gains one hook, `Property::either` (two constructors of a `type`
   together; default `join`, so the five properties answer as before),
   and walks a `type` constructor by constructor, a constructor of no
   field included. A field of any mark is read, an index never. Leaves:
   a `type` of no constructor `Never`; a sort, a function type, a row, a
   declared former `Yes`; a variable, a member declared ahead `Waits`; a
   `match` that waits, its branches with `across` (equal, or `Waits`).
   A `type` met again is `Never` (`cycle`): the least fixed point, exact
   in one pass since a Kleene function that gives `Yes` at `Waits` gives
   it at `Never`. The memo keeps it (`Kept::Built`).
   - Called by: `Check::built(type_) -> Built`, and
     `Check::constructors_built(node) -> Vec<Built>` for each constructor
     of a `type` at its arguments, and `Check::alone(type_) ->
     Option<u32>`: the one constructor that fits by its indices and is
     not `Never`. Used by 3 to 6 here, by 37 (records by branch), 39
     (niches) and 10 (copies, through the layout).

3. **Layout** (`layout.rs`): its `Built` and its shallow `built` go; it
   reads the property. Row a7.19, `memory/never_built_nested.lus`.

4. **A `match`** (`matching.rs`, `count.rs`): a constructor that fits and
   is never built counts as no constructor that fits, so a `match` that
   runs on a value not in the program is LUS4003 only where two that can
   be built fit; its branch is walked as one that never returns. A value
   in the program of a `type` with no tag (`needs_tag` false) is asked
   the same. Rows a7.3 `matching/one_buildable.lus`, a7.5
   `matching/tagless.lus`.

5. **An ended path** (`count.rs`, elaborator): a local bound where code
   runs whose type is `Never` ends the path (`never_returns`), so what the
   path leaves is excused; so does the end of a path whose value is of
   such a type. An empty body is a refutation where a value in scope is
   of such a type: the elaborator writes the `match` that refutes it, one
   nested `match` per field down to the `type` of no constructor
   (`proofs.md`, Contradiction, gains that line). `exit` and `Exited` of
   `effects.lus` into `tests/std`. Rows a7.4 `matching/path_ended.lus`,
   a2.10 `matching/match_ended.lus`.

6. **The search** (`tokens.rs`, `unify.rs`): a `tracked` value whose type
   leaves one constructor (`Check::alone`) is opened, by a statement that
   takes it apart in front, and a request of such a type is built with
   that constructor. Rows a5.1 `tokens/candidates_indexed.lus`, a5.3
   `tokens/build_indexed.lus`.

Each of 3 to 6 lands on its own once 2 has.

## Meets

Unit 8 (entries): programs follow its order of entries. Unit 17's rename
runs on this tip before a rebase over it. Unit 22: messages of LUS4003
stay as they are.
