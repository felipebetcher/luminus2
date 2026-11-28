# Unit 48: the rest of `Valid`

Branch `unit/48-rest-of-valid-3`. Open: rows a6.25, a6.26, a6.27 and
`rep_of_pack` are on `main`; row a6.31, the two lemma roles of the stretch
and the things found below are left. The branch holds work toward a6.31
that does not pass yet (`judgments/plain`, `memory/valid` fail).

## What the branch holds

- **`map` in the prelude** with its rules, each proved in the language:
  `length_of_map_is_length`, `take_of_map_is_map_of_take`,
  `window_of_map_is_map_of_window` (`take(k, drop(j, map(f, xs)))`), and
  the same two through `contents`, `take_of_contents_of_map`,
  `window_of_contents_of_map`. `Content` and `contents` are written
  before `take` and `drop`, as `map` is, so that the rules end. A role
  `map` and a role `nth`.
- **`numbers` is `map(function (value) { number(n = value) }, values)`**
  (`bytes.lus`).
- **A rule with a condition**, `taking_one_is_first`: `take(1, items)` is
  `[nth(items, 0, inside)]` where `0 < length(items)`.
- **`valid.rs`**: the stretch is read by those rules, with no lemma. An
  integer across the bytes written and the stretch is `from_numbers` of
  the numbers written, then `take(k, drop(j, values))`; its word is proved
  through two parts, the window is `contents(numbers(vs))` and
  `contents(fixed_integer_bytes(x))` is `contents(numbers(vs))`, each
  given to the word's equation. A `Byte` of the stretch is
  `number(n = nth(drop(j, values), 0, inside))`. `numbers_of` reads the
  stretch as `contents(map(each, values))` converting with
  `numbers(values)`; `Bytes::of` reads through an `append` whose left part
  is spent. `stretch_scalar` and the roles `numbers_at_read_as_integer`,
  `number_at`, `number_at_reads_as_byte` are gone, with their lemmas.
- **`equality.rs`, `written_calls`**: a call written around a call whose
  head has a rule with a condition is a node too (post-order), so an
  instance on the inner call is carried up by congruence (`contents(..)`
  of `fixed_integer_bytes(..)`). **`call_node`**: a binder whose type is
  not found yet (a lambda written as a member of its own before its
  statement ends) makes the call a leaf; it gave LUS9003 before.
- Row a6.31's program, `prefixed`, in `tests/memory/valid.lus`.

## What is left, and what I know of each

1. **`prefixed` and the `Plain` instances fail on part B** of the word:
   `contents(fixed_integer_bytes(from_numbers(s, w, vs))) ==
   contents(numbers(vs))`, `vs = [7, ..take(3, values)]`. The decider's
   part answers `Fails`; the same equation passes as a program of its
   own, with part A among the hypotheses too (`b` and `ba` in
   `unit-48-scratch.lus` beside this file: copy it to `tests/memory/` to
   run it, and never commit it there). So what differs is how a part is
   asked inside the decider (its `Within`, the budget of the one search,
   or no stage of cases for a part), most likely the condition of
   `numbers_are_integer_bytes`, `length(numbers(vs)) == 4`, which needs
   `length_of_take_is_count` under it. Asking that count first as a
   part of its own (`length(numbers(vs)) == size`) made the closed reads
   fail too (eight "not read"), so that part was built wrong; it is not
   on the branch. Next: print the failure of part B's condition inside
   the decider, and compare its hypotheses with the scratch program's.
   Expected meanwhile: `whole` in the scratch file fails, since the
   closure does not compute `contents` over a class that holds a
   constructor; that is why part B is a part.
2. **`raw` (`Array(Byte, 2)` over a stretch)**: LUS2002 "cannot infer"
   at its hole, from the `Byte` read by `nth`; not traced.
3. **LUS9003 in `numbers_read_as_cells`** (`bytes.lus`, `past: ... = _`,
   reached by `judgments/plain`): `call_node` (`equality.rs`) refits
   `scalar_word(kind, rep(got.value))`, a call met where `kind` is of a
   branch on `layout(T)`, where `rep(got.value) : Rep(layout(T))` fits
   `ScalarRep(kind)` only by the branch's refinement. `over_variable`
   (`writer/proof.rs`) now types every type it reads over a variable
   again (it did only where the two types differed), which is right
   (`Reads(s, rep(v), ..)` is not typed) but did not remove this fault,
   so the call comes from elsewhere. Next: a backtrace at the refusal
   of `give_fitted` in `call_node`, past the frames of `intern`, to see
   who interns a value of a branch out of it.
4. **A defect of conversion older than this unit**:
   `at < length(contents(tail)) + 1`, in a branch where `at` is
   `.Successor(at1)`, does not convert with `at1 < length(contents(tail))`
   (same atom), and the tunings net says the report differs where a
   function computed in binary answers by its definition: an answer that
   depends on the tuning. Program:
   ```
   ruled_same = function (values: List(u8), at: Natural, inside: at < length(contents(values))) -> Unit {
       match values { .Nil { .() } .Prepend(_, tail) {
           match at { .Zero { .() } .Successor(at1) { again: at1 < length(contents(tail)) = inside; .() } } } }
   };
   ```
   With no rule on the atom (`length(values)`) it passes. Run it with
   `tunings=all` to see the difference.
5. The coordinator's items 2 to 5 (the `.Reflexivity` in `array`, nested
   splits, the measure of the cases with written calls, `Bounded` of a
   ghost array and `Kept` of numbers no closed value gives): not started.

## Answers so far

- **Is `numbers` a map by what it is?** Yes: one byte for each number, in
  order, is the definition of a map, and so every program that reasons
  about `numbers` gains the rules of `map`, a window and a length at a
  time. `contents` is a map by what it is too, but stays its own
  definition: as a map its rule of `replicate` would be a rule on `map`
  whose right side applies `each`, which the order of ending does not
  show to end, and `take` moved inside a map and `replicate` moved
  through one meet at `take(k, map(f, replicate(n, x)))`, which joins
  only by truncated arithmetic, which conversion does not do. So the
  rules through `contents` are stated of `contents(map(..))`.
- **A `drop` alone is not moved inside a map**: `content_at(drop(n, c), i)`
  is read as `content_at(c, n + i)` with no condition, and `content_at`
  of a map has no reading, so the two do not join. A window
  (`take(k, drop(j, ..))`) overlaps no rule and ends; it is the form
  `Reads` asks.
- **"A rule is stated in the file of its head"** protects conversion: two
  modules that know nothing of each other cannot state rules whose left
  sides meet, so every critical pair is checked where one of the two can
  change. For a rule with a condition, which is asked neither to end nor
  to join, it protects only that the rules on a head are in one file. It
  did not stand in the way once `numbers` is a map: every rule needed is
  on a head of the prelude, stated there.

## Counts

`sh model/rows.sh --count`: not changed by the branch (no `external`
added); to be run again before the landing.
