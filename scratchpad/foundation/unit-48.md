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
   contents(numbers(vs))`. It passes as a program of its own
   (`b` in `tests/memory/zz_scratch.lus`, a scratch file not to commit),
   with `vs = [7, ..take(3, values)]` and `long: length(numbers(values)) ==
   3`; inside the decider it fails. Next: print the failure of that part
   (its condition `length(numbers(vs)) == 4`, read through
   `length_of_take_is_count`, is the likely one) and compare the
   hypotheses the decider passes with the scratch program's.
2. **`raw` (`Array(Byte, 2)` over a stretch)**: LUS2002 "cannot infer"
   at its hole, from the `Byte` read by `nth`; not traced.
3. **LUS9003 in `numbers_read_as_cells`** (`bytes.lus`, `past: ... = _`):
   `call_node` refits `scalar_word(kind, rep(got.value))` met in a branch
   where `layout(T)` was split by generalization, where `rep(got.value) :
   Rep(layout(T))` fits `ScalarRep(kind)` only by the split's equation.
   The goal over the generalized value is not typed there: `generalized`
   (`cases.rs`) should not take a value over whose motive does not type,
   as Lean's `generalize` refuses ("motive is not type correct"). Not
   fixed yet.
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
