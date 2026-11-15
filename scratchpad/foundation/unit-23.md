# Unit 23: numbers

One role for an operation of a number system, one reader of a number's
heads, and one key and one hook for what a block states it read
(`plan.md`, 23; `s1 f3`, `s1 f4`; decision 1.7).

## What stands on `main` and what changes

- `luminus_terms/src/form.rs`: `Known::Computed`, `Known::Interpreted`,
  `Known::FractionFunction` and `Known::FractionOrder` become one
  `Known::Operation { operation: Operation, of: Target }`, `of` the
  system: the `Natural`, the `Integer`, or the member `fraction` of a
  fraction type. `Operation` is one list (sum, difference, signed
  difference, negation, product, half, quotient, remainder, floored
  quotient, modulo, minimum, maximum, inverse, power of two, the two
  counts, `<=`, `<`). A variant carries a member only where a rule
  writes it: `<=` of the `Natural` its `Unit` and `Empty`, the signed
  difference its `Integer`, the product and the power of two the sum
  their equations are written with. Which check a role gets is read off
  the pair (operation, system), in one function: the equations of
  `known.rs` for what the `Natural` computes in binary, the reading at
  each run of constructors for the rest, as today.
- `NaturalOf`, `IntegerOf` and `BitsOf` are no operation of a system but
  views (decision 1.7, unit 29): they leave `Computed` as
  `Known::View { view, of }`, unchanged in meaning, for unit 29 to make
  general.
- The one reader is `reading.rs` (`read_number`), with a parameter
  `Reading::Linear | Reading::Whole`: `Linear` reads a product only by a
  closed factor, and an operation that would make an unknown with facts
  (truncated difference, half of the `Natural`, quotients, `depth`,
  `nodes`) as an atom; `Whole` is decided arithmetic as today.
  `arithmetic.rs` `linear` goes: `linear_one` reads both sides into one
  reader at `Linear` and compares the two polynomials. The sort is read
  off the head (a literal, a constructor of a system, an operation's
  `of`). This is what makes `Integer`, `Part` and `Rational` convert as
  one linear form (a7.14), the fraction types by the laws the block
  states it read, as decided arithmetic reads them.
- The cost row: the reader keeps what it read of a value at a sort. A
  suspension is keyed by its closure (instance, term, environment), so
  two occurrences of one interned term in one environment
  (`self(w1) + self(w1)`) are read once. This is sharing, not a
  shortcut (`Shortcuts`: "what is shared rather than answered"), so it
  has no switch. Measured: `power_of_two(K + x)` takes 1.4 s at 12,
  3.2 s at 14, 13.5 s at 16.
- `oracle/admit.rs` `Stated` and `rules/run.rs`: the six maps become
  the rules plus one map keyed by `(Stating, member named)`, and the six
  hooks `rule_read`, `number_read`, `literal_of_bits`, `rep_word`,
  `fraction`, `fraction_law` become `Run::stated(stating, block,
  member) -> Option<Term>`. `Stating` lives in `luminus_terms` beside
  `Known`, with `Known::stating() -> Option<(Stating, Target)>`, one
  function, so a role that names a member gets its key with no new map
  or hook. `content_of` stays: it asks a writer to build a value, not
  for a mention. The elaborator answers from one index of the roles it
  sees by the member each names (`elaboration.rs`), in place of the
  per-hook lookups by role.
- The rules of numbers, lists and arrays leave `rules/typing.rs` for
  `numbers.rs` and `cells.rs` (`s1`, smaller points), moved as they are.

## Shapes others call

- `Known::Operation { operation, of }` and `Operation` (units 28, 29,
  30, 43 read operations by it).
- `Check::read_number(reader, value, sort)` with `Reading` on the
  reader: the one reader (28, 29).
- `Run::stated(Stating, &Arc<Block>, Member)` and `Stating` (unit 9's
  `Known::StaticAddress`, if it names a member, adds a `Stating`
  variant and nothing else).

## Steps, each landed alone

1. The rules of numbers and lists move out of `typing.rs` (first, since
   unit 37 works in that file).
2. The cost row, with `library/programs/power_of_two_read_once.lus` in
   `tests/arithmetic/`.
3. One key and one hook.
4. `Known::Operation` in place of the three enums.
5. One reader; rows a7.14 (`number_systems.lus`), a3.9 and a6.5 (the
   roles read by `number_systems.lus` and `s1`'s `integer_sum` and
   `negation`), into `tests/literals/`.

The library already carries `#[role]` on each operation (unit 17), so
no library change is expected.
