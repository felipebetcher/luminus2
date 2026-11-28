# Unit 35: the facts of tokens and apartness

## Rows and where each stands

| Row | Program | Today |
|---|---|---|
| a4.1 | `a4/m2/address_bound.lus` | closed (part 1) |
| a5.18 | `a5/m2/checker_facts.lus` | closed (part 3): its two holes are the first two of `tests/tokens/what_the_checker_knows.lus` |
| a6.21 | two cells of one array apart, below | LUS3001: no law reads `at_cell` apart (part 4) |

The program of a6.21:

```
(Pointer, at_cell) = std.memory;
cells = function (n: Natural, at: Pointer(Array(u64, n)), i: Natural, j: Natural,
                  first: i < n, second: j < n, differ: i != j)
    -> Not(Equal(at_cell(at, i), at_cell(at, j))) { _ };
```

## Parts, each landing alone

1. `Bounded` of a `Pointer` in hand (a4.1): landed.
2. The look in the kernel (`luminus_kernel`, `looks.rs`; `language/tokens.md`,
   A look): landed.
3. The facts of tokens (a5.18): `token_facts.rs` (elaborator), whose top
   says the design: a fact is an instance at a term a decided procedure
   reads, found by one lookup in the scope's index (`unify.rs`, `by_root`
   and `by_term`); the closure's facts in the rounds of the rules with a
   condition. Its cost is held by `luminus_cli/tests/depth.rs`,
   `a_fact_of_tokens_costs_the_tokens_its_hole_reads`.
4. The laws of apartness (a6.21), below.

## Part 4, the laws of apartness (a6.21): not started

- `memory.lus` gains `offsets_apart`: two ranges of one array at one count
  and two starts are two addresses. Premises `sized: 0 < size(T)`,
  `i + k <= n`, `j + k <= n`, `i != j`. Proved in the language: from
  `Equal` of the two ranges, `address_offset` of each gives
  `address(at) + i * size(T) == address(at) + j * size(T)` (congruence
  through `address`), the arithmetic drops `address(at)`, and
  `natural_positive_factor_cancels_from_equality` (prelude) gives `i == j`.
  Two cells follow through `at_cell`, a `retype` of a range of one, by
  `address_retype`. No new `external`.
- `addresses::relation` (elaborator) stays the one place that tells two
  addresses apart. Where it answers `Apart` for two cells or two ranges
  under one prefix, the decider of `Equal` at a `Pointer` type, which the
  driver opened as `Not(Equal(p, q))`, writes the law: `offsets_apart`
  with the premises `relation` decided by the arithmetic. One more
  reading of `relation`, no second decider.
- The program above goes into `tests/memory/`, with every pair of the
  meetings run on it.

## Model

`model/README.md` holds, with the look, a row of "The forms the checker
has built in" that owes `look_earlier`: for a move `R ⊢ |={E}=> R ∗ P`
with `P` persistent, `R ∗ (□ P -∗ R -∗ WP e @ E {{ Φ }}) ⊢ WP e @ E {{ Φ }}`.
It is short given `fupd_wp`, the frame rule and that the reading of a
value of class `ghost` or `free` is persistent. `sh model/rows.sh --count`
does not count that table: 379 externals and 49 owed, before and after the
look and the facts (the five facts were externals with their rows already).
