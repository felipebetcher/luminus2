# Unit 35: the facts of tokens and apartness

## Rows and where each stands

| Row | Program | Today |
|---|---|---|
| a4.1 | `a4/m2/address_bound.lus` | closed (part 1) |
| a5.18 | `a5/m2/checker_facts.lus` | closed (part 3, landed): its two holes are the first two of `tests/tokens/what_the_checker_knows.lus` |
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
3. The facts of tokens (a5.18): landed. `token_facts.rs` (elaborator),
   whose top says the design: a fact is an instance at a term a decided procedure
   reads, found by one lookup in the scope's index (`unify.rs`, `by_root`
   and `by_term`); the closure's facts in the rounds of the rules with a
   condition. Its cost is held by `luminus_cli/tests/depth.rs`,
   `a_fact_of_tokens_costs_the_tokens_its_hole_reads`. The facts read an
   address through the one reader, `tokens::at_address`, as it stands, and
   in a loop a goal waits on a part of the head an access holds
   (`token_facts.rs`, In a loop).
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

Both lemmas check today as written below, over the library of `main`
(the imports at the top; `offsets_apart` and `cells_apart` go into
`memory.lus`):

```
(Pointer, at_offset, at_cell, address, address_offset, address_retype, size) = std.memory;

offsets_apart = function (T: linear Type = _, n: Natural = _, at: Pointer(Array(T, n)), i: Natural, j: Natural, k: Natural,
    sized: 0 < size(T), first: i + k <= n, second: j + k <= n, differ: i != j)
    -> Not(Equal(at_offset(at, i, count = k), at_offset(at, j, count = k))) {
    function (same) {
        left = address_offset(at, i, k, first);
        right = address_offset(at, j, k, second);
        numbers: address(at = at_offset(at, i, count = k)) == address(at = at_offset(at, j, count = k)) = _;
        products: i * size(T) == j * size(T) = _;
        equal: i == j = natural_positive_factor_cancels_from_equality(i, b = j, size(T), products, sized);
        differ(equal)
    }
};

cells_apart = function (T: linear Type = _, n: Natural = _, at: Pointer(Array(T, n)), i: Natural, j: Natural,
    sized: 0 < size(T), first: i < n, second: j < n, differ: i != j)
    -> Not(Equal(at_cell(at, i), at_cell(at, j))) {
    function (same) {
        left = address_offset(at, i, 1, _);
        right = address_offset(at, j, 1, _);
        left_cell = address_retype(T, at_offset(at, i, count = 1), _);
        right_cell = address_retype(T, at_offset(at, j, count = 1), _);
        numbers: Equal(address(at = at_cell(at, i)), address(at = at_cell(at, j))) = congruence(function (p: Pointer(T)) -> u64 { address(at = p) }, same);
        products: i * size(T) == j * size(T) = _;
        equal: i == j = natural_positive_factor_cancels_from_equality(i, b = j, size(T), products, sized);
        differ(equal)
    }
};


cells = function (n: Natural, at: Pointer(Array(u64, n)), i: Natural, j: Natural,
                  first: i < n, second: j < n, differ: i != j)
    -> Not(Equal(at_cell(at, i), at_cell(at, j))) { cells_apart(at, i, j, _, first, second, differ) };
```

A defect met there, not fixed: in `cells_apart`, the hole
`numbers: address(at = at_cell(at, i)) == address(at = at_cell(at, j)) = _`
fails (LUS3001) under `same: Equal(at_cell(at, i), at_cell(at, j))`, so the
proof above writes the congruence by hand, which is a way around it and is
not to land. The same hole with `at_offset` in the place of `at_cell`
passes (`offsets_apart`). The difference is that `at_cell` is a ghost
function that unfolds to `retype(T, at_offset(at, i), fits = ..)`: the
cause is to be found in how decided equality reads the sides of `same`
and of the goal, read at `u64` through its view, before part 4 builds
on it.

## Model

`model/README.md` holds, with the look, a row of "The forms the checker
has built in" that owes `look_earlier`: for a move `R ⊢ |={E}=> R ∗ P`
with `P` persistent, `R ∗ (□ P -∗ R -∗ WP e @ E {{ Φ }}) ⊢ WP e @ E {{ Φ }}`.
It is short given `fupd_wp`, the frame rule and that the reading of a
value of class `ghost` or `free` is persistent. `sh model/rows.sh --count`
does not count that table: 379 externals and 49 owed, before and after the
look and the facts (the five facts were externals with their rows already).
