# Unit 35: the facts of tokens and apartness

## Rows and where each stands

| Row | Program | Today |
|---|---|---|
| a4.1 | `a4/m2/address_bound.lus` | closed (part 1) |
| a5.18 | `a5/m2/checker_facts.lus` | LUS3001 at both holes: no fact is stated (part 3) |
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
   A look): landed with no caller in the elaborator. It replaced
   `Given::looked`; the oracle gained `DoubleLook` and `UnheldToken`.
3. The facts of tokens (a5.18), below.
4. The laws of apartness (a6.21), below.

## Part 3, the facts of tokens: the design

The branch `unit/35-whole` holds the first attempt (triggers that scan the
accesses in scope; `token_facts.rs`, `of_atoms` and `of_addresses`). It
does not pass: `memory/bytes.lus` and `memory/index_record.lus` do not end,
since every question the closure asks pays the accesses in scope squared,
and `memory/locals.lus` fails, since a pair was formed of one token seen
twice. Its `fact_of`, `held`, `together`, the five roles in `roles.rs` and
`definition.rs`, the `#[role(..)]` of `memory.lus`, `index::spent_before`,
`Check::looked_in_hand` and `tests/tokens/what_the_checker_knows.lus` are
kept. The scans are replaced by this:

**A fact is an instance at a node.** Each fact speaks of a token through
a term its type holds: `placed` and `apart` through its address,
`bounded` and `below_frozen` through its part, `agree` through its
content. The two decided procedures read values into the nodes of a
reader (`equality.rs`, `Reader`): the closure the sides of its equations,
the arithmetic its atoms. The facts are instances matched at those nodes
in the rounds the rules with a condition already run (`conditional.rs`,
`instances`), each tried once by its role and the places of its tokens,
given to the closure by `equality::given` and to the arithmetic as a
hypothesis (`Steps::made`). The kernel's tree does not hold them: the
pattern is a token held, not a term shape, so the index is the scope's.

**The index.** `Hypotheses` (`unify.rs`) keeps each token by the root of
its address (`by_root`, as today) and each access by the head of its part
and of its content (`by_term`, keyed as `by_side` keys a side of an
equation, `side_of`). A node looks up its own key: O(1) and the accesses
under it.

- a node at a `Pointer` type: the accesses at it give `placed`; two whose
  addresses are nodes of one class give `apart`, a difference of two
  sides of one class, so the contradiction where their parts sum above 1;
  two at one address give `agree`.
- a node that is the part of an access: `bounded`, and `below_frozen`
  with each `Frozen` at its address.
- a node that is the content of an access: `agree` with each other access
  at its address.

Cost: per node read, one lookup and the accesses under its key; pairs only
within one class. A hole that reads no term a token holds pays one lookup
per node, whatever the tokens in scope. A test in counts holds it: a
scope of `n` accesses and a hole that reads none of their terms costs the
same steps at `n` and at `2n`.

**Two tokens are two** where neither place holds the other, the relation
the kernel's look asks (`replay/uses.rs`, `within`, LookedTwice), and each
is the local that stands for its origin. The kernel refuses one token at
two binders and a token with a field of it (`tests/tokens/looks.lus`,
`twice` and `inside`); the oracle's `DoubleLook` writes the first.

The new `token_facts.rs` is on the branch `unit/35-facts`.

## Part 4, the laws of apartness (a6.21): not started

`offsets_apart` in `memory.lus`, proved in the language from
`address_offset` and `address_retype`, with
`natural_positive_factor_cancels_from_equality` for its last step; and in
`addresses::relation` (elaborator), the law that proves two steps apart,
which the decider of `Equal` at a `Pointer` writes where `relation`
answers `Apart` under a common prefix: one more reading of `relation`,
no second decider. No new `external`.

## Model

`model/README.md` gains, with the look, a row of "The forms the checker
has built in" that owes `look_earlier`: for a move `R ⊢ |={E}=> R ∗ P`
with `P` persistent, `R ∗ (□ P -∗ R -∗ WP e @ E {{ Φ }}) ⊢ WP e @ E {{ Φ }}`.
It is short given `fupd_wp`, the frame rule and that the reading of a
value of class `ghost` or `free` is persistent. The row is of the forms
the checker has built in, which `sh model/rows.sh --count` does not count:
379 externals and 49 owed before the look and after.

## Oracle

Over every program, on the look: 713464 mutants, 0 failed;
meetings with every pair, 57127 checks, 0 failed; `DoubleLook`
36 of 36 refused, `UnheldToken` 13 of 13; refused for `LookedNotHeld` 3,
`LookedTwice` 2, `UsedTwice` 11, `NoTermWhereNothingRuns` 44,
`ErasedUsed` 193.
