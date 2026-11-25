# What the new elaborator does not write yet

The list the sessions that complete `luminus_elaboration` start from: each
construction the core refuses as `Wrong::Unwritten`, with the number of
definitions it blocks, then the other families of wrong refusals,
counted the same way. Measured at `a9d80ad6` (`explore/engine-rust`), in
the engine's order alone, in the profile `cargo test` builds.

## How it was measured

The measure runs both elaborators on each definition
(`luminus_elaboration/src/measure.rs`). A whole run passes the limit of
a command, so this is a sample, drawn and counted by
`unwritten/sample.py`; its lists and its results are beside it.

- **Tests.** Each folder of `tests/` but `syntax/` is a stratum. Its
  programs are sorted by path, and one in three is taken from a start
  drawn with seed 20261125, at least two of a folder: 132 of 509
  programs, every folder. Each is measured whole, one process each.
  That is 1,404 definitions. Scaled up, the tests hold 4,092 ± 225; the
  count given for them is 4,263.
- **The library.** Each file of `library/` is a stratum. Its definitions
  are the lines at column zero that bind a name. One in five is taken
  from a drawn start, and each is measured alone
  (`definition=NAME library`). The measure sees only the base of the
  library, the modules every run loads: 233 definitions, which scale to
  1,163 (the count given is 1,175). Fourteen modules lie outside the
  base, about 570 definitions (`rounding`, `system`, `arc`, `simd` and
  ten small ones). No test imports them but `trade`, so the measure never
  runs them and this note says nothing of them.
- **The limits.** Each process ran under `capped.py --cap 3 --seconds
  60` on one thread. One was stopped: `literals/float_keyed_precision`
  passed 3 GB. Its seven definitions measured before that are counted;
  the rest are lost.
- **The estimate.** Each count is scaled by stratum, programs as
  clusters. The ± is one standard error, from the spread between the
  programs of a stratum, with the finite population correction.

What it can tell:

- **The big families are sure.** Malformed, Mismatch and the rest of
  the second table are each spread over dozens of programs. Their
  estimates are good to about ±15%.
- **The constructions are less sure.** Most of them live in one to
  three programs, so the error is near the estimate. Ranks 2 to 10
  below overlap within one standard error. Read the ranking as three
  tiers, not as an order.
- **A construction met by no sampled program is not seen.** The 42
  names the sample did not meet are listed at the end. Absent from 132
  of 509 programs, each is likely in fewer than about a dozen.
- **A definition is counted at its first wall.** A definition counts
  under the first refusal the core places on it. A construction behind
  that refusal is hidden. So a count says how many definitions writing
  that construction moves past it, not how many will then stand. Where
  one example shows two constructions, the dependencies below say so.
- **Which definitions.** "Today stands" means today's elaborator accepts
  the definition, so a refusal by the core is wrong. "Today refuses"
  means the program expects an error, and an unwritten construction
  stands in front of it.

## The headline

Of the definitions today accepts, the core refuses an estimated
**1,775 ± 99**, out of about 5,255. Unwritten constructions account for
**325 ± 52** of them, about one in six. The other families make up the
rest (second table). Unwritten constructions also stand in front of the
expected error in another 164 ± 32 definitions that today refuses.

## The constructions, ranked

A row is one piece of work: constructions that share a mechanism are
grouped. Each count is the estimate for the whole, then the definitions
sampled and the programs they came from. "Refuses" is the count among
definitions today refuses. Files are under
`compiler/crates/luminus_elaboration/src/`. The checker's features are
those under `luminus_checker/src/features/` that judge what the
construction writes, as read from the code.

| # | Construction (`Wrong::Unwritten`) | Valid blocked | Refuses | Files | Checker |
|---|---|---|---|---|---|
| 1 | a some-type | 42 ± 35 (13 in 1) | — | `forms/entries.rs` | `memory`, `tuples` |
| 2 | a tuple pattern | 27 ± 9 (8 in 8) | 11 ± 6 | `forms/patterns.rs` | `matches`, `taking_apart`, `tuples` |
| 3 | what reads memory: an index 10 ± 8, the address of a place 6 ± 3, a field through an address 3 ± 3, a write through a path 3 ± 3; with a string literal (`String`) 5 ± 4 | 27 (9 in 2) | 3 ± 3 | `forms/calls.rs`, `forms/functions.rs` (writes), `forms/mod.rs` (`String` has no form) | `memory`, `memory/cut`, `uses`, `constants` |
| 4 | `decide(P)` | 24 ± 20 (8 in 1) | 3 ± 2 | `forms/calls.rs` (`decides`), `decided.rs` | `decided`, `numbers` |
| 5 | how a join point goes down: a join point that goes down by a measure 24 ± 17; the list a join point goes down by 0 | 24 (8 in 2) | 15 ± 6 | `forms/joins.rs` (`ending`), `frame.rs` | `termination` |
| 6 | a token left out | 24 ± 8 (7 in 5) | — | `holes.rs` | `uses`, `answers`, `typing` |
| 7 | arrays: a list where an array is expected 13 ± 6, a value repeated where an array is expected 10 ± 6 | 23 (7 in 4) | 6 | `forms/roles.rs` | `sequences`, `memory`, `constants` |
| 8 | operators: an operator of the machine, bound in front of its statement 19 ± 8; two numbers of two systems, which meet by a view 3 ± 2 | 22 (6 in 4) | 3 ± 2 (an operator of arithmetic at a type that is no number) | `forms/operators.rs`, `views.rs` | `numbers`, `actions` |
| 9 | a value the checker computes (`constant`) | 19 ± 9 (6 in 3) | 3 ± 2 | `forms/functions.rs` (`Marking::Constant`) | `constants` |
| 10 | variables carried out of a nested form: a loop that is a statement 6 ± 3, a call of a loop that is no end of its body 6 ± 5, a loop whose written variables are read after it 3 ± 2, a write that reaches past its block 3 ± 2 | 18 (6 in 4) | 25 (a write that reaches past its block 19 ± 15, a loop that is a statement, a jump of a loop) | `forms/loops.rs`, `forms/functions.rs` (writes), `forms/calls.rs` (a join point's call, `.break`) | `functions`, `sequences`, `actions` |
| 11 | a sort at a level no site writes | 13 ± 6 (5 in 3) | — | `rename.rs` | `levels`, `sorts` |
| 12 | a `type` written inside a term: `Type` 10 ± 6, a `type` nothing binds 3 ± 3 | 13 (4 in 2) | 3 ± 3 | `forms/mod.rs` (no form for `Type` as a value), `forms/types.rs`, `forms/functions.rs` (`Marking::Type`) | `declarations`, `block` |
| 13 | what unification cannot write back: a proof the checker is not shown 5 ± 4, and 5 ± 4 more refused beside it; an elimination by a statement that takes a value apart 3 ± 2 | 13 (5 in 2) | 12 ± 10 | `rename.rs` | `taking_apart`, `matches` |
| 14 | a constructor read against the type expected: a constructor its type has not 6 ± 5, a constructor of what is no type 6 ± 5 | 12 (4 in 2) | 12 (a constructor with no type expected 6 ± 5, the two names 3 each) | `forms/names.rs`, `forms/entries.rs` (`constructor_of`), `forms/calls.rs` | `matches`, `typing` |
| 15 | rows reached on two paths: a row reached on two paths 6 ± 5, its hypothesis 3 ± 2, an or-pattern in a binding 3 ± 2 | 12 (4 in 1) | — | `forms/patterns.rs` | `matches` |
| 16 | a function of an operation | 9 ± 7 (3 in 1) | — | `forms/calls.rs` | `actions`, `functions` |
| 17 | a goal not decided where the other decisions are not written | 5 ± 4 (2 in 1) | 65 ± 21 | `decided.rs`, `cases.rs` | `decided` |
| 18 | a mark on a `_` | 3 ± 3 (1 in 1) | 3 ± 3 | `forms/functions.rs` | `properties` (`MarkInside`) |

The tiers: row 1 alone, though its error is wide (one program,
`inductive/some_types.lus`). Rows 2 to 10, about 18 to 27 each, which the
sample cannot order. Rows 11 to 18, about 13 or fewer each. Row 17 is
small among valid definitions but is the largest among refused ones: it
is the error a program about an unproved goal expects.

### One small definition for each

Each is the smallest sampled definition the core refuses for that
construction where today accepts it, or where today refuses if no
accepted one was met.

1. a some-type, `tests/inductive/some_types.lus`:
   `any: Vector(Single) = Vector(Single, .Zero).Nil;`
2. a tuple pattern, `tests/elaboration/tuple_pattern_of_one_entry.lus`:
   `taken = function (x: ghost u64) -> u64 { (b) = three; b };`
3. an index, `tests/memory/paths.lus`:
   `direct = function () -> u64 { make()[0] };`.
   The address of a place, `tests/constants/static_address.lus`:
   `at: Pointer(u64) = table.pointer;`.
   A string literal, the same file: `greeting: Pointer(Text) = "hello";`.
   A write through a path, `tests/memory/paths.lus` `nested`:
   `mutable w.pair.left = 5;`.
4. `decide(P)`, `tests/operators/decide.lus`:
   `word = function (a: u8, b: u8) -> Decision(a < b) { decide(a < b) };`
5. a join point that goes down by a measure, `tests/loops/measure.lus`
   `upto_literal`: a `loop walk { .Yes = j < 10 else { .No { j } }; mutable j = j + 1; walk() }`.
   The list a join point goes down by,
   `tests/termination/self_of_a_local_function.lus` `local`: a local
   function whose `self` is refused with LUS5001.
6. a token left out, `tests/tokens/given_back.lus`:
   `bare = function (x: u64) -> u64 { made_bare(); done(); x };`
7. a list where an array is expected, `tests/memory/array_count.lus`:
   `same: Equal(four, [7, 7, 7, 7]) = .Reflexivity;`.
   A value repeated, the same file:
   `table = function (n: constant Natural) -> Array(u8, n) { [7; n] };`
8. an operator of the machine, `tests/operators/nothing_runs.lus`
   `braced`: `a + b * power_of_two(64) == c + { a + b * power_of_two(64) }`
   in a function to `Type`.
9. a value the checker computes, `tests/constants/checker_memory.lus`:
   `half = function (seed: constant u64) -> constant u64 { seed / 2 };`
10. a write that reaches past its block, `tests/loops/runs.lus` `pick`:
    `chosen = a; match flag { .Yes { mutable chosen = b; } .No { } }; chosen`.
    A loop that is a statement, `tests/loops/measure.lus`
    `leaves_by_break`: a `loop` followed by `; i`.
11. a sort at a level no site writes, `tests/levels/basics.lus`: `Z = Type;`
12. `Type` as a value, `tests/modules/shapes/app/left.lus`:
    `public Left = type { public (inner: type { One, Two }) };`
13. a proof the checker is not shown, `tests/levels/stated_reads.lus`:
    `instance_reads = function (a) { n = instance_calls(.Zero); _ };`.
    An elimination by a statement, `tests/matching/two_stopped_sequences.lus`:
    `bound = function () -> Natural { b = made(); .Zero };`
14. a constructor its type has not, `tests/memory/contents.lus`:
    `built: Equal(T = Content(Choice), .One(value = 3), .Initialized(.One(value = 3))) = .Reflexivity;`.
    A constructor of what is no type, `tests/matching/refined_paths.lus`
    `matched`: `known: Is(pair.first) = .();` under a branch of
    `match pair.first`.
15. a row reached on two paths, `tests/matching/shared.lus`:
    `step = function (n: Natural) -> Natural { .Successor(.Zero) = n else { _ { .Successor(.Zero) } }; .Zero };`
16. a function of an operation, `tests/traits/meetings.lus`:
    `show = function (a: u64, b: u64) { print(word = minimum(a, b)); };`
17. a goal not decided, `tests/propositions/cases.lus`:
    `indexed = function (is: Is(.Successor(.Zero))) -> value_of(is) == 1 { _ };`
18. a mark on a `_`, `tests/usage/marks_inside.lus`:
    `found = function (n: u64) -> u64 { x: Option(free _) = .Some(value = n); n };`

### What depends on what

- **Memory (3) waits on the search for tokens (6).** `forms/calls.rs`
  and the crate's `CLAUDE.md` say so: what reads memory waits on the
  accesses that search finds and on the cells of locals. Write 6 first,
  or in the same session. A string literal is the address of static
  text, so it meets the same reading of places.
- **Rows on two paths (15) come before the or-pattern.** The example of
  the or-pattern binds `kept` on both sides, so its rows meet again
  after it. The hypothesis of a row reached on two paths is the same
  mechanism one step later. One session, `forms/patterns.rs`. The tuple
  pattern (2) is in the same file, in another arm.
- **Loops and writes (10) are one mechanism.** A written variable leaves
  a nested form through the join point after it. A loop that is a
  statement, a loop read after, and a write past its block all need it.
  `.break` (a jump of a loop) comes next in the same examples:
  `leaves_by_break` stops at the loop as a statement first.
- **How a join point goes down (5).** Two parts of `ending` in
  `forms/joins.rs`. One adds a measure's fuel as a binder. The other is
  the search of the recursion's lists, which the core does not run yet:
  the frame lends today's lists. Without it, no termination error can be
  said, which is why its 15 are all among refused definitions.
- **Arrays (7) meet constants (9) in the tests, not in the code.**
  `[7; n]` takes `n: constant Natural`, and `memory/array_count.lus`
  holds both. The two live in different files.
- **The goal not decided (17)** stands for the deciders not written yet,
  `a split this proof by cases does not write` among them. It depends on
  the work of `decided.rs` and `cases.rs` and on nothing in this list.
- **No other order was found.** Rows 1, 2, 4, 8, 9, 11, 12, 13, 14, 16 and
  18 depend on nothing above.

### Where parallel work would overlap

Most rows own their file. Four files are shared, each in distinct
functions or match arms:

- `forms/calls.rs`: memory (3, the postfixes), `decide` (4, `decides`),
  loops (10, a join point's call and `.break`), constructors (14), an
  operation (16).
- `forms/functions.rs`: memory (3, a write through a path), constants (9,
  `Marking::Constant`), loops and writes (10), a `type` inside a term
  (12, `Marking::Type`), a mark on `_` (18).
- `forms/entries.rs`: the some-type (1), constructors (14,
  `constructor_of`).
- `forms/patterns.rs`: the tuple pattern (2) and rows on two paths (15).
  Give both to one session.
- `rename.rs`: levels (11) and what unification cannot write back (13).
  Give both to one session.
- `forms/mod.rs`: one row each in the table of forms for `String` (3)
  and `Type` (12).

Rows whose files no other row touches: the search for tokens (6,
`holes.rs`), how a join point goes down (5, `joins.rs`), arrays (7,
`roles.rs`) and the goal not decided (17, `decided.rs`, `cases.rs`).
Operators (8) own `operators.rs` but for the comparison of two
addresses, which is memory's (3).

### Names the sample did not meet

Unwritten in the code and met by no sampled definition:

`` `ap` ``, a `match` on a class of a quotient, a `match` whose
scrutinee leaves other equations than its branches state, a `match`
whose scrutinee's type is not read where it is written, a binding by a
pattern, a binding by a pattern at an end of a loop, a binding by a
pattern that tests nothing, a block with no value at an end of a loop, a
call of a loop with entries, a cast, a comparison of two addresses, a
constructor after what is no type, a dereference, a family, a field of a
cell, a hypothesis where no Equal is played, a join point, a jump of a
loop around another, a lambda where no function type is expected, a
lambda with no type expected, a loop left with no value, a mention under
a mention that writes no site, a move, a name of a failed definition, a
name of the value a `match` takes apart, a name of the value a binding
takes apart, a number of the block's Integer, a public entry, a row
reached on two paths at an end of a loop, a split this proof by cases
does not write, a tuple of the record a proof of an equality stands for,
a value used once a loop carries, a write of a variable of no type hole,
a write of what is no local, a written variable of no type hole, an
array of one item repeated, an instance of the block in work, an
instance whose type failed, an operator whose trait is not played, the
attribute `log`, the invariants of a loop, what an allocation made.

One of them was met outside the sample. A first run of the whole
library, stopped at its limit after 144 definitions of `prelude.lus`,
found a `match` whose scrutinee leaves other equations than its branches
state at `order_of_integer`. The same run found a proof the checker is
not shown at `order_of_natural` and `integer_product_is_commutative`.

## The other families of wrong refusals

Definitions today accepts and the core refuses for a reason other than
an unwritten construction, counted the same way. Not traced.

| Family | Valid refused | Sampled (programs) | Where it gathers |
|---|---|---|---|
| `Malformed` | 516 ± 48 | 144 (85) | everywhere; `equality`, `arithmetic`, and the library's `logical`, `memory`, `bytes`, `prelude` |
| `Mismatch` | 305 ± 40 | 92 (41) | `memory` 17, `tokens` 13, `operators` 9, `constants` 8, `loops` 8 |
| refused at no member (unadmitted) | 258 ± 35 | 72 (47) | `elaboration` 17; the library's `atomic`, `prelude` |
| stopped, `FedBack` (the engine's refusal) | 230 ± 35 | 69 (37) | `usage` 22, `prelude` 14, `meetings` 10 |
| bounded, past 2^17 steps | 50 ± 13 | 10 (10) | the library: `prelude`, `rationals`, `memory` |
| refused beside another member | 40 ± 20 | 15 (3) | that other member's refusal: `Recursion` 5, `Malformed` 4, `Mismatch` 4, a proof the checker is not shown 2 |
| `NewValueInside` | 25 ± 10 | 12 (3) | `actions/calls.lus`, `actions/function_values.lus` |
| `Recursion`, `Level`, `NoSuchField`, `Usage`, stopped otherwise | about 24 together | 8 | one or two programs each |

The three families the brief names cannot be told apart in the measure's
lines without tracing:

- **`Option` and `Result` ending at `Malformed`** are inside the
  `Malformed` row. The sampled library definitions refused as
  `Malformed` are lemmas and instances of `prelude`, `logical`,
  `memory`, `bytes` and `fixed_integers` (`u64` among them), not `Option`
  or `Result` themselves.
- **Actions refused as `Mismatch`** are inside the `Mismatch` row, which
  gathers where code runs: `memory`, `tokens`, `operators`, `constants`
  and `loops`.
- **A default taken early** says nothing the lines show. It sits inside
  one of the rows above.

One more family points the other way. In 9 sampled definitions (27 ± 10
in all), today refuses and the core accepts:
`elaboration/eta.lus` (`two_points`, `of_chain`, `two_chains`, LUS2001),
`elaboration/sequence_errors.lus` `twice` and `traits/instance_errors.lus`
`two` (LUS1007), `inductive/index_errors.lus` `Counted` (LUS2037), and
`judgments/no_mask.lus` and `judgments/objective_errors.lus` (LUS1015,
LUS4025). The measure does not say which elaborator is right.
