# Where the quick run goes

Row K.9 of `scratchpad/plan.md`. Counted on `box-node-815f9e98ec73ba53`,
8 December, with K.7 in, with `perf stat -e instructions:u` on the test
binary, `perf record --call-graph dwarf`, and probes that print a line
at each event, not landed.

## The ten programs that cost most

The quick run is 706.4 G. A program run alone also checks the base of
the library, 26.6 G (`literals/repeated.lus` alone), and each module of
the library it reaches; in the quick run a module is checked once, by
the first program that reaches it. So each row below is a program alone
less the base, and a module of the library is one row, named with the
programs that reach it. The share is of the quick run.

| | Instructions | Share | What it checks |
|---|---|---|---|
| `library/stream.lus` | 106.7 G | 15.1% | `std.stream` (`conditions.md`) |
| `constants/key_copy_of_a_library_call.lus` | 85.7 G | 12.1% | `std.array_list` (`conditions.md`), reached too by `library/array_list.lus`, `examples/lend.lus`, `examples/heap.lus` |
| `examples/error.lus` | 60.7 G | 8.6% | `std.rounding`, 60.3 G of it (`library/rounding.lus` alone) |
| `examples/words.lus` | 40.2 G | 5.7% | itself, 59 lines |
| `equality/deep_rows.lus` | 32.0 G | 4.5% | itself, 12 lines: two sides 2^16 and 2^17 constructors deep |
| `concurrency/lock_two_threads.lus` | 31.2 G | 4.4% | `std.mutex`, 30.8 G, reached too by `library/mutex.lus` and four more of `concurrency/` |
| `tokens/a_contradiction_past_the_budget.lus` | 28.3 G | 4.0% | itself |
| `examples/tagged.lus` | 26.7 G | 3.8% | itself (`tagged.md`) |
| `examples/lanes.lus` | 18.7 G | 2.6% | itself |
| `examples/arc_shared.lus` | 16.2 G | 2.3% | `std.arc` |

The ten are 63% of the quick run, the base 4%, and the other 890
programs 33%.

## What repeats

The three highest after `std.stream` and `std.array_list`, read in
`conditions.md`.

**1. `std.rounding`: terms read as numbers again by each question.**
The decided arithmetic reads each term of a question as a polynomial
(`luminus_rules_conversion`, `polynomials.rs`, `read_number`), through
the conversion machine; 38% of the samples of `library/rounding.lus`
alone are under `read_number`. A reading is kept for its question alone
(`Reader::read`). Past the base, the check of `std.rounding` reads
600,075 terms that its question had not read, of 50,953 distinct
values: each about 12 times. The most read is a local, read 4,753
times. At about 42 thousand instructions a reading, the readings are
about 25 G of the 60.3 G.

**2. `examples/words.lus`: two numerals asked of the arithmetic.**
The closure asks the arithmetic whether the numbers of two of its nodes
are one (`luminus_checker_theories`, `equality/exchange.rs`,
`numbers_equal`), a question of its own each: 26% of the samples. Past
the base, `words.lus` asks 5,215 of them, of 138 distinct pairs; 3,307
are of two numerals, as `7` and `6`, each pair asked 108 times: 2,971
refuted and 336 proved. Two numerals are one where their values are,
which reading them says with no question. At about 2.7 million
instructions a question, the numerals are about 9 G of the 40.2 G.

**3. `equality/deep_rows.lus`: the two sides interned by two
questions.** The casts of a call ask the closure twice whether the two
sides are one (`luminus_checker_tokens`, `call/proof_casts.rs`,
`planned_where_equal`, then `decided_equation`), and each closure
interns both sides whole: 196,610 nodes each, 65,536 and 131,072 of
the two sides, 393,223 in all. Within one closure no node is interned
twice. The interning is 29% of the samples of the program alone, about
17 G, half of it the second closure.

## The rows that follow

| Row | Size | Ends at |
|---|---|---|
| K.8: a refutation read whole where the asking goal's hypotheses and refinement are those it was found under (`conditions.md`, K.8) | Two comparisons of O(1) in `Goal::answer_kept`, and `decided` reads the answer whole there | 749 asks of the quick run's 4,726, all of which the plain path refutes again |
| K.10: the reading of a term as a number held past its question, with what the reading read (`luminus_checker_state`, `kept.rs`, `Stamp`) | A design: what a reading depends on, the refinement, the unknowns it read solved, the definitions in force; where it is held, by the block or the statement | `std.rounding` from 600,075 readings toward 50,953, about 25 G of its 60.3 G |
| K.11: two numerals of the closure told one or apart by their values, with no question to the arithmetic | Small: in `numbers_equal`, before the question | `words.lus` from 5,215 questions toward 1,908, about 9 G of its 40.2 G |
| K.12: the two sides of a cast interned once for the two questions of a call | A design: the closure of the plan given to the question of the equation, or the question asked of it | `deep_rows.lus` from 393,223 nodes interned toward 196,610, about 8 G of its 32.0 G |
| K.8b: a refutation read whole in a branch that contradicts nothing above it (`conditions.md`, K.8b) | A design first | the 1,259 refutations read under more hypotheses |
