# A bounded search of the design for counterexamples

Evidence, not proof. Every program up to a size, over a small alphabet,
is run by the design's own evaluator, and checked against the statements
that are about to be proved. A search that finds nothing up to size n
says that, and only that.

`./run.sh SIZE SMALL CHECKS` extracts the evaluator from the head of the
branch, builds the search in a directory of its own and runs it.
`CHECKS` is `all`, `pmono`, `pexact`, `blocks` or `wake`. `BROKEN=join`
or `BROKEN=final` runs it with a join or a set of final answers that
break the laws, to show that the checks can fail. `./run.sh compare SIZE
SMALL` compares three designs (below).

## What is run

- **The evaluator.** `go` of `../DBounds.v`, extracted to OCaml
  (`Extract.v`, `extract.sh`). Natural numbers are native integers. Cantor
  codes are a table that gives each pair a fresh number from 2^24 up and
  reads it back (`codes.ml`). That is a bijection on what it meets, so the
  design's equalities and decoding read the same, and a code never
  collides with a literal value. `budget_only_refuses` (DBounds.v) says
  that what `go` gives, short of running out, is what the design gives.
- **The programs** (`lang.ml`). The alphabet:
  - asks: `Final` and `AtLeast` of a fact, `NewCell Hole`, and the
    questions 0 and 2 (stage 0) and 1 (stage 1);
  - tells of a fact;
  - checks of a question with an answer;
  - attempts, each continuation branching on an answer or a refusal;
  - values: 0, 1, 2, and the results of the asks so far.

  The facts are each block's facts 0 and 1, and the cells the program
  made. A block's facts join by the greatest and are final at 2. A cell's
  fact is told once. The size of a program is its number of nodes. There
  are 4, 72, 1,600 and 42,848 programs of sizes 1 to 4.
- **The blocks.** Questions 10 and 11, asked with no variable. A block's
  rule is its try: an attempt of its work, whose answer is the verdict.
  The conductor checks each block's question, in no frame, in a given
  order.

## What is checked

The statements are those of `../rules/Persistence.v` (#1039), and (B)
over the design's conductor.

- **No stuck path**: the evaluator gives an outcome.
- **A limit only refuses**: where it does not run out, twice the fuel
  gives the same outcome and facts. This is checked on one run in
  sixteen.
- **(P-mono) `persistence`**:
  - q0 is asked inside block 0's try, from every set of the blocks' facts
    (each absent or at 0, 1 or 2), at two places.
  - Where it answers and keeps no new check, it is asked again from every
    store above (each fact as high or higher, any fact s lacks added).
  - Those stores hold no fact of a hole, so `fresh_under` holds.
  - The second run must give the same answer, ending above, or a
    conflict.
- **(P-exact) `persistence_exact`**:
  - Block 0 is asked at the top from every set of facts.
  - Where it answers keeping no new check, or conflicts, it is asked again
    with block 1's facts it lacks added, final.
  - It must give the same outcome, with the same frame and checks kept,
    and end with what the first ended with beside those facts.
- **(W) `waking_order_free`**:
  - Two or three checks of q0 and q2 are kept on block 0's facts, inside
    its try, from every set of facts.
  - They are woken in every order.
  - Every order must give `Ok 0` with the same facts, or every order a
    conflict.
- **(B) the order of blocks**: the conductor in both orders must end with
  the same outcome, the same facts, and the same checks kept.
- **A wait on a hole nothing holds**: a run that stops waiting on a hole
  that nothing in the end state mentions.

## What was found

The design at `35d496c8`. Nothing failed.

| Check | Bounds | Instances |
|---|---|---|
| (P-mono) | q0's rule of size ≤ 4, q1's ≤ 1 | 36.8M |
| (P-exact) | block 0's work ≤ 4, q0 ≤ 1 | 2.1M |
| (W) | q0 ≤ 4, q2 ≤ 2; 2 or 3 checks kept | 1.48G |
| (B) | block 0 ≤ 4, block 1 ≤ 3, q0 ≤ 1 | 298M |
| a wait on a hole nothing holds | block 0 ≤ 4 | 178k |

The runs told facts, conflicted, waited and kept checks: each by the
millions. Programs of size 5 are not enumerated: the enumeration is built
whole and overflows the stack.

## How far it reaches

The checks were shown to fail where the laws are broken:
- with `BROKEN=join`, (W) fails;
- with `BROKEN=final`, (P-mono) fails.

(P-exact) and (B) have no such test: no breaking of a join or of the
final answers makes them fail within the bounds.

## Three designs compared

`designs.ml` writes two other designs of how work that cannot go on is
kept and taken up, beside the design (A). It uses the same programs,
facts and verbs, and the same rule for where a tell stands (C1).

- **B, nothing run again.** A read that cannot answer parks the rest of
  its program on the fact, and the tell takes it up there. A check is a
  task beside the rule that made it. An attempt is a group of tasks,
  taken back whole. A group decides and chooses only where it is stable:
  nothing in it waits on a fact made outside it, or on a fact of a block
  that has ended. This is AKL's stability (Janson and Haridi). A conflict
  fails the group and drops what is parked in it. A group that is stable
  and can neither move nor choose is refused: nothing can provide what it
  waits on.
- **C, no check kept.** A read that cannot answer stops the block, taken
  back, and the conductor runs the block again whole once another block
  has ended.

B has three variants (`execution-rules.md`):
- **B1:** a body that refuses or conflicts gives one fixed refusal at
  once, with no settling.
- **B2:** inside an attempt, a tell of a fact made outside it, in the
  same block, is an ask. It stands where the fact holds the value
  already, and waits otherwise.
- **B3:** later items are chosen in the order they were kept.

`compare.ml` runs all of them over every pair of blocks: block 0's work
up to size 4 (44,524 programs), block 1's up to size 2, and q0's rule of
size 1. That is 13.5M pairs, each in both orders.

| Criterion | A | B, B1, B2, B3 | C |
|---|---|---|---|
| 2 blocks in any order: same verdicts and facts | pass | pass | pass |
| 3 ready work in two other orders | (the search's (W)) | pass | nothing ready |
| 4 another block's facts, final, change no answer | pass | pass | pass |
| 5 no block left waiting on what nothing provides | 4.25M left | pass, 0 left | 4.10M left |
| 6 extra steps when a fact comes late, after k = 0, 1, 2, 4, 8, 16 steps | 8, 10, 12, 16, 24, 40 | 1 each | 3, 4, 5, 7, 11, 19 |
| 7 a refusal names the same conflict in every order | its verdict names none | pass | pass |

Where A and a B variant both decide (22.8M verdicts), they agree. Each B
variant decides every block A leaves undecided, by refusing it.

The smallest program that fails criterion 5 under A and C is a block that
waits on its own fact, which nothing will tell. Within these bounds no
program tells the variants of B apart.
