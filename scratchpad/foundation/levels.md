# Universe levels: what was said and measured

The rule is [Universes](../../language/theory.md#universes). This file is
how the earlier compiler came to hold levels, what that cost, and the
scheme the user and the coordinator reached last. It is a hypothesis to
weigh, for the phase that holds terms (block 1) and the phase that checks
levels (block 2). The measures are from the earlier compiler
(`/Users/me/dev/luminus`, branch `levels/lazy`, whose
`docs/scratchpad/levels/README.md` writes the scheme in full, with the
graph the kernel checks).

## What the user asked

- Levels are never written by the programmer, and no valid program is
  refused over a level: nothing is fixed at its least where a use may need
  it otherwise.
- The cost is stated in the number of distinct levels, and it follows what
  a program reads, not what it could read.
- The kernel only checks. It does not make the list it checks, and the
  elaborator does not ask the kernel what to write.
- One implementation of each rule, so that what the elaborator records and
  what the kernel needs cannot differ.
- Ideas the user gave to test: keeping only "there is no cycle" instead of
  a level for each thing; using again a level that exists instead of
  making a new one.

## The scheme, as built

- A block is polymorphic in its levels. A mention of a member of another
  block writes one thing, its **site**; it writes no level. A mention of a
  block with no level writes no site.
- Reading a declaration at a site `u` reads each of its sorts `l` at the
  **path** `u.l`. A path is the level a full instance (Harper and Pollack;
  Rocq) would write at the use, named by where it is and made only where
  a rule reads it.
- A block states the facts `a + k <= b` its typing asks, and a **rank** for
  each level it raised. A path it did not raise has the rank the block it
  reads gave it, so a block states what it raised and never an instance.
- The facts are derived and the ranks are evidence. Nobody writes a
  level, so the facts are what the rules ask of the term: the kernel's
  one walk keeps each as it asks it (`luminus_kernel`, `facts.rs`), and
  that is what the block states. Whether they stand together is of the
  whole, and its evidence is the ranks, found by a search outside the
  kernel (`ranks.rs`) that is asked as each fact comes.
- The kernel keeps no graph. It checks, when its walk ends, that the
  ranks satisfy every fact it kept, which is what shows no cycle, and
  that a path raised satisfies each edge that leaves it in the block it
  reads. Each is a lookup.
- The sort of a `type` is no level: it is the `max` of the levels of its
  fields, and is read as that `max` only where a rule compares it.
- Two mentions of one member whose arguments are one are one where their
  levels can be equal, or the left ones at most the right ones, by
  variance; they unfold otherwise. Whether they can is what the search
  answers. A wrong answer changes which facts the walk keeps and never
  what is admitted: the ranks are checked against the facts kept.
- The elaborator's walk keeps no level. A block is typed twice: by the
  walk that writes it, and by the kernel, where it was elaborated and
  before it is shared.

## Why lazy

A full instance written at every use grows with the depth of definitions
that use one another:

| Levels one definition would carry | Median | 90% | 99% | Worst |
|---|---|---|---|---|
| Full instance | 6 | 820 | 10^9 | 10^13 |
| Full instance, after variance | 2 | 38 | 10^8 | 10^11 |
| Written on demand | 1 | 7 | 33 | 157 |

Fixing the inner levels at their least (Lean's way; Sozeau and Tabareau
2014 minimize too, and say it "may compromise generality") refuses valid
programs where nobody can write a level. Sozeau and Bezem (2025) name the
same blow-up under implicit cumulativity and answer with variance on every
definition and the algorithm of Bezem and Coquand (TCS 2022), which takes
`+ k` and `max` anywhere and is polynomial.

## What went wrong in the earlier compiler

- The elaborator and the kernel each typed the terms and each kept a graph;
  the elaborator recorded less than the kernel needed (24,300 constraints
  missing at one point, 77,023 edges at another), and each fix was one more
  place where a rule had to be kept twice.
- Costs that departed from the design: the kernel searched the whole
  program's graph at the end of every block (quadratic: 2.6, 8.0 and 29 s
  for 16, 32 and 64 copies of one example; linear once a block searched its
  own edges); the context of a block was cloned at every mention; a type
  was read again within one block (5.83 M reads, 1.75 M distinct).
- 401,892 levels were written at 185,743 mentions; level ids kept equal
  terms apart (see [cache.md](cache.md)).
- A mention made new where its site should have been copied (in the
  solution of an unknown, in the evaluator) lost the tie between two uses.

## What the two ideas came to

- **Only "there is no cycle".** It holds for what the kernel keeps: no
  graph, a rank for each level raised, and a rank that satisfies every
  fact is the evidence that no cycle exists. It cannot be all a block
  exports: a use of the block that raises one of its levels must know what
  the block puts above it, so the edges stay, read only for a level a use
  raises.
- **A level used again.** Taken where nothing is lost: the sort of a
  `type` is the `max` of its fields; a path not raised is the rank that
  exists in the block read; two mentions made one share their levels.
  Not taken: one site written for two mentions. With `consume: function
  (x: Pack)` in one block, another block must be able to raise the level
  of that `Pack` alone.

## Why the facts are the kernel's to derive

The walk compares while unknowns are open, and it types nothing of what
it writes without walking: the solution of an unknown, a type written
back, a cast. So the facts it is asked are not those of the finished
term. A table made by a second run of the kernel's driver and then
checked by a third, by lookup, was a check that passed by construction:
the same driver over the same block asks the same facts. What is
derived is held once, by the walk that derives it; what is checked is
what could be wrong, the ranks.

Rocq's kernel does the same with its graph: typing a constant adds its
constraints, and the graph is checked for consistency (read by session
#877 through its agents: `kernel/conversion.ml`, `universe_compare`;
`Constant_typing.infer_definition`). The difference kept here is that
the kernel holds no graph: it is shown a model.

## What was measured

Programs shaped like mathematics, in today's language
(`luminus_elaborator/tests/elaborator.rs`, the families of
`scale/math_corpus.py` without equality and modules), at sizes 8, 16 and
32. Each number is what the family adds to its library, and each doubles
with the size:

| Family | Sites | Facts | Ranks | Pairs | Mentions apart by site only |
|---|---|---|---|---|---|
| A climb of universes in one body | 330, 650, 1290 | 132, 260, 516 | 98, 194, 386 | 100, 196, 388 | 88% to 97% |
| The same climb, one definition a step | 325, 645, 1285 | 17, 33, 65 | 113, 225, 449 | 34, 66, 130 | 0% |
| A tower of structures on one carrier | 96, 192, 384 | 16, 32, 64 | 0 | 32, 64, 128 | 0% |
| Packs of types in one body | 198, 390, 774 | 82, 162, 322 | 96, 192, 384 | 84, 164, 324 | 91% to 98% |
| Independent uses of the library | 792, 1584, 3168 | 168, 336, 672 | 272, 544, 1088 | 240, 480, 960 | 16% |

- A body that writes one mention many times holds a node for each, since
  each is an instance: there the share of mention nodes that differ only
  by their site is 88% to 98%. Across definitions it is 0% to 16%. A key
  that numbers sites by first appearance (block 7) makes those one
  question; the terms cannot be one, since a use may raise each alone.
- The sort of a `type` read as its `max` at once made the tower of
  structures grow as a square (152, 432, 1376 sites): each structure
  stated the level of every structure below it. Read only where compared,
  it is linear.

## What is left

- The levels of the program (the levels the type of a cell of static
  memory names) wait for the phase that makes cells: no term names one
  yet. They need one rank for each across the blocks of a run.
- "Only in a proof" is told where a site stands in the type of a `type`
  or of an `external`; what a proposition is comes with phase 11.
- A record of a block that did not change (block 7) holds what the
  block states of its levels, which the blocks that mention it read.
