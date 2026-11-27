# Universe levels: what was said and measured

The rule is [Universes](../../language/theory.md#universes). This file is
the scheme of levels the compiler holds, and why.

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
- The levels of a block, for its mentions, are the sites the terms of its
  members write. A site only its check writes beside the terms, a member
  it states it read (a rule lemma, `pack`, a word of `rep`, `layout`) or a
  value offered and not written, is the block's own, as the universes
  only an opaque proof names are in Rocq: no mention reads it but through
  a fact that ties it to a site a term writes. Inside a block, a mention
  of a member stands at the block's levels, as in Lean and Rocq; a
  mention from outside costs the levels it reads, since a path is made
  only where a rule reads it, whatever the size of the block.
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
  kernel (`ranks.rs`) that is asked as each fact comes. The search reads
  the facts and writes none, so a block states the same facts whoever
  found its ranks.
- The kernel keeps no graph. It checks, when its walk ends, that the
  ranks satisfy every fact it kept, which is what shows no cycle, and
  that a path raised satisfies each edge that leaves it in the block it
  reads. Each is a lookup.
- The sort of a `type` is no level: it is the `max` of the levels of its
  fields, and is read as that `max` only where a rule compares it.
- Two mentions of one member whose arguments are one are one where their
  levels can be equal, or the left ones at most the right ones, by
  variance; they unfold otherwise. Whether they can is what the search
  answers. The two are one link, kept once and read wherever a level
  under one is read; the check of the table reads it from every level
  that could break it, so no fact is kept for it a level at a time. A wrong answer changes which facts the walk keeps and never
  what is admitted: the ranks are checked against the facts kept.
- The elaborator's walk keeps no level. A block is typed twice: by the
  walk that writes it, and by the kernel, where it was elaborated and
  before it is shared.

## Why lazy

A full instance written at every use grows with the depth of definitions
that use one another. Fixing the inner levels at their least (Agda's
way under `--cumulativity`, which sets a level bounded only above to
zero; Sozeau and Tabareau 2014 minimize too, and say it "may compromise
generality") refuses valid programs where nobody can write a level.
Lean 4 does not: it fixes an inner level by the equations it is in, and
refuses one they leave open.
Sozeau and Bezem (2025) name the same blow-up under implicit
cumulativity and answer with variance on every definition and the
algorithm of Bezem and Coquand (TCS 2022), which takes `+ k` and `max`
anywhere and is polynomial.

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
| A climb of universes in one body | 418, 834, 1666 | 132, 260, 516 | 245, 501, 1013 | 100, 196, 388 | 88% to 97% |
| The same climb, one definition a step | 413, 821, 1637 | 17, 33, 65 | 169, 337, 673 | 34, 66, 130 | 0% |
| A tower of structures on one carrier | 96, 192, 384 | 24, 48, 96 | 0 | 32, 64, 128 | 0% |
| Packs of types in one body | 246, 486, 966 | 82, 162, 322 | 152, 304, 608 | 84, 164, 324 | 91% to 98% |
| Independent uses of the library | 984, 1968, 3936 | 168, 336, 672 | 400, 800, 1600 | 240, 480, 960 | 16% |
| A block of n members, each with a level, and two calls of each made one | 56, 112, 224 | 8, 16, 32 | 0 | 32, 64, 128 | 26% to 28% |
| Two calls of a block whose only site is a read, in each of n uses | 9, 17, 33 | 0 | 0 | 0 | 0% |

- In a block of n members, a use that calls one member twice costs 7
  sites and 4 links whatever n is. With one list of levels for the whole
  block, as Lean keeps for a `mutual` block, each mention would write n.
- When a site only the check of a block writes was a level of its
  mentions, the last family was 25, 49 and 97 sites, with 22% to 24% of
  the mentions apart by their site only: each call of the block wrote a
  site no rule reads.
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
