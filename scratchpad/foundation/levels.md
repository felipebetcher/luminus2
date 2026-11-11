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

## The scheme reached

- A block is polymorphic in its levels. A mention of a member of another
  block writes one thing, its **site**, a new id; it writes no level.
- Reading a declaration at a site `u` reads each of its levels `l` as the
  **path** `u.l`, and each site `s` its terms write as `u.s`. A path is
  the level a full instance (Harper and Pollack; Rocq) would write at the
  use, named by where it is and made only where a rule reads it.
- The constraints of a path are those of the block it reads, never copied:
  `l + k <= m` there gives `u.l + k <= u.m` at every site.
- Two mentions that conversion finds to be one term have their sites made
  one, except at the levels the type of the member names, which are
  compared by variance.
- A site a declared type writes is a level of the block. A site only a body
  writes is an instance the kernel reads through.
- Cycles are checked per block, on the block's own edges; what a block says
  of levels of the program joins one list searched once at the end.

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

## What it asks of the new compiler

- With the rules written once in the kernel and run by both, the facts
  about levels come out of the rules: the elaborator's run records them
  and the kernel's run checks each fact it needs against what was recorded.
  The kernel is the oracle and makes no list of its own.
- A site is made only by a rule that may; a quote or the solution of an
  unknown copies the site its value stands at.
- Where a site or a level lives in a stored term bears on sharing: two
  mentions that differ only by their site are one structure.
- No full test exists on programs shaped like mathematics (structures that
  hold types and functions, used at several levels). The earlier
  repository has a generator of such programs on branch `bench/scale`.
