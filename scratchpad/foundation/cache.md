# The cache: what was said and measured

What the user asked of the cache and what the earlier compiler taught, for
the phases that hold terms (block 1) and that build the cache (block 7).
Everything here is a hypothesis to weigh: the user gave each idea as a
direction to research and test, not as a decision, and every measure was
taken on the earlier compiler (`/Users/me/dev/luminus`, `std/` and the
examples). Measure again before relying on one.

## What the user asked

- Any relation the compiler already computed is used again, wherever
  looking it up is cheaper than computing it. Not only whole definitions:
  anything found inside a function too.
- It holds independent of names, modules and origin: "the same shape" from
  another place is the same computation. Extreme granularity is welcome.
- Renaming changes almost nothing. A parameter or field name is part of an
  interface, so only the binding of the name to its position is redone; the
  structure under it is the same.
- A hole `_` decided once serves a later hole that has one condition less,
  or other facts in scope, where what its proof used is still there.
- A change of one line redoes almost nothing, and a warm run takes close to
  no time.
- Whether to keep a record is decided by cost: the time to compute again
  against the time to look up and the memory to keep it.
- The sources are not only compilers: databases, build systems, solvers,
  game engines, caches of the web, any system that avoids computing twice.

## The design that came of it

One principle: **a record keeps a question with no names in it and exactly
what its answer used; it holds wherever that is present.** What was in
scope and not used is left out.

- **Canonical question.** Before a costly piece of work the question is
  written with no names: free variables numbered in the order they appear,
  universe levels numbered the same way, things of other blocks by slot. The
  answer comes in those numbers and is translated back. rustc's trait
  solver canonicalizes so; XSB tables by variant; Unison keeps names in a
  map beside the structure.
- **Two hashes.** Sharing of equal terms (hash consing) is the identity of
  what is stored and gives equality by one comparison. A hash that ignores
  names (Maziarz et al., "Hashing modulo alpha-equivalence", PLDI 2021)
  is the key of a question, made at the root of the question. The user's
  word **skeleton** is the first half of that paper's summary of a term:
  the structure with a hole at each free variable, kept apart from the map
  that says which variable fills which hole.
- **Reads.** A record lists what it read of other things: the declared
  type of this, the unfolding of that, the names of the parameters of a
  third. Each thing has such parts, each with its own hash. A record is
  taken when its reads still give what they gave. A key computed before the
  work (a Merkle hash of everything reachable) cannot do this in a
  dependently typed checker, since what is read is known only during the
  work: conversion decides whether a body unfolds.
- **Early cutoff.** A block done again that gives the same parts stops the
  cascade there (Mokhov, Mitchell and Peyton Jones, "Build systems à la
  carte"; rustc's red-green; salsa).
- **Closed and deterministic records.** What a block makes is numbered by
  position; what comes from outside enters by slots bound one to one, so
  two declared types of one structure stay two types. Taking a record
  leaves the run as elaborating the block would.
- **Used facts.** A decided hole is keyed by its goal and holds the facts
  its proof used; it is valid where those are in scope (subsumption: F*'s
  hints from unsat cores, semantic caches of query results, term indexing
  in provers). The proof taken may differ from the one a new search would
  find, so the guarantee is that the kernel accepts it and that errors and
  warnings are the same, not that the output is byte for byte the same.
- **The rule of cost.** Work is counted in steps, the same on every
  machine. A kind of question keeps counters (lookups, hits, steps saved,
  steps spent) and stops using the cache when it spends more than it
  saves. A table of fixed size in memory, where a new entry overwrites an
  old one (as a chess engine's transposition table or CUDD's cache), bounds
  memory by construction. Eviction by hits times cost over bytes (GDSF).
- **Kernel verdicts** kept by what the kernel read, and the type of a
  closed term remembered within a run.
- **Orchestration.** The user named "the orchestrator" and "the kernel in
  parallel": one place that orders the work of a run (read, elaborate a
  block, look a record up, hand the block to the kernel on its thread, take
  its verdict). No design of it was written down. In the earlier compiler
  the kernel's thread read as final a signature that held things declared
  ahead, and its answer was dropped; what of a block is final when it is
  handed over has to be stated.

## What was measured on the earlier compiler

| Idea | Result |
|---|---|
| A decision decided again with only the facts its proof used | 5,266 of 5,269 proved, in 43% of the time; the costliest from 197 ms to 12 ms. A hole had 19.2 facts in scope on average and used 1.86 |
| The same goal with the same used facts repeats within a run | 52% of the arithmetic decisions, 27% of their time |
| A proof from another place of the code, where its facts are in scope | not shown: a test on text found 16.5%, since a certificate names readings and derived facts, not the hypotheses as written |
| Nodes of terms that repeat | 25.6% with levels by their id, 63.9% with levels numbered again, 74.2% with variables numbered again too. The earlier store counted the place in the source as part of a term, so one structure written twice was two terms |
| A hash that ignores names on every node, in place of sharing | 1.26 s and 8.3 map entries a node on that store; it was kept for the root of a question only |
| A local renamed with nothing done again | has a hole: a local's name is often a label too (a bare name in a call, a pattern that binds by the name of a field) |
| A Bloom filter before the store on disk | saved 15 ms of 28 s; as a record of "no value" it is unsound |
| Kernel typing | 2.54 M calls, 73% on a term typed before; 44% on closed terms |
| A key that hashes everything reachable (Merkle identity per block) | editing the body of one lemma did 2,937 of 2,942 blocks again, since every proof is transparent to conversion |
| The first cache (reads and early cutoff) | filling it cost 25% to 46% more than no cache; a leaf edit 0.29 s against 5.9 s; it held 12 thousand lines; editing a proof that many unfold cost almost a whole check |

Written at the time: Board files `f_ot9hwoyeae` (the study),
`f_eq6h0bgw8w` and `f_5etwlyzddn` (the proposals), `f_jje1w8wh2w` (a
survey of rustc, salsa, Lean, Rocq, Agda, Bazel, Buck2, Nix, Unison), and
`docs/scratchpad/cache/` of the earlier repository (`design.md`,
`prototype.md`, `ceiling.md`).

## What this asks of how a term is held

- Whether the place in the source, a name, a universe level or a site of a
  mention is part of a stored term decides how much is shared and what a
  key can be. One reading of the skeleton is a term stored as its shared
  structure plus the list of what fills its holes.
- A key valid in another run and another store cannot be an index of this
  run's store.
