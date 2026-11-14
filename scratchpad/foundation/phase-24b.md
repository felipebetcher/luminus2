# Phase 24b: the cut and the mend

The plan, for the coordinator to read. Phase 24 built the search; this
phase builds the moves that cut a token of a record or an array into
pieces and mend them, and the facts that tell two addresses apart.

## What the research found

Read in phase 24 (sources at the top of `tokens.rs`): the earlier
compiler (`lus_elab/src/tokens.rs`, `moves.rs`, `memory.rs`), VeriFast
(`assertions.ml`), Silicon (`ChunkSupporter.scala`), CN (POPL 2023),
Steel (ICFP 2021), RefinedC/Lithium (PLDI 2021), Verus
(`vstd/raw_ptr.rs`).

- **Cut on demand, by footprint inclusion** (CN, VeriFast): a record or
  an array is cut where a request's address is below a token's, and
  mended where the pieces cover a request.
- **The earlier compiler's defects** came from address identity spread
  over seven functions (`placed`, `apart_by_path`, `recount`, ...), so
  each new spelling of a range needed a case, and from caches per local
  that went stale six times.

## The design

- **An address is a root and steps**, read by one function: a field of a
  record (by its number), a cell `at_cell`, a range `at_offset`, the
  bytes `bytes_of`, a narrower cell `retype`. Two addresses are compared
  step by step from the root: the root by conversion, then decided
  equality; a field by its number; a cell or a range by decided
  arithmetic. The answer is one of: the same, below (the token covers
  the request: cut down), above (pieces cover it: mend up), apart, not
  known. This is the one place address identity lives, and a new step is
  a new variant. It replaces `same_address` and `decided_address` of
  `tokens.rs`.
- **Plan, then write; never undo.** The search plans the moves for a
  request (cut, split, thaw, forget, open, mend, join) on the tokens in
  scope, then writes them, as it does now for a join and a split.
- **The facts** are calls written right after the binding that brings a
  token in, read as hypotheses only where a hole speaks of what they
  speak of: `apart` lets decided equality prove two addresses apart.

## Parts, in order

1. The address of a field and the cut and mend by field with the shell,
   in the kernel; `x.f`, `x.f.pointer`, `p.f`, `mutable x.f = e;`.
2. A variant in a cell and a `match` on an address.
3. The facts.
4. Arrays by range and by cell.

Each part adds programs under `tests/tokens/` and `tests/memory/`, and
oracle operators for each new kernel form.
