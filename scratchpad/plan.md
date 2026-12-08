# The plan after step 6

Three lines of work, decided on 8 December from three documents:
`scratchpad/backend/design.md`, `scratchpad/cache/design.md` and the
audit in `scratchpad/specification/failing.md`. A row is one task with
its size and what it ends at. Whoever lands a row writes what was done
in it, with its commit. A size is lines landed, by `git diff --shortstat`.

Decided by the owner:

- The backend is written for this architecture. Nothing of the old
  backend (`/Users/me/dev/luminus`) is copied or ported. It is read as
  evidence: the cases it met, how it checked the C ABI against `clang`,
  its benchmarks.
- LLVM is reached as IR in text handed to `clang`. No LLVM library is
  linked.
- One layout, the rules', checked against `clang`.
- The cache keeps whole checks, of a module and then of a block.
  Nothing finer, no key by shape across declarations, no server now.
- `Plain` (`language/proofs.md`): a `type` of which exactly one
  constructor can be built is plain; the sentence on indices holds where
  more than one can be built.

## The backend

| Task | Size | Ends when |
|---|---|---|
| B.1: `luminus build` checks the root as a build (`failing.md`, B11) | Done. 20 to 40 lines estimated; the command and its tests | the seven examples that say LUS4018 from the command line check there as the runner checks them |
| B.2: the walk of copies read whole | Not started. A reading and a count, no code landed | the design says, from the code, that the walk visits what the lowering needs, that writing needs no second walk and that a check that is no build pays nothing; or it says which of the three fails |
| B.3: the erased copies, to the first program | Not started. Cut into rows here by B.2, sized from the reading | `luminus dump copies` prints the copies of `examples/hello.lus` |
| B.4: the rest of the erased copies, with one copy for each instance (E4) | Not started. Sized by B.2 | every example built by the runner keeps its copies |
| B.5: the code form, designed for this architecture | Not started. A design | the design of the form between the erased copies and LLVM, with its moves sized |
| The moves after (a program runs, control and memory, as fast as C, the rest of `compilation.md`, the facts of accesses) | Sized by B.5 | `scratchpad/backend/design.md`, 6 |

## The cache, and what the run pays for nothing

| Task | Size | Ends when |
|---|---|---|
| C.0: each file parsed once in a process | Not started. About 150 lines | `luminus_abstract_syntax` under 3% of the busy samples of the quick run (18.7%) |
| C.1: a check twice gives the same bytes | Not started. A test, about 150 lines, and what it finds | every block of the quick run has the same bytes checked twice, with 1 thread and with 4: partings 0 |
| C.2: module records | Not started. About 700 lines | a quick run with nothing edited checks 0 modules |
| C.3: interfaces, and the cut at a lemma's statement | Not started. About 250 lines | an edit of a library lemma's proof checks again about 2% of the run (64%) |

## What the compiler still gets wrong

| Task | Size | Ends when |
|---|---|---|
| F.1: the fixes that are known (`failing.md` A2, B7, B8, C3) and `Plain` (D2) | Not started. 60 to 140 lines | each has its program in `tests/` and leaves `failing.md` |
| F.2: a carried token whose address has steps, inside a loop (B1) | Not started. A design, then 50 to 150 lines | the meetings of `pairs/memory.txt`: 38, then 0 |
| F.3: ranges of an array (B4, B5, B6) | Not started. 140 to 310 lines; B6 needs a design | the three programs pass, each in `tests/` |
| The rest of `failing.md` | Not sized | sized after F.3, from what is left |
