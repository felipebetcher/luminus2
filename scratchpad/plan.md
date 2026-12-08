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
| B.2: the walk of copies read whole | Done: `scratchpad/backend/design.md`, "The erased copies, read". (a) and (b) fail: the walk skips a call that runs whose result is held at `tracked`, by a rule of what runs of its own; (c) holds | the design says, from the code, that the walk visits what the lowering needs, that writing needs no second walk and that a check that is no build pays nothing; or it says which of the three fails |
| B.3: the erased copies, to the first program | The rows B.3.1 to B.3.5, sized from the reading: about 1,100 to 1,900 new lines | `luminus dump copies` prints the copies of `examples/hello.lus` |
| B.3.1: `copies.rs` becomes the folder `copies/`: the demand and its set, the walk of a copy, sequences and cases, the cycles | Done. A move: 1,240 lines moved, under 60 new | the build and the tidy; nothing changes what it says |
| B.3.2: the crate `luminus_copies`, data only, of group base: the copies of a build as flat arrays (copies, nodes, declared functions, constants) for the forms of `hello.lus`: a sequence, a value bound to a slot, a call of a copy or of a declared function, a constant's bytes, a local, an erased part; `CType` moves into it from `luminus_rules_layout`. `compiler/architecture.md` and the tidy's walls say it | Waits on one rule of what runs (B.2). 250 to 400 lines in 3 or 4 files, and the table | the build, the tidy, and `luminus_rules_layout` reading `CType` from it |
| B.3.3: in a build, the walk of copies starts at `main`: the rules note `main` where they decide its type (`main_fits`), its block's end walks it as a copy with no value, a definition with no instance binder is demanded there as the copy whose every value is none, and a definition named as a value as a call of it would be. A check that is no build walks what it walks today | Waits on one rule of what runs (B.2). 150 to 300 lines in 4 or 5 files (`luminus_rules`, `luminus_rules_use_count`, `luminus_rules_typing`) | the quick run says what it says today, every example built by the runner included |
| B.3.4: the walk writes the erased copies of a build, in the same loop: each part carries the node it fills; a sequence, a bind, the arguments that run, the copy or declared function called with its prototype, a constant's value; a form not written yet is a node that says so | Waits on one rule of what runs (B.2). 500 to 800 lines in `luminus_rules` (`copies/`), and `has_layout` and `stuck_at` giving what they compute | the copies of `hello.lus` are written with no node left unwritten |
| B.3.5: `luminus dump copies FILE`: builds FILE, carries the written copies from the end of `main`'s block to the report, and prints them | Waits on one rule of what runs (B.2). 200 to 350 lines (`luminus_checker`, `luminus_cli`, a test in `tests/command.rs`) | `luminus dump copies --root std=library examples/hello.lus` prints `main` and its two calls of `puts` |
| B.4: the rest of the erased copies, with one copy for each instance (E4) | The rows B.4.1 to B.4.5: about 1,600 to 2,700 lines | every example built by the runner keeps its copies |
| B.4.1: every form that runs written: `match` and cases, loops and their labels, tuples and projections, the primitives of memory, casts, functions that run written in a body, constants of every value form | Not started. 800 to 1,200 lines | the copies of `binary_search.lus` are written with no node left unwritten |
| B.4.2: the layout of each binder, parameter and result kept as data, read from the prelude's `Layout` that `has_layout` computes, with the kind of each scalar | Not started. 300 to 500 lines | the dump prints each layout, and a test compares the offsets and sizes of the types a C program can name with `clang`'s |
| B.4.3: the symbols of the root module are roots beside `main`, and a build keeps one set of the copies it walked, so a copy two roots reach is walked once | Not started. 200 to 400 lines | a build walks each copy once, counted in a test |
| B.4.4: one copy for each instance (`failing.md`, E4): two copies whose values differ only in a variable of the program are one | Not started. 200 to 400 lines, and programs in `tests/` | E4 leaves `failing.md` |
| B.4.5: the runner writes the copies of every program it builds, and one with a node left unwritten fails | Not started. 100 to 200 lines | every example and `//~ BUILD` program keeps its copies |
| B.5: the code form, designed for this architecture | Not started. A design | the design of the form between the erased copies and LLVM, with its moves sized |
| The moves after (a program runs, control and memory, as fast as C, the rest of `compilation.md`, the facts of accesses) | Sized by B.5 | `scratchpad/backend/design.md`, 6 |

## The cache, and what the run pays for nothing

| Task | Size | Ends when |
|---|---|---|
| C.0: each file parsed once in a process | Done, `004cee210`, 77 lines in, 19 out. The quick run: 1,422.9 G instructions before, 1,160.2 G after | `luminus_abstract_syntax` 1.2% of the busy samples of the quick run (18.7%) |
| C.1: a check twice gives the same bytes | Done, `b649a6792`, 261 lines in, 7 out: the switch `twice` of the runner, which compares the levels too | 9,674 blocks of 885 modules, 31 of the library, checked twice with 1 thread and with 4: partings 0 |
| C.2: module records | Not started. About 1,700 lines, each part in `scratchpad/cache/design.md`, 8, move 1: a record gives back the whole module a check makes. Waits for B.4: a record hits only while the crates the check links stand still, and B.3 and B.4 change `luminus_rules`. It serves first the backend's tests, which check the examples before they lower them (the examples alone: 24 s of the quick run, 9 s without `tagged.lus`). Sized again then, from the tables a module holds then | a quick run with nothing edited checks 0 modules |
| C.3: interfaces, and the cut at a lemma's statement | Not started. About 250 lines, after C.2 | an edit of a library lemma's proof checks again about 2% of the run (64%) |

## What the compiler still gets wrong

| Task | Size | Ends when |
|---|---|---|
| F.1: the fixes that are known (`failing.md` A2, B7, B8, C3) and `Plain` (D2) | Not started. 60 to 140 lines | each has its program in `tests/` and leaves `failing.md` |
| F.2: a carried token whose address has steps, inside a loop (B1) | Not started. A design, then 50 to 150 lines | the meetings of `pairs/memory.txt`: 38, then 0 |
| F.3: ranges of an array (B4, B5, B6) | Not started. 140 to 310 lines; B6 needs a design | the three programs pass, each in `tests/` |
| The rest of `failing.md` | Not sized | sized after F.3, from what is left |
