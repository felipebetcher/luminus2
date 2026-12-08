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
| B.2.1: one rule of whether a part is code | Done: `scratchpad/backend/what_runs.md`. The rule is the count's (`Given`, `held_standing`), asked by the walk of copies at each part, at the copy's values. The owner read the three points of the text: O1 and O3 in B.2.2 and B.2.3, O2 in B.2.4 | the design says where the rule is written, what reads it, what it costs, and what a check would newly walk and refuse |
| B.2.2: the walk of copies asks the count's rule of a position. `Given` and `held_standing` become a rules-only function of `luminus_rules_use_count`; the walk calls it at the copy for a bound value, an argument, a field of a constructor and a field of a tuple; a binder's class decides only its layout. The three programs of A3 in `tests/externals/`, marked LUS6008 | Done. The walk asks the count's rule at a bound value, an argument (of a tracked function too, where code runs) and a field of a constructor, a field of a tuple in B.2.3; a part stands where the count's position does (`Stands`). The rule of what a callee builds moves to conversion (`builds`). compilation.md's first sentence speaks of what is in the program, and a call runs whatever the class of what it gives back (the owner on O1) | the three programs are refused; A3 leaves `failing.md`; the quick run says what it says today otherwise |
| B.2.3: a field of a tuple held `ghost` (`what_runs.md`, O3) | Done. The owner read O3: a field held `ghost` of a tuple in the program is an erased position, and theory.md, Counting, says so. The walk asks the count's rule at each field where it knows the tuple's type; a part carries its type where the walk knows it | program 4 says what the text says |
| B.2.4: T2 of `what_runs.md`: a call of a total definition whose result has no byte at the copy and whose copy reaches no `external` is no code; the copy keeps whether it reaches one | Not started; nothing needs it, and LLVM removes a call with no effect and no result. The owner's reading of O2: an instruction of the backend's table that reads and writes no memory is not an `external` for T2, and "reaches" is read at the copy. 150 to 300 lines in `copies/` and the set of copies | a program whose only stop is in such a copy is accepted, and the erased copies leave the call out |
| B.3: the erased copies, to the first program | The rows B.3.1 to B.3.5, sized from the reading: about 1,100 to 1,900 new lines | `luminus dump copies` prints the copies of `examples/hello.lus` |
| B.3.1: `copies.rs` becomes the folder `copies/`: the demand and its set, the walk of a copy, sequences and cases, the cycles | Done. A move: 1,240 lines moved, under 60 new | the build and the tidy; nothing changes what it says |
| B.3.2: the crate `luminus_copies`, data only, of group base: the copies of a build as flat arrays (copies, nodes, declared functions, constants) for the forms of `hello.lus`: a sequence, a value bound to a slot, a call of a copy or of a declared function, a constant's bytes, a local, an erased part; `CType` moves into it from `luminus_rules_layout`. `compiler/architecture.md` and the tidy's walls say it | Done. `luminus_copies` holds the copies (declared, then their body written), the nodes (erased, a local, a constant, an address of read-only data, a call of a copy or a declared function given one node for each binder, a sequence, a bind to a slot or to none), one pool of lists, the declared functions with their `Prototype` and the constants as bytes. `CType` and `Prototype` move into it; what does not cross stays a rule of `crossing.rs` (`refusals`) | the build, the tidy, and `luminus_rules_layout` reading `CType` from it |
| B.3.3: in a build, the walk of copies starts at `main`: the rules note `main` where they decide its type (`main_fits`), its block's end walks it as a copy with no value, a definition with no instance binder is demanded there as the copy whose every value is none, and a definition named as a value as a call of it would be. A check that is no build walks what it walks today | Done. Typing's `main_of_build` decides the type of `main` of a build and demands its copy with no value; its block's end walks it in build mode, where a callee with no instance binder and a definition named as a value are demanded too (`demanded`, `in_build`). The walk reads a scrutinee with no definition opened (`settled_forced`), so it never runs the program to choose an arm | the quick run says what it says today, every example built by the runner included |
| B.3.4: the walk writes the erased copies of a build, in the same loop: each part carries the node it fills; a sequence, a bind, the arguments that run, the copy or declared function called with its prototype, a constant's value; a form not written yet is a node that says so | Not started. 500 to 800 lines in `luminus_rules` (`copies/`), and `has_layout` and `stuck_at` giving what they compute | the copies of `hello.lus` are written with no node left unwritten |
| B.3.5: `luminus dump copies FILE`: builds FILE, carries the written copies from the end of `main`'s block to the report, and prints them | Not started. 200 to 350 lines (`luminus_checker`, `luminus_cli`, a test in `tests/command.rs`) | `luminus dump copies --root std=library examples/hello.lus` prints `main` and its two calls of `puts` |
| B.4: the rest of the erased copies, with one copy for each instance (E4) | The rows B.4.1 to B.4.5: about 1,600 to 2,700 lines | every example built by the runner keeps its copies |
| B.4.1: every form that runs written: `match` and cases, loops and their labels, tuples and projections, the primitives of memory, casts, functions that run written in a body, constants of every value form, each keeping the addresses inside it (a function value, the address of another constant) beside its bytes, for the relocations (`code_form.md`, 6) | Not started. 800 to 1,200 lines | the copies of `binary_search.lus` are written with no node left unwritten |
| B.4.2: the layout of each binder, parameter and result kept as data, read from the prelude's `Layout` that `has_layout` computes, with the machine kind of each scalar (an integer's width and sign, a float's precision, a vector's lanes and width, a byte, an address, a code address); each layout written once by its shape and named by an index, which every binder reads (`code_form.md`, 6) | Not started. 300 to 500 lines | the dump prints each layout, and a test compares the offsets and sizes of the types a C program can name with `clang`'s |
| B.4.3: the symbols of the root module are roots beside `main`, and a build keeps one set of the copies it walked, so a copy two roots reach is walked once | Not started. 200 to 400 lines | a build walks each copy once, counted in a test |
| B.4.4: one copy for each instance (`failing.md`, E4): two copies whose values differ only in a variable of the program are one | Not started. 200 to 400 lines, and programs in `tests/` | E4 leaves `failing.md` |
| B.4.5: the runner writes the copies of every program it builds, and one with a node left unwritten fails | Not started. 100 to 200 lines | every example and `//~ BUILD` program keeps its copies |
| B.5: the code form, designed for this architecture | Done: `scratchpad/backend/code_form.md`. The erased copies feed it; B.4.1 must also write the addresses inside a constant, and B.4.2 each scalar's float precision or vector lanes and each layout once by its shape | the design of the form between the erased copies and LLVM, with its moves sized |
| B.6: the rows of the backend's table, by role: a closed list of its instructions in a base crate, the row a role plays (`role_table.rs`), and the run's table from each declared member the copies call to its row or its C symbol, handed beside the copies. `puts` and `exit` play theirs. At a build, a call of a library external with no row is LUS9003 | Not started. 250 to 450 lines | `luminus dump copies` prints the row of `puts` at both calls of `hello.lus` |
| B.7: the code form in `luminus_backend`: its arrays, builder, verifier (the claimed dominators, uses, types) and printer; the lowering of a sequence, a bind, a call of a copy, of a row and of a C function over scalars, an integer, a string literal, `main` as the C entry; `luminus dump code FILE` | Not started. 1,500 to 2,250 lines | `luminus dump code --root std=library examples/hello.lus` prints `main` and its two calls of `puts`, verified |
| B.8: LLVM text: the table of targets, the emitter for B.7's forms, the driver of `clang` in `luminus_cli` (`-O2 -ffp-contract=off`, `-l`, `-L`, inputs), `luminus build -o`, `luminus run`, `--emit-ir`, a test that `clang` reads every construct the emitter writes, and the runner's mark of what a built program prints and its status, in `tests/CLAUDE.md`. A run with no `clang` fails | Not started. 900 to 1,450 lines | `luminus run --root std=library examples/hello.lus` prints `hello` and `world`, and the runner runs it |
| B.9: values and control: the rows of `fixed_integers.lus` with their facts; a record as its leaves; a variant as its scalars in the tag, niche and untagged shapes; `match` as a branch or a switch; loops in place with one end of a turn; labels; calls between copies with several results; the cycles, `tailcc` and `musttail`; a function in a body called other than in tail position, lifted; function values and their C entries | Not started. 1,650 to 2,650 lines | `bits.lus` and `widths.lus` run, and programs in `tests/` of loops, labels and a cycle of tail calls a million turns deep run in constant stack |
| B.10: memory: `Pointer`, reads and writes of records and variants, `index`, `slice`, field steps, locals with an address as slots, array literals, constants in read-only data with their addresses, values over the bound of leaves held in a slot; the rows of `memory.lus` and `bytes.lus` | Not started. 1,100 to 1,800 lines | `binary_search.lus`, `tagged`, `table`, `slots`, `same_cell`, `lend`, `heap` and `words` run |
| B.11: the C ABI of structs and vectors on `arm64-apple` and `x86_64-linux`, in the emitter, each answer checked against the `declare` line `clang -S -emit-llvm` writes | Not started. 700 to 1,100 lines | every declared function of `tests/externals` crosses as `clang` says, on both targets |
| B.12: as fast as C: the matched callee in place, the facts of section 3 of `code_form.md` written in one place with `--no-attributes`, the runner running each program both ways, and the measure of instructions retired against C | Not started. 700 to 1,200 lines | `binary_search.lus` at 1.00 of its C or under, and every program prints the same with and without facts |
| B.13: the old `bench/` written again in the language, each beside its C | Not started. 1,700 to 4,000 lines in 17 programs | a table of every benchmark against C |
| B.14: the rest of `compilation.md`: floats and vectors, atomics with the arm64 barriers, `spawn` and `join`, static cells and declared values, `device` as volatile, C functions with `...`, the symbols of the root module, the stack of `alloca`, and the copies of held values elided | Not started. 1,350 to 2,300 lines | every example builds, and every example that runs here runs |
| B.15: the facts of accesses (`design.md`, 5.6): the rule in the rules, read as `noalias`, `readonly` and `dereferenceable` | Not started. A design first: when `noalias` is sound beside `from_exposed` is not settled | measured on the benchmarks with and without |

## The cache, and what the run pays for nothing

| Task | Size | Ends when |
|---|---|---|
| C.0: each file parsed once in a process | Done, `004cee210`, 77 lines in, 19 out. The quick run: 1,422.9 G instructions before, 1,160.2 G after | `luminus_abstract_syntax` 1.2% of the busy samples of the quick run (18.7%) |
| C.1: a check twice gives the same bytes | Done, `b649a6792`, 261 lines in, 7 out: the switch `twice` of the runner, which compares the levels too | 9,674 blocks of 885 modules, 31 of the library, checked twice with 1 thread and with 4: partings 0 |
| C.2: module records | Not started. About 1,700 lines, each part in `scratchpad/cache/design.md`, 8, move 1: a record gives back the whole module a check makes. Waits for B.4: a record hits only while the crates the check links stand still, and B.3 and B.4 change `luminus_rules`. It serves first the backend's tests, which check the examples before they lower them (the examples alone: 24 s of the quick run, 9 s without `tagged.lus`). Sized again then, from the tables a module holds then | a quick run with nothing edited checks 0 modules |
| C.3: interfaces, and the cut at a lemma's statement | Not started. About 250 lines, after C.2 | an edit of a library lemma's proof checks again about 2% of the run (64%) |

## What a check costs

Opened by the owner on 8 December, with the costliest program first.

| Task | Size | Ends when |
|---|---|---|
| K.1: `examples/tagged.lus` read to where its cost goes (332.6 G instructions alone, 15 s of the 24 s the examples take in the quick run) | Not started. A reading with counts, in `scratchpad/costs/tagged.md`; a fix under about 150 lines that changes no answer lands with it | the document says what repeats, with its count, and the rows that follow with their sizes |

## What the compiler still gets wrong

| Task | Size | Ends when |
|---|---|---|
| F.1: the fixes that are known (`failing.md` A2, B7, B8, C3) | Done: A2 `cd0ab0b64`, B7 `8d3c3878a` and `e005a427a` (17 meetings it broke), B8 `188611e53`, C3 `7b41ece71`. `Plain` (D2) was read to two causes, each a design: row F.7 | each has its program in `tests/` and leaves `failing.md` |
| F.2: a carried token whose address has steps, inside a loop (B1), the first cause | Done: `11473e068`, 41 lines in, 5 out (`scratchpad/specification/b1-design.md`): an address is read again where the search kept a part of the head | the meetings of `pairs/memory.txt`: 38, then 20, all of `mend_named_by_a_field` |
| F.3: ranges of an array, B4 | Done: `1fbb96a5c`, 78 lines in, 16 out. B5 and B6 are rows F.5 and F.4 | `memory/a_slice_given_back_at_the_end_of_its_cell` passes |
| F.4: a range equal to the token only by arithmetic (B6), built from `scratchpad/specification/b6-design.md` | Not started. About 200 lines; the family over a pair is a form the checker writes nowhere yet, so it may be low | the program of B6 passes, in `tests/`, and B6 leaves `failing.md` |
| F.5: the rest after a range, spelled one way by the cut and another by the row of the mend (B5, the second cause, with its first of 3 lines) | Not started. A reading of `memory.md` and of the cut, then the fix, sized by the reading | the program of B5 passes, in `tests/`, and B5 leaves `failing.md` |
| F.6: a part of a field's type made under the fields before it (B1, the second cause; a range carried through two loops beside it) | Not started. A design with its size; likely past 300 lines | the meetings of `pairs/memory.txt`: 20, then 0 |
| F.7: `Plain` (D2): the index, which reaches `bytes.lus`, three lemmas and `model/`; the array, one reader of an instance for a goal that is a judgment | Not started. Each half a design | `Plain(Sized(0))` holds and `Plain(Array(Tok, 3))` says LUS3005 |
| The rest of `failing.md` | Not sized | sized after F.6, from what is left |
