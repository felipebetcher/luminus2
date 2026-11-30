# Where the defects came from

The base for choosing what to restructure. Three sources: every commit
whose subject starts with `fix` (437, 2026-11-11 to 2026-11-29), the
defects the hunts found (`scratchpad/specification/README.md`), and what
fails now (`scratchpad/specification/failing.md`). Nothing here is fixed.

Of the 437 fixes, 58 are not defects of the compiler: 19 of the library,
the model or the examples, 11 of tooling, 9 of the text or the table of
codes, 11 landings or cherry-picks of a fix already counted, 5 repairs of
a merge, 2 reverts and 1 cleanup. The other 379 are defects of the
compiler, 7 of them in its test tools (the oracle, the meetings). Every
count below is of those 379 unless it says otherwise.

What the compiler did (the kind of a row):

| Kind | | Rows |
|---|---|---|
| S | accepted what the text refuses | 60 |
| Sl | could accept what the text refuses: a driver could reach it, no program did | 16 |
| R | refused what the text accepts | 166 |
| F | faulted: LUS9003, LUS7001 (the kernel refused what the elaborator wrote), a panic, a stack overflow | 76 |
| W | said the wrong code, place or message | 34 |
| B | ran out a budget, or cost far more than the change should | 20 |
| I | a defect of a test tool | 7 |

The 58 rows that are no defect of the compiler have kind L (the library,
the model or an example was wrong), T (the text or the table of codes),
I (tooling), or none (a landing of a fix already counted). A row of the
text keeps the kind of what the compiler said where the text moved it: R,
S or W.

## Causes ranked by count

Each row has one cause, the one the fix removed. The classes are those
the rows fall into; the hypothesis of six was tested against them, not
assumed.

| Class | Rows | S | Sl | R | F | W | B | I |
|---|---|---|---|---|---|---|---|---|
| (a) one rule written in several places | 107 | 14 | 1 | 52 | 29 | 7 | 1 | 3 |
| — a1: the checker and the rules each run it | 28 | 7 | 1 | 10 | 6 | 1 | 0 | 3 |
| — a2: several readers of one question on one side | 69 | 7 | 0 | 42 | 13 | 6 | 1 | 0 |
| — a3: the term written back is not the term checked | 10 | 0 | 0 | 0 | 10 | 0 | 0 | 0 |
| (b) known by shape, name or position, not by identity | 40 | 6 | 2 | 20 | 8 | 2 | 0 | 2 |
| a type or a default admits what the rule tells apart | 30 | 4 | 4 | 14 | 6 | 1 | 0 | 1 |
| answered where it should wait | 26 | 1 | 0 | 19 | 6 | 0 | 0 | 0 |
| state that outlives what it rests on | 24 | 7 | 0 | 14 | 0 | 1 | 2 | 0 |
| (c) a guard that holds because of something elsewhere | 22 | 8 | 9 | 1 | 3 | 0 | 0 | 1 |
| a limit that answers, or a recursion with no bound | 19 | 1 | 0 | 3 | 8 | 4 | 3 | 0 |
| the answer follows the order work is done in | 15 | 0 | 0 | 7 | 2 | 6 | 0 | 0 |
| the algorithm repeats work | 14 | 0 | 0 | 0 | 0 | 0 | 14 | 0 |
| (e) the checker's computation meets code that runs, with no gate | 10 | 8 | 0 | 1 | 0 | 1 | 0 | 0 |
| (d) and (f): values one by a relation or an index, taken apart by their constructors | 6 | 5 | 0 | 1 | 0 | 0 | 0 | 0 |
| fits none: the rule was written for the programs at hand | 63 | 5 | 0 | 33 | 13 | 12 | 0 | 0 |
| fits none: a proof position skipped | 3 | 1 | 0 | 1 | 1 | 0 | 0 | 0 |

What each class is, and what the hypothesis became:

- **(a) One rule written in several places: 107.** The hypothesis holds,
  and it is the largest class by far. It divides three ways, and the
  three have different cures. a1: the elaborator and the kernel each ran
  a rule (which parts only check, how a use is logged, which branches a
  take holds), and the kernel caught the difference as LUS7001, or did
  not (`21b4ffa54`, `be31b3e43`). a2: two functions of one side answer
  one question, as six readers of the constructors of a scrutinee
  (`97dd92dae`), five loops reading a goal's head (`ddf2121f3`), two
  readers of whether a value names a binder given last (`ebcc8338b`).
  Nearly every a2 fix ends "now one function". a3: quote or the writer
  restates how the rule typed a term, and writes another term
  (`0d041b2c6`, `46cdd41e0`, `8cf0e0942`); all ten are faults.
- **(b) Known by shape, name or position: 40.** Holds. A local found by
  its name (`57e047ee9`, `6721762aa`), a binder by its level
  (`0a9f1a3f3`, `d91b3e55d`), a constructor by its number (`0ff54989b`,
  `9bf00675a`), the body by "the first function typed" (`07de80c67`), a
  capture by "the last noted" (`bc891e7f4`), a kind by the written form
  of a type (`6c304c99f`), a call by its written head (`9345fe52e`).
- **A type or a default admits what the rule tells apart: 30.** Not in
  the hypothesis. One flag or position with two meanings ("no code is
  emitted" read as "nothing runs", `3a65f5bb0`; "counts nothing" read as
  "erased", `04e1f03ba`; `None` for three things, `c7c5342d2`); a
  builder's default mark or kind that a caller forgot to set
  (`26fa11bbd`, `0314db3dd`, `7b34d22b2`, `ae9a9c075`); a catch-all arm
  over forms (`0ebe9ca50`, `50d0a750d`); a `Copy` token or a narrow
  integer (`6759a5070`, `a233c4c2d`, `8718baabb`, `4bb99c7bd`).
- **Answered where it should wait: 26.** Not in the hypothesis. A step
  that met an unknown answered yes, no, a default or "no goal" in place
  of waiting: decided holes before their unknowns were solved
  (`40fcb6482`, `d32109c08`, `92f49adbf`), and the readers of a loop's
  head that went round "the door" (`bb68da7e3`, `c16edef89`,
  `ee6e53489`, `6011e7456`).
- **State that outlives what it rests on: 24.** Not in the hypothesis. An
  attempt given up that did not take back a table (`86794e450`,
  `579145a6e`), a cell or memo that outlived the refinement or position
  it read (`265952e60`, `37b399a8b`, `0aaa6afe6`), a walk taken up later
  in a context that had moved on (`c8b5f6268`, `f0eea296d`).
- **(c) A guard that holds because of something elsewhere: 22.** Holds,
  and it is where the soundness is: 17 of 22 are S or Sl. Most came
  after the rules took the verdicts (window d below): a part or a step
  from an attempt given up could be taken (`2d56a85eb`, `8eaaf19a8`), a
  probe and its end were two calls a driver had to pair (`ddeae399c`),
  admission trusted a table the block arrived with (`892fdf5b3`,
  `ff4896c01`), a block that said an error was admitted with its
  definitions assumed (`6fe038a2d`).
- **A limit that answers, or a recursion with no bound: 19.** A bound
  that answered "malformed" or "no answer" in place of refusing
  (`727dd0d65`, `b4e1624d8`, `df1ff914d`, `8f817bc3d`), a saturating sum
  that let a cycle of levels pass (`cf350328e`), and recursions on the
  thread's stack.
- **The answer follows the order work is done in: 15.** The log placed
  an event where it was written, not where it stands (`2bc90b42d`,
  `a1e8fc4b5`); a question asked before what it rests on was walked
  (`d7b2526c2`); the order of a hash map or of an address
  (`1484d1e6a`, `03a43c190`).
- **The algorithm repeats work: 14.** All are budgets: the square of a
  spine's depth (`0783aec05`), a search with no equality step
  (`678d0a8b2`), matching over written values in place of classes
  (`da1e4b2c5`, `028b40ae9`).
- **(e) The checker's computation meets code that runs, with no gate:
  10.** Holds, small, and 8 of 10 are soundness. It took one fix per
  route until `6b4b80800` made one gate; three fixes on 11-29 fixed the
  fix before them (`848694fa6`, `a394516dd`, `6b4b80800`).
- **(d) equality by hand-written rows, and (f) a constructor taken apart
  where the text forbids: 3 and 3.** Each alone is too small to name.
  Together they are one cause: a type whose values are one by something
  other than their constructors (a quotient's relation, an index's
  equation) was read as if by its constructors (`2ae43abaa`,
  `0fea81b82`, `7c67dff9d`, `d7220cb6e`, `9a07d620d`, `346d40162`). Five
  of six are soundness, and all six were found by the hunts, not by the
  suite. Few programs reach them; that is no evidence that the cause is
  rare.
- **Fits none: 66.** 63 rows where the rule, as first written, covered
  the programs the author had: the levels of a mention through other
  blocks (`765155eab`), the attributes of a forward declaration
  (`73083e6a2`), two addresses of two allocations (`214065daf`). Their
  diffs add a case to a rule that was right for the cases it had; I
  found no structure that would have made the case impossible to leave
  out. 3 rows skip a proof position where it mattered (`a4695062c`,
  `334cb0321`, `5e1a41f72`).

What fits the hypothesis: (a) 107, (b) 40, (c) 22, (d) 3, (e) 10, (f)
3, so 185 of 379. Another 128 fall into five classes the hypothesis does
not name. 66 fit no structural class.

Of the 76 rows of kind S or Sl, (c) holds 17, (a) 15, (b) 8, the types
and defaults 8, (e) 8, state 7, (d) and (f) 5, fits none 6, and the
others 2.

## Where they live

A fix counts once for each module where it changed 5 lines or more of
`src`. "Primary" counts each fix once, at the module the defect was in.
The lines are those of the module today. A module that was split counts
toward the file git's rename detection follows (`git log --follow`), so
a fix of the old `front.rs` counts toward `luminus_checker/front.rs` and
`luminus_checker_tokens/in_front.rs` both; they are one row below.

| Module | Fixes | Primary | Lines | Fixes per 1,000 | What it is for |
|---|---|---|---|---|---|
| `luminus_count/log.rs` | 58 | 34 | 3,691 | 15.7 | the log of the count of uses: a value used once is used once on every path |
| `luminus_checker/expression.rs` | 38 | 15 | 2,450 | 15.5 | the walk over an expression of the source |
| `luminus_typing/forms.rs` | 36 | 14 | 3,155 | 11.4 | the rules of typing, and the type of a finished term |
| `luminus_checker_asking/unify.rs` | 26 | 13 | 2,406 | 10.8 | unification: what conversion left blocked, the comparisons that wait |
| `luminus_writer/writes.rs` | 26 | 8 | 935 | 27.8 | the rules that write a term beside a node: a value written back, a hole, a part in front |
| `luminus_typing/quote.rs` | 22 | 12 | 1,878 | 11.7 | quote: a value written back as a term |
| `luminus_checker_search/equality.rs` | 22 | 10 | 4,176 | 5.3 | decided equality: the congruence closure and its rules |
| `luminus_checker/loops.rs` | 21 | 12 | 2,265 | 9.3 | `loop`, a function in a body that calls itself, and the jumps to them |
| `luminus_checker_search/deciders.rs` | 21 | 8 | 2,117 | 9.9 | the deciders of goals: one interface, the table by head, the driver |
| `luminus_checker/definition.rs` | 20 | 7 | 2,750 | 7.3 | the statements of a block, into the members of a frozen block |

Next: `luminus_checker/rows.rs` 19, `luminus_conversion/convert.rs` 19,
`luminus_checker_state/checker.rs` 17, `luminus_checker_search/decided.rs`
15 (17.4 per 1,000), `luminus_checker_tokens/lib.rs` 15, `front.rs` and
`in_front.rs` 12 (10.7 per 1,000), `luminus_checker_tokens/request.rs` 14
(25.9 per 1,000, the densest after `writes.rs`), `luminus_conversion/level.rs`
11 (24.2 per 1,000).

By crate, primary: `luminus_checker` 71 (2.6 per 1,000), `luminus_typing`
59 (2.4), `luminus_count` 50 (5.0, the densest crate),
`luminus_checker_search` 37, `luminus_conversion` 34 (1.3),
`luminus_checker_tokens` 31, `luminus_checker_asking` 22 (3.1),
`luminus_values` 14, `luminus_writer` 13 (3.9), `luminus_rules` 13. The
crates below the rules that hold data (`luminus_structures`,
`luminus_terms`, `luminus_levels`, `luminus_decide`) drew 1.3 per 1,000
or less, as did `luminus_values` and `luminus_conversion`.

`log.rs` is the module of the count, and the count is where one position
meant several things: of its 34 primary rows, 9 are of the class of a
type or a default that admits two meanings, and 5 of the gate.

## What introduced them

The sample: 60 of 382 fixes of the compiler, stratified by the day of
the fix in proportion to the fixes of each day (largest remainder),
drawn with Python's `random.sample`, seed 20261129. For each, `git
blame -w -M -C` on the parent of the fix, over the lines the fix deleted
or changed in `src`; where it only added lines, over the two lines on
each side (the SZZ method of Śliwerski, Zimmermann and Zeller, 2005).
The commit that wrote most of those lines is the one that introduced the
defect. Five were read by hand and moved; the table "The sample" at
the end gives each.

| What introduced the defect | Sampled fixes |
|---|---|
| a feature | 35 |
| a refactor | 12 |
| an earlier fix | 10 |
| a change for speed | 1 |
| no commit: the rule was never written | 2 |
| a move of code between crates | 0 |

- **Features introduce most, and are fixed within a day.** The median
  time from the commit that wrote the lines to the fix is 24 hours for
  a feature; 31 of the 58 with an introducer were fixed within a day.
- **A fix that repairs a fix: 10 of 60, about one in six** (95% interval
  about 9 to 28 percent, so 35 to 107 of the 382). These are fast: the
  median is under an hour from one fix to the next. The messages show
  the chains: `848694fa6` → `a394516dd` → `6b4b80800` (the gate, three
  in one day), `d8adba6db` → `bc891e7f4`, `bcdd91436` → `686bb53e5`,
  `17eed6305` → `d0372a057`, `790a07c31` → `9112398f9`, `40fcb6482` →
  `d32109c08`, `6d3646437` → `2d794a1aa`, `198881dd2` → `a233c4c2d`. In
  each, the first fix was right for the case it was written for and
  wrong at a neighbour: the narrowing of a capture narrowed captures
  made before it, a judgment made where code runs refused a call that
  does not compute.
- **Refactors: 12, half from one.** Six of the twelve were written by
  the refactor of the kernel's shape of 11-27 (`0fb06bdaf`,
  `29770d5e0`, `32aaf9d11`, `568240c46`, `4a90a76b3`, `7444358fb`);
  `25875a3ea` says the same of three more causes it fixed. The median
  time to the fix is 42 hours.
- **Moves of code between crates introduced none.** `git blame -C`
  followed moved lines to the commit that wrote them; in two sampled
  fixes some lines were last touched by the rename `6c87d3bbf`, which
  wrote no defect there.

## Over time

By the date written (author date). "Compiler" is the rows of this
document; "Fixes" counts every `fix` subject, landings included.

| Day | Features | Fixes | Refactors | Compiler | F | S and Sl | Share of fixes |
|---|---|---|---|---|---|---|---|
| 11-11 | 85 | 20 | 5 | 18 | 3 | 1 | 0.19 |
| 11-12 | 37 | 39 | 30 | 38 | 14 | 3 | 0.51 |
| 11-13 | 36 | 24 | 3 | 23 | 7 | 0 | 0.40 |
| 11-14 | 68 | 19 | 18 | 11 | 4 | 2 | 0.22 |
| 11-15 | 96 | 89 | 28 | 78 | 16 | 12 | 0.48 |
| 11-16 | 1 | 4 | 1 | 4 | 0 | 0 | |
| 11-26 | 0 | 7 | 6 | 7 | 2 | 4 | |
| 11-27 | 57 | 81 | 85 | 65 | 18 | 7 | 0.59 |
| 11-28 | 28 | 93 | 45 | 83 | 12 | 21 | 0.77 |
| 11-29 | 5 | 61 | 56 | 52 | 0 | 26 | 0.92 |

The share is fixes over fixes and features. It rises. On the days of
features (11-11, 11-14) it is low, and on the days after it is high: the
fixes follow the features by about a day, as the sample says. It does not
fall after a restructuring, but what is fixed changes. Four windows:

| Window | Compiler fixes | F | S | Sl | a1 | (c) | (e) | (d), (f) |
|---|---|---|---|---|---|---|---|---|
| a: 11-11 to 11-16 | 172 | 44 | 18 | 0 | 14 | 4 | 3 | 1 |
| b: 11-26 to the kernel's shape (11-27 14:08) | 23 | 6 | 7 | 1 | 2 | 3 | 0 | 0 |
| c: the kernel's shape to one check (11-28 18:59) | 116 | 26 | 10 | 0 | 9 | 4 | 0 | 0 |
| d: one check and the split into crates | 68 | 0 | 25 | 15 | 3 | 11 | 7 | 5 |

- **Faults stop with one check.** Before it, one fix in four was a
  fault, mostly the kernel refusing a term the elaborator wrote. After
  `201d4c67e`, where the rules write every term and admit the block from
  the check that ended, no fix is a fault, and a1 falls to three fixes,
  each removing a last copy (`113e85b56`, `c5dee5ae3`, `01ce23392`).
- **Soundness rises in window d** because the work changed: the hunts
  ran then, and the 15 Sl rows are the rules closing what a driver could
  do once they held the verdicts. It is no sign the code got worse.
- **The split into crates** (11-28 evening to 11-29 morning) came with no
  fix of its own kind: no sampled defect was written by a move.

## What the data says to change

Only where rows stand behind it, largest first.

- **A term that only checks, put where the rules infer, and a term
  written back that is not the term checked: 11 rows, all faults.** Four
  routes put a function or a tuple where the rules infer its type (the
  solution of an unknown `91bf00b00`, quote `3475b2382`, the freeze
  `f7547e0c2`, an operand `9fe09d765`), and `c35012c4f` made the same
  mistake between the two drivers. Quote and the writer restated how a
  rule typed a `match` or a proof by cases and wrote another term (6
  rows). One structure: a term type that tells a term that infers from
  one that only checks, so no writer can put the second where the first
  goes; and a writer that reads how the rule typed (its probe, as
  `8cf0e0942` does) in place of restating it.
- **One function for each question, and nothing above can ask it
  another way: 69 rows (a2).** The fixes already did this one question
  at a time, each after two to six copies had drifted: how the deciders
  read a value against how conversion reads it (9 rows: `bde031323`,
  `9cd5eb54c`, `13839dc10`, `f217846f4`, `e96035798`, `fe3e1b86a`,
  `cc609eca8`, `c985567aa`, `9e8f14421`), which constructor a value is
  of (7: `4b9362f9b`, `c16c50af5`, `97dd92dae`, `cd92bab80`,
  `f2bdcc0e6`, `f3e4e3df1`, `a50c5985d`), which unknowns a comparison
  reads (7: `5d76ba1a7`, `e7ce7421d`, `6c719c4aa`, `09436161d`,
  `d5214823d`, `a03f53f2d`, `ebcc8338b`), the ways out of a block (3),
  one error made in several places (4). What made the last of them
  impossible was not the structure test's list alone but the answer
  being private to the lower crate (`6011e7456`: the yes or no of a
  comparison as it stands is the rules' own). The data supports that as
  the rule for every question two crates ask.
- **Where a value stands, as one type with a variant for each meaning:
  10 rows of the count.** "Erased", "nothing runs", "no code is
  emitted", "counts nothing", "held ghost by its class", "a type
  position", "a read back" were read off one flag or one position, and
  each fix split one pair (`f2e700f44`, `3a65f5bb0`, `04e1f03ba`,
  `4a3cb85c8`, `3c1a64444`, `55c64a94e`, `6e0ef634a`, `02e597484`, and
  of what runs `673456023`, `111102fab`). One enum in `luminus_count`
  that names each, with no default, would have made each pair two
  values.
- **No default where the caller must say: 9 rows.** A binder or a
  function the writer makes takes a default mark or kind (4 rows:
  `26fa11bbd`, `0314db3dd`, `7b34d22b2`, `ae9a9c075`); a match over
  forms has a catch-all arm (5 rows: `0ebe9ca50`, `33fbbd22f`,
  `41f9a6992`, `00f116f07`, `50d0a750d`). The mark and the kind as
  arguments with no default, and no catch-all arm in a match over the
  forms of a term or a value.
- **Identity in place of shape: 13 rows of the 40 of (b).** A local by
  its name, a binder by its level, a constructor by its number, a step
  by its place in a list, the body as "the first function", a capture as
  "the last noted". Serials for binders (`0a9f1a3f3`, `d91b3e55d`) and
  tables of the library's constructors (`0ff54989b`, `9bf00675a`) and
  locals by origin (`57e047ee9`) did this for five of them. 18 rows more read a
  value by how it is written where they should read what it is (a kind
  by the form of a type, a call by its written head, a type by its
  head); I see no single structure for those but a rule that classifies
  values, never syntax.
- **A step that meets an unknown is kept where it stood: 20 of the 26
  rows that answered where they should wait.** 11 are readers of a
  loop's head that went round the door; `6011e7456` made the answer of a
  comparison as it stands three-valued and private, and
  `loops/trace_at_an_exit.lus` still fails on the door (failing.md). 9
  are decided holes that answered before their unknowns were solved.
- **One trail for every field, and answers that keep what they read: 16
  rows of the 24 of state.** 8 were tables an attempt did not take back,
  which `579145a6e` closed by making every field name how it comes back;
  8 were memos that outlived what they read, which the region's reads
  (`Follows`) close one memo at a time.
- **One gate between the checker's computation and code: 10 rows.**
  Done (`6b4b80800`); it covers all ten.
- **Values one by a relation, read by their constructors: 6 rows.** Done:
  `values_of.rs` and its evidence `ByConstructors`, which unification,
  the rows, eta and conflict now hold (`9a07d620d`, `346d40162`).
  `equality/decided_errors.lus` still fails on the checker's search of
  decided equality, which does not ask it.
- **A limit only refuses: 19 rows.** The structure test for recursion
  with no guard (`c6a35d7ff`) came on day two; three overflows followed
  it (`e8382ee00`, `5f76db5ac`, `06d886f12`). Four rows read a bound as
  an answer (`b4e1624d8`, `df1ff914d`, `8f817bc3d`, `d10e3c4af`); a
  refusal that holds the bound apart from "no", which the structure test
  forbids to read as no answer (`d10e3c4af`), closes that kind.

No row supports a change of the 63 that fit none: each is a rule that
was right for the programs it was written against.

## What I did not read

- 282 of the 379 rows of the compiler rest on the message: 236 on the
  message alone, 46 on the message and the blame of the sample. The
  bodies here are long (92 words on average) and most name the cause;
  where a body named none I read the diff. 97 rows rest on the diff (all
  the rows that fit none, all with no body, and those I reclassified).
- I read the diffs of `src` only, the changed lines with no context, and
  for large fixes only the first 12 to 30 lines.
- I did not read the tests a fix added, the second parent of a landing,
  or the fixes of the library and the model beyond their messages.
- The cause of a row is mine; where two causes fit I chose the one the
  fix removed. a1 against a2, and (c) against the types, are the closest
  calls.
- A module that was split counts toward the file rename detection
  follows. Counts per module before 11-28 are of the old file's share.
- The sample is 60; the share of fixes of fixes is known to within about
  ten points either way.
- Of what fails now, the faults not reduced and the errors "not read to
  one cause" in failing.md have no class.

## The hunts

Each defect the hunts found, and its row.

| Hunt | Defect | Row or entry |
|---|---|---|
| 1 | a path read of a cell not full says LUS2001, not LUS4005 | failing: `memory/path_read_not_full.lus` |
| 1 | `checker_heap()` where code runs gave a `Heap` from nothing | `848694fa6`, `6b4b80800` |
| 1 | a key of a token type is not counted in its body | `20e5b7c6d` |
| 1 | an address of the checker's memory reached code through a call | `848694fa6` |
| 1 | a read through a field address after the tag is rewritten faults | failing: `memory/field_address_after_the_tag.lus` |
| 1 | `.Class` taken apart by unification | `0fea81b82` |
| 1 | two quotient types, two applications of an indexed `type`, made equal by their fields | `7c67dff9d`, `d7220cb6e` |
| 1 | a hole of a tracked function type written erased | `ae9a9c075` |
| 1 | a field of an objective type that is no parameter was LUS2047 | `26db542b8` |
| 2 | `Equal` of two types of one former whose sort is a `max` was LUS2006 | `241f4075c`, then `9a07d620d` |
| 2 | a tracked function gave the checker's `Heap` to code; a call through a checker function value accepted | `6b4b80800` |
| 2 | a key of a type used once copied the value into every call | `20e5b7c6d`, `bd5e0df39` |
| 3 | Russell's paradox: `sort <= field` dropped as trivial | `9a5e7e6a4`, `bc666750b` |
| 3 | the text made a declared former injective (Hur's argument) | text, `7fe846427` |
| 3 | a `proposition Type` binder filled with `Natural` by unification | `4092dc623` |
| 3 | `Self` as `left` of `Equal`: positivity read another type by its fields | `f6fdadbea` |
| 3 | decided equality takes apart constructors of a proposition | failing: `equality/decided_errors.lus` |

Of the 17, 13 are rows of the table, 10 of them of soundness. By class:
(e) 5, (d) and (f) 2, (a) 2 (positivity read twice, a level skip in two
walks), (b) 1, (c) 1, the types 1, fits none 1. The hunts found most of
what (d) and (f) hold, and half of (e).

## What fails now

From failing.md, one row for each entry. "How" is failing.md: none of
these was run here.

| Program or class | Kind | Where | Class | Cause |
|---|---|---|---|---|
| `elaboration/errors_apart.lus` | W | `luminus_checker/definition.rs` | order | an error is an early return: the definition stops at the first, and errors that rest on no other are lost |
| `usage/class_errors.lus` | W | `luminus_checker` | order | a binder whose type reads one that failed is still checked; an error said at the declaration |
| `actions/local_with_an_address.lus` | W | `luminus_checker/definition.rs` | order | the hole is decided first and fails, before the faults it rests on are said |
| `tokens/opened_not_full.lus` | F | `luminus_checker_tokens` | a1 | the search proposes a cut the rules refuse |
| `memory/field_address_after_the_tag.lus` | F | `luminus_checker_tokens` | a1 | the search cuts at a constructor the content does not state |
| `inductive/self_under_a_stuck_match.lus` | W | `luminus_checker/expression.rs` | a1 | the checker infers a written type where the rules check it against a sort |
| `memory/uninitialized_as_a_value.lus`, and 4 errors of `table.lus` | R | `luminus_checker/arrays.rs` | a2 | `[e; n]` written two ways, as values and as a list of cells; the rules hold both |
| `elaboration/nothing_fixes.lus` | F | `luminus_checker/loops.rs` | fits none | the type of a loop taken from the first exit whatever it names |
| `operators/unapplied_with_a_proposition.lus` | W | `luminus_checker/expression.rs` | fits none | `fits` asked as a hole at the lambda's binders |
| `meetings/quotients.lus` | F | not read | | |
| `traits/operator_before_its_instance.lus` | F | not read | | |
| `computation/rules_of_a_goal.lus` | R | `luminus_checker_search` | (b) | rules of a goal read only at a head with a decider |
| `traits/declared_ahead.lus` | | text | | the text does not say which rule governs |
| `loops/trace_at_an_exit.lus`, 2 errors of `system.lus` | R | `luminus_checker_asking/heads.rs` | wait | the door keeps what a reading met, not what its answer rests on |
| `memory/path_read_not_full.lus` | W | `luminus_checker/places.rs` | order | the equation is taken apart before the holes the read owes are decided |
| `memory/padding_read.lus` | R, F | not read | | |
| `constants/checker_function_local.lus` | R | `luminus_checker/local.rs` | order | the lifted member's cycle closes after the replay reads the call |
| `traits/instances.lus`, under four rewrites | R | `luminus_checker_asking/instances.rs` | order | the key premise written where the statement stands, not its branch |
| `equality/decided_errors.lus` | W | `luminus_checker_search/equality.rs` | (d), (f) | the search does not ask whether the type's values are one by their constructors |
| 17 errors: a congruence captures what it does not change | R | `luminus_checker_search/equality.rs` | a3 | the certificate is written as a lambda the rule of capture refuses |
| 6: a budget passed | B | `luminus_decide`, `luminus_conversion` | cost | the cone's equalities found a few at a time; a constant computed again at each use; a rule tried before the goal is read |
| 5: a name unapplied at a state used once | R | `luminus_checker/expression.rs` | fits none | the lambda passes only the binders that write no default |
| 4: a fact in a field of a record does not answer `Capturable` | R | `luminus_checker_search/judgment.rs` | state | asked of the binders in scope, not of the hypotheses |
| 4: a comparison in a tracked function read as one that runs | R | `luminus_checker/operators.rs` | types | the operator written as the call that runs wherever it stands |
| 4: an index through a dependent field | R | `luminus_checker/places.rs` | fits none | the field's type not read under the fields before it |
| 3: the content of an invariant from `fill` | R | `luminus_checker_tokens` | fits none | the `Kept` of a call not made of what the body's result finds |
| 2: a field `Filled` of a field before it | F | `luminus_checker` | fits none | the walk writes `Filled` of an erased array |
| 2: a lambda read before its binder's unknown is fixed | R | `luminus_checker` | wait | the lambda is read at once |
| 2: a call of a loop taken up after its front closed | R | `luminus_checker/loops.rs` | order | the moves have no room once the front closed |
| 1: a local with an address read by name | R | `luminus_checker/cells.rs` | fits none | the value written into the cell is not counted |
| 1: a fact of a branch not read in a lambda | R | `luminus_checker_search` | state | the hypotheses of a hole under a lambda |
| 1: the copy of `array_list.new` at its keys | R | `luminus_rules/copies.rs` | not read | |
| 1: the bound of an address in hand | R | not reduced | | |
| `#[role]` missing for `Signal` and the others | R | `luminus_names/role_table.rs` | fits none | the table of roles lacks them |
| a server loop and a turn that waits | R | `luminus_typing/join.rs` | fits none | no rule for a third way a join point ends |

What fails now leans another way than what was fixed. Of the 29 entries
with a cause, order holds 7, where the fixes had 4 percent: the checker
says or decides things before what they rest on. The checker's search
proposing what the rules refuse (a1) holds 3, which is what one check
left: the rules decide, the search still guesses.

## The rows

One row for each commit whose subject starts with `fix`, oldest first. Where is the module today, in `crate/module`. Kind and class are those above; "landing" is a fix counted at the commit it lands.

| # | Commit | Day | What was wrong | Where | Kind | Class | Cause | How |
|---|---|---|---|---|---|---|---|---|
| 1 | `e1b1df950` | 11-11 | library: externals behind operators were private | library/fixed_integers.lus | L | library | the library stated what an old rule of the text said; the text changed and no check ties the two | message |
| 2 | `6f0c17730` | 11-11 | model: Print Assumptions named the wrong lemma; seven lemmas had no line | model/ | L | library | a lemma named by a string that another lemma shares; the table of lemmas is kept by hand | message |
| 3 | `f2e700f44` | 11-11 | a name of ghost class erased the call that gives it | luminus_count/log | R | types | "erased position" was read off the class of the binding; two meanings (held ghost, of ghost class) in one test | message, blame |
| 4 | `765155eab` | 11-11 | levels raised through other blocks not tied when two mentions made one | luminus_conversion/level | R | fits none | the pair of mentions did not record the levels raised on the path; a case of the walk of levels | diff |
| 5 | `448d52a58` | 11-11 | declared type walked outside an erased position; function type kind found again | luminus_typing/forms | R | a1 two drivers | the declared type was typed by each driver its own way, and the kernel's driver found the kind again instead of reading the stated one | message |
| 6 | `4e248f830` | 11-11 | a row reached on several paths reported its fault once per path | luminus_checker/definition | W | fits none | a row is walked once per path, and the diagnostics were not keyed | diff |
| 7 | `497173344` | 11-11 | two forward declarations calling each other were two blocks | luminus_names/blocks | R | fits none | the cycle of mentions skipped a declaration no member had mentioned yet; the walk did not revisit | diff |
| 8 | `88bb0a8e5` | 11-11 | bound of depth larger than the thread stack holds | luminus_work/run | F | limit | a bound of depth set as a constant apart from the stack it protects | message |
| 9 | `0236c4744` | 11-11 | a proof with a data field refused where a proof is expected | luminus_typing/forms | R | fits none | the rule was not given the expected type it needed; it refused every such proof | diff |
| 10 | `27857d712` | 11-11 | dropping a long chain of blocks overflowed the stack | luminus_terms/block | F | limit | recursive Drop through Arc chain; recursion on the thread stack | message |
| 11 | `ff136372e` | 11-11 | recursions with no guard overflowed the stack | luminus_work/rules_in_force | F | limit | each recursion must remember to pass the guard; nothing forces it | message |
| 12 | `9f1bd651e` | 11-11 | default branch did not get the scrutinee; elaborator and kernel logged a place's use differently | luminus_count/log | R | a1 two drivers | the use a name bound to a place makes was logged by the elaborator and the kernel each, and they disagreed (LUS7001) | message, blame |
| 13 | `21b4ffa54` | 11-11 | a proof opened in a block judged against the value's type, not the block's | luminus_typing/forms | S | a1 two drivers | the elaborator judged the opening itself, against another type than the kernel's rule; the kernel caught it (LUS7001) | message |
| 14 | `727dd0d65` | 11-11 | a path of levels refused as malformed past depth 64 | luminus_conversion/level | R | limit | a constant bound answered "malformed" in place of refusing as a budget | message |
| 15 | `e0c755010` | 11-11 | the motive of a match abstracted a proof that converts with everything | luminus_checker/rows | W | (b) shape | the scrutinee was found in the expected type by conversion (by what it equals), not by identity; a proof converts with all | message |
| 16 | `f2668da2d` | 11-11 | a field bound out of a ghost value not held ghost | luminus_count/action | R | fits none | the verdict read the binder's own hold, not the value it came from | diff, blame |
| 17 | `760318d56` | 11-11 | a written sort typed with no level in the walk | luminus_checker/expression | R | a1 two drivers | the elaborator's walk gave a sort its type its own way, not as the kernel's rule gives it | message |
| 18 | `b3a40d79f` | 11-11 | what a run leaves depended on whether a collection ran | luminus_values/evaluate | W | order | the result read state (what is held) that depends on when collection ran | message |
| 19 | `a30a14533` | 11-11 | arithmetic in a proposition met at Natural, not Integer | luminus_checker/operators | R | fits none | the meet of operands was found from operands with a type; an operator has none | diff |
| 20 | `65e8d87b4` | 11-11 | nested match overwrote the slot of the outer match | luminus_count/log | R | state | a mutable slot shared by nested matches, not restored when the inner ends | message |
| 21 | `6c5ee3f49` | 11-12 | self lost where the definition's type is stated apart | luminus_checker/definition | R | (b) shape | self was attached by the syntactic shape (the definition takes its type from the lambda), not by which function is the definition | message |
| 22 | `2ecdd94e9` | 11-12 | elaborator kept its own count of free slots beside the sequence's; LUS9003 | luminus_typing/forms | F | a1 two drivers | two counts of the same room, the elaborator's missing the hypotheses | message |
| 23 | `21123c07f` | 11-12 | a block naming a new value in front not counted | luminus_checker/expression | F | a1 two drivers | the elaborator counted a part bound in front as bound; the kernel reads the statement as written | message, blame |
| 24 | `91bf00b00` | 11-12 | solution of an unknown that is a function written without its type | luminus_checker_asking/unify | F | a3 written is not checked | a function or tuple only checks, and each writer of a term that the rules infer must bind it with its type: the solution of an unknown here (later quote, the freeze, an operand: four routes) | diff |
| 25 | `04fac17cd` | 11-12 | failed definition of a declared-ahead name panicked | luminus_checker/definition | F | fits none | failure path re-declared a member; two meanings of "failed" (body failed vs class refused) | diff |
| 26 | `0ebe9ca50` | 11-12 | a block or match expected Unit had its type found instead of checked | luminus_checker/expression | R | types | a list of forms handed the expected Unit, by hand; a form not listed took the default arm | diff |
| 27 | `b4e1624d8` | 11-12 | rule order walks stopped at constant depth 4096 and answered "no term" | luminus_writer/rule_stands | R | limit | a bound written as a constant that answers in place of refusing | message |
| 28 | `c00064367` | 11-12 | a block past 2^24 nodes panicked | luminus_terms/builder | F | limit | a bound held by an assertion each caller must remember | message |
| 29 | `c6a35d7ff` | 11-12 | seven recursions without a guard | luminus_checker/expression | F | limit | a guard each recursion must remember; a structure test now scans for it | message |
| 30 | `3a65f5bb0` | 11-12 | a branch no value reaches walked as erased | luminus_typing/matching | R | types | one flag with two meanings: "no code is emitted" read as "nothing runs here" | message |
| 31 | `4b9362f9b` | 11-12 | a statement taking apart a declared member's value refused | luminus_values/evaluate | R | a2 two readers | the match and the destructuring statement each read the constructor of a value, differently | message, blame |
| 32 | `88cf918ed` | 11-12 | quote read a branch's hypotheses off the environment | luminus_typing/shape | F | (b) shape | the count was derived from the environment's shape, not from the form that states it | message |
| 33 | `45bc6145b` | 11-12 | conversion handed the unknown the weak head, not the value met | luminus_checker_asking/unify | W | fits none | conversion normalised both sides before solving | diff, blame |
| 34 | `198881dd2` | 11-12 | a name bound in front logged as BEFORE, read as a program variable | luminus_count/log | R | a1 two drivers | an entry meant one thing to the elaborator's log and another to the kernel's replay | message |
| 35 | `c35012c4f` | 11-12 | elaborator bound parts with a type the kernel cannot infer | luminus_typing/forms | F | a1 two drivers | which parts are only checked was decided by the elaborator and by the kernel each | message |
| 36 | `85e1bd361` | 11-12 | freeze raised a solution past a binder made inside a raised term | luminus_terms/block | F | fits none | de Bruijn shifts composed by hand; one raise applied from cutoff zero | diff |
| 37 | `3c256ee36` | 11-12 | evaluation and termination read a piece of a variable differently | luminus_values/value | R | a2 two readers | one reading written twice, by evaluation and by termination | message |
| 38 | `33fbbd22f` | 11-12 | site walk skipped the hypotheses of a respects branch | luminus_conversion/level | R | types | a walk lists the parts of a form by hand; Form::parts already gives them | message |
| 39 | `c364d1e00` | 11-12 | ghost before function read as the binder's class mark | luminus_checker/expression | R | (b) shape | a mark read by its position in the text (head of a binder's type) not by what it modifies | message |
| 40 | `a1dfd7c29` | 11-12 | self taken away for an inner function and never given back | luminus_checker/expression | R | state | a field of the walk set on entry and not restored on exit | message, blame |
| 41 | `a4695062c` | 11-12 | a hypothesis type stated by a branch was not typed; a proof inside it was skipped by conversion | luminus_typing/forms | S | fits none: proof | the driver evaluated an untyped term and relied on conversion, which skips proofs, to check it | message |
| 42 | `65223e632` | 11-12 | library: two externals wrote no `= _` on their keys | library/fixed_integers.lus | L | library | the library writes by hand, per external, what every other external of its kind writes | message |
| 43 | `9b6a2c4cc` | 11-12 | two sequences of two terms stopped at one statement did not convert | luminus_conversion/convert | R | fits none | conversion of stuck sequences was a case written for one term, not derived from the match case | message |
| 44 | `ffb646cc7` | 11-12 | a statement bound in front logged inside the part it was bound for | luminus_count/log | R | a1 two drivers | the kernel walks it among its sequence and the elaborator inside the part: two orders of the same events | message |
| 45 | `107679926` | 11-12 | an opening in front asked its subject before the statement was written | luminus_checker/loops | R | order | the log is a sequence of events whose order each driver must get right by hand | message |
| 46 | `04e1f03ba` | 11-12 | a match where nothing keeps the value held its subject ghost | luminus_count/log | R | types | "counts nothing" was read as "is erased": two meanings of one position | message |
| 47 | `74089d9b1` | 11-12 | a join point's type taken with the writer inside its own name | luminus_typing/join | F | order | de Bruijn position of the writer is implicit state; the term was taken one binder too deep | message, blame |
| 48 | `5ef1a6fc4` | 11-12 | a part handed out every name it writes, so a used-once value was taken twice | luminus_checker/loops | R | fits none | what a part hands on was computed per form by hand in the walk | diff |
| 49 | `8a57f3cb1` | 11-12 | a sequence kept one of three cases of its verdict | luminus_count/log | F | types | a bool kept one case of three verdicts | diff |
| 50 | `4a3cb85c8` | 11-12 | a match nothing keeps on a ghost value was read as erased though its branches spend a token | luminus_count/log | S | types | "nothing keeps the value" read as "nothing runs"; the text was open on it | message |
| 51 | `ac91e2c64` | 11-12 | a loop's carried values lost their marks; compared with the kernel's comparison; a loop with no exit came back | luminus_checker/loops | R | a1 two drivers | the loop is lowered by the elaborator into binders and fields it writes itself, and each property (mark, comparison, end) must be copied over by hand | message |
| 52 | `601bc890a` | 11-12 | a join point's types written over the local outside, not its binders | luminus_checker/loops | R | a2 two readers | three writers of a loop's, a label's and a part's types; now one (Rebinding) | message |
| 53 | `5028d1df0` | 11-12 | a label's result was kept as the opening of its head, and its elimination ran twice | luminus_values/evaluate | F | fits none | the machine stored the result in the wrong slot | diff |
| 54 | `0c4b0ba19` | 11-12 | a statement in front entered the scope twice | luminus_checker/front | F | a2 two readers | the callee and the caller both entered the binding; part of the work in each | message |
| 55 | `2bc90b42d` | 11-12 | label of or-pattern with else bound in front before its subject | luminus_count/log | R | order | the order of log events is kept by each caller; nothing refuses a wrong order | message |
| 56 | `6ad3d22c1` | 11-12 | a value written back where nothing is counted was walked by the kernel, not the elaborator | luminus_writer/writes | W | a1 two drivers | two walks, the kernel's and the elaborator's, of the same value | message |
| 57 | `e1be3d824` | 11-12 | a function with its whole signature did not take the kind of the type expected | luminus_checker/expression | R | fits none | the kind rule was applied to the written form, ignoring the expected type | diff |
| 58 | `e8382ee00` | 11-12 | nested Lexicographic cases decided on the thread's stack | luminus_checker_search/decided | F | limit | a recursion that must remember to nest on the guarded stack | message |
| 59 | `265952e60` | 11-12 | a step of a neutral that read a refinement was cached in its cell | luminus_values/evaluate | S | state | a cache on a value outlived the refinement it rested on; nothing recorded the dependency | message, blame |
| 60 | `07de80c67` | 11-13 | a function in a declared type was taken for the body calls are read against | luminus_typing/termination | R | (b) shape | the body was found as "the first function typed after the caller begins", by order, not identity | message, blame |
| 61 | `65df89731` | 11-13 | library: a borrow written as a block was read as one leaf | library/ | L | library | the library's statement did not say what was meant | message |
| 62 | `40fcb6482` | 11-13 | a decided hole did not read hypotheses that wait on an unknown | luminus_checker_search/decided | R | wait | a step that cannot go on was dropped and asked again with its scope gone, not kept where it stood | message |
| 63 | `5eb59ceb0` | 11-13 | oracle: mark of a join point taken by the first function met | tests/oracle | I | (b) shape | the join point's function recognised as "the next function met", by order | message |
| 64 | `d32109c08` | 11-13 | a decided hole decided before an unknown was solved | luminus_checker_search/decided | F | wait | a goal that met an unknown was read as no goal, not kept waiting where it stood | message, blame |
| 65 | `b323d7a4a` | 11-13 | a record's constructor built at the site of another mention | luminus_typing/forms | F | a2 two readers | the record's constructor and its type were paired by each caller; now the record holds both | message |
| 66 | `0d041b2c6` | 11-13 | a match written back was not the term that was checked | luminus_typing/quote | F | a3 written is not checked | the rule typed the match one way (refined variable) and quote wrote it another | message |
| 67 | `df5ee581d` | 11-13 | a hole's proof found in the scope where the statement ends | luminus_checker_asking/unify | F | wait | the stage ran where the statement ended, not where the unknown was made | message |
| 68 | `c7085116a` | 11-13 | a decided term solved an unknown of its scope over its own binders | luminus_typing/quote | R | wait | an unknown met in quote was solved at once rather than waited on | message |
| 69 | `71869c718` | 11-13 | a mention under a mention with no site written at the outer site | luminus_typing/quote | F | fits none | sites of mentions are paths derived by hand in quote | diff |
| 70 | `707f8dba8` | 11-13 | a record of no field taken apart used nothing; a constructor's parameter given where a value must exist | luminus_count/log | R | fits none | the use of a record was carried by its field names, and a record of none has none | diff |
| 71 | `bde031323` | 11-13 | products of strict facts pushed as non-strict; literal 1 read as unknown | luminus_conversion/reading | R | a2 two readers | the kernel's Multiply knew the strictness; the reading wrote its own product rule | message |
| 72 | `7ef4219e5` | 11-13 | an operand with no type walked before the domain was chosen | luminus_checker/operators | R | order | operands walked in source order before the operation's domain is known | message |
| 73 | `00add3063` | 11-13 | a wait on an unknown ranked above a mention | luminus_conversion/mentions | B | cost | an answer collapsed two facts into one rank | diff |
| 74 | `5f1883e7f` | 11-13 | quote reopened a call without end | luminus_typing/quote | B | limit | a walk bounded only by the stack; no memo of what was met | message |
| 75 | `4c8043d99` | 11-13 | rule 6 gave indices to the telescope of the parameters | luminus_count/action | R | a2 two readers | the fields of a type read by hand, not through fields_of as the class does | message |
| 76 | `86794e450` | 11-13 | an unknown made inside an attempt survived the attempt | luminus_checker_state/checker | R | state | the trail did not hold unknowns; three stages undid them by hand | message |
| 77 | `d4c3bbd45` | 11-13 | a site made for a mention no term writes did not state its import | luminus_writer/writes | F | a2 two readers | two makers of a site outside the builder, each must also state the import | diff |
| 78 | `0766a1e38` | 11-13 | contradicting equations did not decide goals of arithmetic | luminus_checker_search/equality | R | fits none | the closure was asked only for goals of decided equality | diff |
| 79 | `1659e6b1c` | 11-13 | a join point not handed locals whose types name what it carries | luminus_checker/loops | R | a2 two readers | three filters (join point, loop, label) of what each is handed; now one | message |
| 80 | `7e421a55f` | 11-13 | a function type with a key binder lifted as a member | luminus_checker/local | F | (b) shape | `has_key` recognised a member by the form `function`, not by a body | message |
| 81 | `0436ac74b` | 11-13 | a signature and a written type not ended before what they type | luminus_checker/expression | R | a2 two readers | the order "signature ends, then body" was written in the top-level path only; each other place a function is written had its own path | message |
| 82 | `57e047ee9` | 11-13 | a join point, loop and label took locals by name; a hidden or unnamed hypothesis could not be handed | luminus_checker/loops | R | (b) shape | locals identified by their source name, not by their identity | message, blame |
| 83 | `6c304c99f` | 11-13 | a function the checker runs, whose type is behind a name, read by its form | luminus_values/evaluate | R | (b) shape | the kind read off the syntactic form of the declared type, not its value | message |
| 84 | `9cd5eb54c` | 11-14 | decided equality read a list seen as an array as its own atom | luminus_checker_search/equality | R | a2 two readers | the cast `Sized` was read through in one reader (steps of contents) and not in another (the closure) | message |
| 85 | `b64a9b218` | 11-14 | a part writing a local around it walked in the statement's position | luminus_checker/loops | F | a1 two drivers | the elaborator walked the part where the kernel does not; two placements of one part | message |
| 86 | `33f2cf7a4` | 11-14 | a value read of a cell at an exit read after the cell ended | luminus_checker/paths | R | a2 two readers | several ways out of a block (end, break, else) each ended cells; now one (paths.rs, leave) | message, blame |
| 87 | `3475b2382` | 11-14 | quote wrote a tuple or function in place, which only checks | luminus_typing/quote | F | a3 written is not checked | the solution of an unknown already bound such values with a type; quote, a second writer, did not | message |
| 88 | `2dcafb72e` | 11-14 | the ends of a match met where nothing runs | luminus_checker/loops | F | fits none | the meeting of ends ran in every mode | diff |
| 89 | `7a4ea75d9` | 11-14 | library: four proofs of logical.lus wrong against the text | library/logical.lus | L | library | the library was written against a compiler that accepted more than the text | message |
| 90 | `c0d16bd57` | 11-14 | library: zeros of array_of_plain_is_plain were Natural | library/ | L | library | a literal's type where nothing runs differs from where code runs | message |
| 91 | `859fe31d6` | 11-14 | library: Arc new dropped its Heap; get read no field | library/arc.lus | L | library | the library was written before the checker could check it | message |
| 92 | `889f98484` | 11-14 | library: lock and try_lock did not name the outcome | library/mutex.lus | L | library | the library was written before the checker could check it | message |
| 93 | `5f76db5ac` | 11-14 | a crossing value in a loop not read for Unaligned | luminus_rules/crossing | F | limit | a recursion over nested Unaligned on the thread stack; now a loop | diff |
| 94 | `749daf781` | 11-14 | polarity named binders by the type as written | luminus_checker_state/attributes | R | (b) shape | binders read off the syntax of the declared type, not its signature | message |
| 95 | `504b04bfd` | 11-14 | self, Self and a write nothing binds were not LUS1004 | luminus_checker/expression | W | a2 two readers | the refusal of an unknown name written once for names and again, with another code, for self and Self | diff, blame |
| 96 | `936844395` | 11-14 | the labels of types around not named inside a type written apart | luminus_checker/local | R | state | a walk written apart sets the context aside, and what must carry over (the labels) is copied by hand | diff |
| 97 | `69419f513` | 11-14 | model: adequacy of waits lacked the fact no signal is set | model/ | L | library | model proof incomplete | message |
| 98 | `790a07c31` | 11-14 | a declared former read positive in every argument; proved Empty | luminus_rules/positive | S | fits none | an external former stated nothing of polarity, and the default was "positive"; the safe default would refuse | diff |
| 99 | `ad14b5787` | 11-14 | a ghost type held tracked read by its class in fields, not by its fields | luminus_conversion/class | S | a2 two readers | "a ghost type inside tracked is read by its fields" was applied at binders only; each other place that reads a class had its own path | message |
| 100 | `137fba758` | 11-14 | scratchpad: a proof of the model rerun on landing | scratchpad/ | I | tooling | tooling | message |
| 101 | `9112398f9` | 11-15 | Self allowed under a positive (not strict) argument of a declared former | luminus_rules/positive | S | fits none | the polarity table conflated positive with strictly positive | diff, blame |
| 102 | `c6a0833f4` | 11-15 | the oracle's copy of a site lost its mention | luminus_terms/form | F | a2 two readers | a site's path and its mention were two reads, the mention kept as a side effect of copying a term | message |
| 103 | `58eaac624` | 11-15 | the stack bound checked only when a new stack started | luminus_structures/stack | W | limit | a memo (kept stacks) changed an answer; the limit read what was kept, not what was in use | message |
| 104 | `75bbc1fa6` | 11-15 | a member inside a type took the outer label's binders; panic | luminus_checker/local | F | fits none | lifting a member inside a type: what a label closes over not counted as what the member names | diff |
| 105 | `e4c3ea91d` | 11-14 | scratchpad: a refused branch did not hold its place in the queue | scratchpad/ | I | tooling | tooling | message |
| 106 | `2dd607603` | 11-14 | scratchpad: two branches refused each other forever | scratchpad/ | I | tooling | tooling | message |
| 107 | `06687ada4` | 11-15 | model: rows.sh missed a polarity beside a role | model/ | I | tooling | a script parsed attributes by a pattern | message |
| 108 | `9480208b3` | 11-15 | scratchpad: rename script missed nested arguments | scratchpad/ | I | tooling | tooling | message |
| 109 | `90d01fce9` | 11-15 | LUS1007 and LUS1015 not listed under Roles of library.md | luminus_diagnostics/code | W | text | the table of codes and sections is kept by hand | message |
| 110 | `c1b37fc35` | 11-15 | a loop's measure typed a name as its address; an element read did not take its equation apart | luminus_checker/measure | R | a2 two readers | a read of a cell and a read of an element each took the equation apart their own way; now one (known_read) | message |
| 111 | `dfb4be1ad` | 11-15 | what the checker computes refused on path, binder and scope | luminus_count/log | S | (e) gate | the checker's own computation could reach code that runs through six routes, each needing its own refusal | message, blame |
| 112 | `3f941971d` | 11-15 | a match decided where the checker cannot compute its subject | luminus_count/log | S | (e) gate | whether the checker decides a path was read at each call, with no single gate | message |
| 113 | `7b6a754d2` | 11-15 | a string had a zero appended | luminus_checker/literals | R | text | the text (decisions) and the compiler disagreed on where the zero is | message |
| 114 | `b1345dbd6` | 11-15 | a shared branch after else did not end the block around; a lent block's cell ended twice | luminus_checker/rows | R | a2 two readers | the end of cells written at each place a path leaves, leaf and join point apart | message |
| 115 | `2ae43abaa` | 11-15 | a class of a quotient had a field by its constructor | luminus_typing/forms | S | (d), (f) relation | Check::alone named the one constructor of a quotient's class, so record_by_constructor could take it apart | message |
| 116 | `9cc55eda2` | 11-15 | a body not yet a sequence not lent, so a cell in a break ended twice | luminus_checker/front | R | a2 two readers | the end of a cell written both at the block's end and the jump | message, blame |
| 117 | `041ac1dc0` | 11-15 | language: errors.md named a code outside its rows | language/errors.md | T | text | the text and the table of codes kept by hand | message |
| 118 | `bf9941e44` | 11-15 | hooks: a commit by hand on main broke every check | .githooks | I | tooling | tooling | message |
| 119 | `bfe7990dc` | 11-15 | a call stuck at constants was LUS2029 at the definition; a recursive local function with a key not lifted | luminus_checker/local | R | fits none | a constant was judged at its definition, before its copies | diff |
| 120 | `41f9a6992` | 11-15 | a tuple or variant after ... did not cross as a C struct; Check::alone gave a constructor never built | luminus_rules/crossing | R | types | the C type of each form sorted by hand into promoted and not; a variant placed in the wrong arm | diff |
| 121 | `26fa11bbd` | 11-15 | the binder a `_` in a signature makes took its type's class | luminus_checker/signatures | F | types | a binder made with no mark falls to the class of its type | diff |
| 122 | `49b99f966` | 11-15 | library: fence took an order proposition the model does not need | library/atomics | L | library | library and model disagreed | message |
| 123 | `24ce7defa` | 11-15 | end of a statement cut unknowns below an attempt's mark | luminus_checker_state/unknowns | R | state | a list cut by one owner while another's mark still pointed below it | message |
| 124 | `00f116f07` | 11-15 | the error of a goal an operation owes said twice | luminus_checker_search/deciders | W | types | the codes an operation owes listed by hand at the driver; the default arm took the rest | diff |
| 125 | `6a401fabb` | 11-15 | a hypothesis entered under one branch's refinement read in the next | luminus_checker_asking/unify | S | state | the hypotheses index was keyed by binder alone, not by the refinement it rested on (caught by the kernel, LUS9003) | message |
| 126 | `92f49adbf` | 11-15 | a hole that waits took a default meanwhile | luminus_checker_search/deciders | R | wait | settle went on to the default where the hole waited | message |
| 127 | `0b7212d79` | 11-15 | a hypothesis whose type was stuck not read again under a deeper refinement | luminus_checker_asking/unify | R | state | the hypothesis index read once at entry, not again where its dependency changed | message |
| 128 | `4326d6329` | 11-15 | a contradiction asked as a fallback split cases past the budget | luminus_checker_search/equality | B | cost | the fallback reused the decider's own path, which splits | diff |
| 129 | `49adcdd00` | 11-15 | a role checked by one reader, not each | luminus_checker/definition | R | a1 two drivers | a role read by the kernel and by the elaborator; checked only by one | message |
| 130 | `bfa3c9f32` | 11-15 | a goal of a function to a function written as one function | luminus_writer/proof | F | (b) shape | the binders of nested function types flattened; their grouping, which is identity, was lost | message |
| 131 | `6fe038a2d` | 11-15 | a block that said an error was admitted with definitions assumed | luminus_checker/definition | S | (c) guard elsewhere | admission held only because the elaborator stopped first; LUS5001 was logged after the block was kept | message |
| 132 | `c1fe14879` | 11-15 | a name bound to a constant was not a constant | luminus_count/constant | R | (b) shape | a constant recognised by the origin of its node, not by what the name is bound to | diff |
| 133 | `3a27bbd94` | 11-15 | the read of layout instantiated a level nothing ties | luminus_checker_state/checker | F | fits none | a read at a site of its own made a level no member reads | diff |
| 134 | `5d76ba1a7` | 11-15 | an instance's type compared with the comparison that does not wait | luminus_checker/operators | R | a2 two readers | two comparisons, one that waits and one that refuses; the caller chooses | message |
| 135 | `9fa869ebe` | 11-15 | a decision's binders unified and lost in an attempt | luminus_checker/decide | R | state | unknowns made inside a decider's attempt are taken back with it | message |
| 136 | `fe16c1ffe` | 11-15 | a write of a constant on an undecided path accepted; a checker call judged by path | luminus_count/replay/closed | S | (e) gate | the checker's computation and code that runs met at writes of constants, each route judged apart | message |
| 137 | `25f025778` | 11-15 | elaborator and kernel each decided whether a binder is chosen at compile time | luminus_checker/local | S | a1 two drivers | the elaborator read `constant` written on binders; the kernel refused only that binder; two readings of one rule | message |
| 138 | `1669deace` | 11-15 | LUS2029 written in three places with their own data | luminus_checker_report/usage | W | a2 two readers | one error made in three places, only one naming the call | message, blame |
| 139 | `1efa58c72` | 11-15 | reading a signature ahead elaborated a block inside an attempt | luminus_checker/local | F | (c) guard elsewhere | an attempt may not span the end of a block; nothing in the type stops a caller from doing so | message |
| 140 | `ba5ea15a5` | 11-15 | library: decisions of Integer declared twice | library/prelude.lus | L | library | a unit added copies of what the library already had | message |
| 141 | `24e373f6f` | 11-15 | a site only the block's check writes counted as a level of its mentions | luminus_terms/levels | F | a2 two readers | two kinds of site in one table, read as one | message |
| 142 | `75929b17e` | 11-15 | two types of different heads compared by their functions first | luminus_checker_tokens/proof_casts | F | fits none | the descent asked an equation of two functions before unfolding (no lazy delta) | diff |
| 143 | `3cd1196d9` | 11-15 | cases asked of a failure that waits; the arithmetic budget counted pivots, not operations | luminus_checker_search/deciders | B | limit | each search kept its own budget, in its own measure | message |
| 144 | `62a2890d1` | 11-15 | the default operations of arithmetic for one goal too low | luminus_work/run | B | limit | a tuning | message |
| 145 | `fbd3d84af` | 11-15 | a decided term's hypothesis read as nothing was skipped | luminus_typing/decided | S | (c) guard elsewhere | the reading skipped what it could not read, and the rule trusted the certificate's hypotheses to be facts | message |
| 146 | `e7ce7421d` | 11-15 | a key given last that its call computes; fill refused a comparison that met an unknown | luminus_typing/forms | F | a2 two readers | fill used the comparison that refuses where part_at used the one that waits | message |
| 147 | `bd6fcc038` | 11-15 | one piece holding the part asked was joined with others | luminus_checker_tokens/address | R | fits none | the search did not take the one piece that answers | diff |
| 148 | `861ad2576` | 11-15 | the fuel of a recursive call answered an ask that is no binder's | luminus_checker/expression | F | (b) shape | the asks of a call were read by position; Parameter::before is no binder | message |
| 149 | `3cb685a63` | 11-15 | an equation stated at a type one side lacks | luminus_checker_tokens/proof_casts | F | a2 two readers | the goal of an equation of two values was written in several places; now one (equation_goal) | message |
| 150 | `e2be2e235` | 11-15 | two numbers split by cases where a procedure decides them; inversions not rolled back | luminus_checker_search/equality | B | state | unification's inversions were kept outside the attempt's trail | message |
| 151 | `a2c25e7cf` | 11-15 | ask: the closing run ran twice | scratchpad/ | I | tooling | tooling | message |
| 152 | `f9fffe38a` | 11-15 | a match computed under the refinements in force written as the match | luminus_typing/quote | F | a3 written is not checked | the rule typed it under the refinement; quote wrote it as found before | message |
| 153 | `cd10f6a68` | 11-15 | a hypothesis of a decided term written as its value | luminus_checker_search/decided | R | fits none | a fact of a judgment is no proposition, so it fell to the path of a local with a value | diff |
| 154 | `ed531f58b` | 11-15 | a default that reads an unknown refused; a decided proof's hypotheses not typed | luminus_checker/operators | R | wait | a default was decided at once, not kept waiting on the unknown it read | message |
| 155 | `cceacc1e7` | 11-15 | quote wrote a match's weak head that takes no branch, without end | luminus_typing/quote | B | cost | "computes to" taken for "takes a branch" | diff |
| 156 | `a0be6171d` | 11-15 | a message wrote values as an earlier step opened them | luminus_typing/quote | W | a2 two readers | the counterexample rewrote atoms its own way beside quote | message |
| 157 | `630cd0702` | 11-15 | a held call whose arguments wait compared apart from a number | luminus_conversion/convert | S | wait | conversion answered "apart" where it waited on an unknown; nothing types an "apart" that rests on an unknown | message |
| 158 | `903384ee9` | 11-15 | a hypothesis through a view written over the instance as named | luminus_checker_asking/views | W | fits none | the message printed the term as written | diff, blame |
| 159 | `1484d1e6a` | 11-15 | a run was not deterministic: hash order, mutants keyed by print, hypotheses by address | luminus_structures/map | W | order | iteration order of hashed maps and addresses read as an order | message |
| 160 | `c16c50af5` | 11-15 | two matches on an array compared as malformed | luminus_conversion/convert | F | a2 two readers | readers of the constructors of a scrutinee's type each read an Array their own way | message |
| 161 | `97dd92dae` | 11-15 | several readers of the type a match takes its scrutinee at | luminus_conversion/convert | R | a2 two readers | six readers of the constructors of a scrutinee; now one (matched_type) | message |
| 162 | `cd92bab80` | 11-15 | a value in hand read a constructor by its own test | luminus_count/log | R | a2 two readers | whether a value is written with a constructor answered in several places | message |
| 163 | `f189e4994` | 11-15 | a capture refused every premise that is no judgment | luminus_count/replay/captured | R | a2 two readers | the decided term's rule and the capture each read facts their own way; now one reader | message |
| 164 | `ddf2121f3` | 11-15 | five readers of a goal's head, each its own loop | luminus_checker_search/deciders | R | a2 two readers | five loops reading a goal's head; rep missed Unaligned | message, blame |
| 165 | `273f439a5` | 11-15 | operands of a computed call opened only where the call is the neutral | luminus_conversion/convert | R | a2 two readers | operands_step walked the spine its own way, not as equation_step did | message |
| 166 | `6861d5850` | 11-15 | words of one sign and width given to one binder did not meet | luminus_checker/expression | R | (b) shape | types compared as values written, not by sign and width | diff, blame |
| 167 | `bb75f0617` | 11-15 | a premise of an instance asked in the scope of the hole, not the goal | luminus_checker_search/judgment | R | state | a question asked "quietly" read the walk's scope, an ambient one, not the goal's | message |
| 168 | `f2bdcc0e6` | 11-15 | an erased field of a value in hand asked to be in hand; cases did not split an array | luminus_count/log | R | a2 two readers | cases read a type's constructors their own way, not by matched_type | message |
| 169 | `9fad76761` | 11-15 | scratchpad: queue request order | scratchpad/ | I | tooling | tooling | message |
| 170 | `13839dc10` | 11-15 | a closed number computed by a declared function stayed an atom | luminus_conversion/reading | R | a2 two readers | the reading opened values with evaluation alone; conversion also asked the compared step | message |
| 171 | `4927f2864` | 11-15 | a side leaving by break hid the loop's test | luminus_checker/measure | R | (b) shape | a call recognised by the token of the loop's name, not by the form of a call | message |
| 172 | `4bbc44cb6` | 11-15 | join point's binders entered with no name, so a test read the outer binder | luminus_checker/measure | R | (b) shape | a binder found by name lookup, and the right one had no name | message |
| 173 | `c19a72fff` | 11-15 | an operator where nothing runs left in place, not bound in front | luminus_checker/operators | R | fits none | where nothing runs, every operator was left in place; erased positions not recorded per statement | diff |
| 174 | `ce42e38c9` | 11-15 | operands_step read the wrong variable after a merge | luminus_conversion/convert | R | merge | a merge kept a line that reads the wrong index | diff |
| 175 | `3c1a64444` | 11-15 | a term read back logged a lean as if a position of the program | luminus_count/log | R | types | a read back is no position, but the log read every walk as one | message |
| 176 | `81070a8fd` | 11-15 | a split's failure said the head's reading, not the goal asked | luminus_checker_search/cases | W | fits none | the message took the reading with free atoms | diff |
| 177 | `7b1f96c59` | 11-15 | the type of an unknown applied to values not read | luminus_writer/applied | F | fits none | type_of_value lacked the case of an applied unknown | diff, blame |
| 178 | `097385881` | 11-15 | a split's failure restated a refutation by hand | luminus_checker_search/cases | W | a2 two readers | a refutation's fields copied and rebuilt at a second place | diff |
| 179 | `7ed882b9f` | 11-15 | a literal woken stayed woken; a match read it still open | luminus_checker/expression | R | wait | who takes up a woken step was each caller's to remember | message, blame |
| 180 | `06d886f12` | 11-15 | a drain took the next step woken beside it, nesting five hundred deep | luminus_checker_state/unknowns | F | limit | a drain recursed into steps it did not wake | message |
| 181 | `f3e4e3df1` | 11-15 | whether a match runs read the origin of its subject alone | luminus_count/replay/runs | R | a2 two readers | is_constant followed fields and names; one reader read the origin directly | message |
| 182 | `a41dd6170` | 11-15 | a quiet goal blocked on an unknown left as a hole no stage decides | luminus_checker_search/deciders | R | wait | the quiet path had no way to wait, so it left a hole nobody takes up | message |
| 183 | `23d917e08` | 11-15 | three readers made their own budget | luminus_checker_search/deciders | B | a2 two readers | the budget of a question made in several places | message |
| 184 | `853533888` | 11-15 | an order between operands whose type waits compared at Natural | luminus_checker/operators | R | wait | an operand whose type waits was read as one with no type, not waited on | message, blame |
| 185 | `cb886f9f6` | 11-15 | search for tokens and measure stopped at a blocked answer | luminus_checker/measure | R | wait | a blocked answer was taken as final | message |
| 186 | `6f1e1b8dc` | 11-15 | a read deduplicated against a note made before the reading began | luminus_values/value | S | state | reads of refinements deduplicated by position; a reading missed reads and its stamp said Nothing | message |
| 187 | `d7c1b1581` | 11-15 | a decider read the facts of the walk's scope, not its goal's | luminus_checker_search/deciders | R | state | facts read from an ambient scope, not from the goal asked | message |
| 188 | `38a61d2c0` | 11-15 | a decided term closed by a writer's convention; quote wrote values into its goal | luminus_typing/decided | S | (c) guard elsewhere | a closed term was closed by convention ({proof = function ..}), not by its form; evaluation entered it and quote wrote a problem the certificate was not made for | message |
| 189 | `541857038` | 11-15 | a join point taken as a hypothesis of function type | luminus_checker_asking/unify | F | (b) shape | the index of hypotheses took every local of function type; a join point is recognised only by asking | message |
| 190 | `f5d339ffb` | 11-15 | a call's fault stood at its last argument | luminus_typing/forms | W | order | the place read from state in force after the walk, not given by the rule | message, blame |
| 191 | `bf048f03f` | 11-15 | an entry walked to test a meet was dropped and walked again | luminus_checker/expression | R | wait | a walk done twice; the first left a waiting literal nobody held | message, blame |
| 192 | `98d012565` | 11-16 | a decided term in a branch of cases closed over the search's variables alone | luminus_writer/writes | R | (b) shape | two names at one level (the search's and the writing's) not known as one | message |
| 193 | `a1e8fc4b5` | 11-16 | a row that names its scrutinee placed its uses where the scrutinee was walked | luminus_checker/rows | R | order | the log places events by when they are written; a part walked apart must be placed by hand | message, blame |
| 194 | `7f5858ff9` | 11-16 | the scrutinee given back to a default branch stood where it was walked | luminus_typing/typed | R | order | same as above, for the default branch | message |
| 195 | `e613682e3` | 11-16 | two readings of where a use is counted | luminus_typing/search | R | a2 two readers | opened_into_names and spent_after answered one question two ways | message |
| 196 | `cf350328e` | 11-26 | a rank at the top passed a cycle of levels by saturating add | luminus_levels/ranks | S | limit | arithmetic on ranks saturated at the bound, so a limit gave an answer | message |
| 197 | `892fdf5b3` | 11-26 | admission read the level table the block arrived with | luminus_rules/admitted | S | (c) guard elsewhere | the kernel trusted a field of its input that the proposer could set; the docs said the proposer writes it | message |
| 198 | `8718baabb` | 11-26 | the width of a tag was any u8 | luminus_terms/form | F | types | a u8 held what only four values may be; the layout trusted it | message |
| 199 | `4bb99c7bd` | 11-26 | the count of reads resting on a refinement could wrap | luminus_values/value | S | types | a u32 counter compared by equality could wrap | message, blame |
| 200 | `9ac92cba1` | 11-26 | a sequence writer subtracted hypotheses from names unchecked | luminus_terms/builder | F | types | unchecked subtraction; the branch writer checked, the sequence writer did not | message |
| 201 | `d1be267d4` | 11-26 | a message's term spent the definition's steps | luminus_typing/quote | W | limit | the message drew from the answer's budget, so the budget changed what it printed | message |
| 202 | `a803fb419` | 11-26 | a pair set aside on another unknown named the first as its head | luminus_conversion/undecided | S | (b) shape | the head of a pair read off its side, not off what it waits on | message |
| 203 | `be31b3e43` | 11-27 | what the other branches of a take hold went nowhere | luminus_typing/matching | S | a1 two drivers | the elaborator and the kernel each handled the branches of a take, differently, and neither collected what they held | message, blame |
| 204 | `361683b87` | 11-27 | a part read and never taken passed in a build with assertions | luminus_count/log | Sl | (c) guard elsewhere | the check was removed on the belief that a walk no rule placed has no term | message, blame |
| 205 | `37b399a8b` | 11-27 | a cell kept a body that read the position | luminus_values/value | S | state | a cell keyed by mention outlives a move of the position, and nothing recorded that the answer read it | message |
| 206 | `5f716ae94` | 11-27 | answers whose reading entered and ended a refinement were dropped | luminus_values/value | B | state | the dependency test of a memo was too coarse (any read refinement no longer in force) | message, blame |
| 207 | `955a75b23` | 11-27 | land of 205/206 | luminus_values/value |  | landing | merge of a fix already counted | message |
| 208 | `6759a5070` | 11-27 | a Copy telescope gave its frame twice | luminus_typing/forms | F | types | Telescope was Copy; two walks bound into copies of one frame | message |
| 209 | `6f5216a86` | 11-27 | `[0; n]` at a key was two values by where it stood | luminus_values/evaluate | F | a2 two readers | where code runs an array; where nothing runs the call replicate: one value written two ways by two paths | message |
| 210 | `249e0afe3` | 11-27 | land of 209 | luminus_values/evaluate |  | landing | merge of a fix already counted | message |
| 211 | `e2dcf8976` | 11-27 | records off held the first value of a key; parts not framed | gone: luminus_records | W | order | what was checked followed the order of threads | message |
| 212 | `3c4045547` | 11-27 | a run that keeps no record noted reads | luminus_values/evaluate | B | cost | the notes were made whatever the caller needed | diff |
| 213 | `25875a3ea` | 11-27 | a waited walk overwrote a solved unknown; a blocked comparison refused; replay read past a subject; a product overflowed | luminus_values/numbers | F | wait | a waiting walk took up without asking what was solved meanwhile; refactors of the kernel (7444358f, a3812d47, 29770d5e) changed what the elaborator could rely on | message |
| 214 | `448139501` | 11-27 | land of 213 | luminus_values/numbers |  | landing | merge of a fix already counted | message |
| 215 | `689e40dd6` | 11-27 | a merge kept code reading what a step took away; the stage did not build | luminus_checker_state/unknowns | I | merge | a merge kept the old side | message |
| 216 | `03a43c190` | 11-27 | whether a shape was held depended on which module was checked first | luminus_names/names | W | order | a table of the run's shapes read by a file that does not reach them | message |
| 217 | `2366f2fc2` | 11-27 | the bytes of a block held paths named for its levels | luminus_terms/block | W | order | the bytes held what depends on other blocks' ranks | message |
| 218 | `e54ddbb12` | 11-27 | land of 216/217 | luminus_names/names |  | landing | merge of a fix already counted | message |
| 219 | `9dfb9454e` | 11-27 | an unknown's environment did not hold the binders its depth counted | luminus_writer/writes | F | a2 two readers | the depth and the environment of an open entry were two records made apart | message |
| 220 | `1d6e36ff3` | 11-27 | land of 219 on step 7's shape | luminus_writer/writes |  | landing | merge of a fix already counted | message |
| 221 | `0783aec05` | 11-27 | a spine marked whole one level at a time; square of its depth | luminus_conversion/spine | B | cost | the question was asked per level, not once of the head | diff |
| 222 | `ff4896c01` | 11-27 | the kernel read a role's member only where the block stated it | luminus_rules/known | S | (c) guard elsewhere | admission trusted what the block stated it read; an absent read meant "the library has none" | message |
| 223 | `3582ac4c2` | 11-27 | the rules stopped at a step a refinement kept no cell of | luminus_conversion/computation | R | state | the way through values was read through cells, and a step not cached ended the way | message |
| 224 | `628956ebe` | 11-27 | land of 223 | luminus_conversion/computation |  | landing | merge of a fix already counted | message |
| 225 | `ca82da7be` | 11-27 | admission refused blocks that stated fewer rows than the kernel's walk asked | luminus_rules/known | R | a1 two drivers | which rows a walk asks follows the order conversion unfolds in, and the two runs (elaborator, kernel) unfolded differently | message |
| 226 | `62255b2bb` | 11-27 | a role's expected type that did not elaborate said LUS1015 | luminus_names/role_table | W | fits none | a fault of the compiler's own text said as the user's error | diff |
| 227 | `1e0bece64` | 11-27 | meetings: under-proof found no constructor of Equal behind its mark | tests/meetings | I | (b) shape | the rewrite recognised Equal's declaration by its syntactic form | message |
| 228 | `3d8d51610` | 11-27 | a copy refused for a rule where it had not stopped; a maker of a code named no section | luminus_checker/definition | W | fits none | the kernel's report of a crossing taken as a refusal | diff |
| 229 | `55c64a94e` | 11-27 | a tracked lambda's body not counted | luminus_count/log | S | types | "tracked function type is ghost" read as "the lambda stands in an erased position" | message |
| 230 | `bc7d078df` | 11-27 | two matches of two terms met again inside their branches never ended | luminus_conversion/convert | B | cost | conversion of stuck matches recursed with no record of the pairs in work | diff |
| 231 | `6f1e4d257` | 11-27 | LUS9003 did not name what the rule refused | luminus_checker_state/checker | W | fits none | the message dropped the refusal's data | diff |
| 232 | `2c9f0d22c` | 11-27 | an instance whose declaration failed read as none | luminus_checker/operators | W | a2 two readers | the table of instances read by several readers, each handling failure its own way | message |
| 233 | `1c1d43f25` | 11-27 | a field address printed by number | luminus_checker_report/printer | W | fits none | the printer lacked the names for that form | diff |
| 234 | `6a072760b` | 11-27 | a local function's signature read twice, once in an attempt that cannot span a block | luminus_checker/functions | R | a2 two readers | the signature read in three places (ahead, as member, as closure) | message |
| 235 | `2c6c9dc6a` | 11-27 | oracle: the copy of a cut took its first part only | tests/oracle | I | types | the copier lists the parts of each form by hand | message |
| 236 | `e15a02be2` | 11-27 | a shell named a token at the field's type, not the piece's | luminus_checker_tokens/pieces | F | a1 two drivers | the kernel's cut and the elaborator's shell each named the token's type | message |
| 237 | `a06d965c3` | 11-27 | format of the bytes behind main's after a merge | luminus_terms/bytes | I | merge | two branches each bumped the format number | diff |
| 238 | `46cdd41e0` | 11-27 | a match whose branches state the scrutinee's equation written back over a variable | luminus_typing/shape | F | a3 written is not checked | the rule types a match one way and the writer writes it another; the writer must guess which | message |
| 239 | `fb70b2dad` | 11-27 | a branch of a constructor the value omits checked at the motive at the scrutinee | luminus_typing/matching | R | a1 two drivers | the rows abstracted where the scrutinee waited and the kernel refined where it is a variable: two notions of which scrutinee is abstracted | message |
| 240 | `cc8501ed2` | 11-27 | meetings: type-named changed what a program says | tests/meetings | I | tooling | a rewrite not meaning-preserving | message |
| 241 | `50d0a750d` | 11-27 | a record over a key had no layout | luminus_rules/copies | R | types | a match over value forms with a default arm: a tuple type fell to "names no constant" | diff, blame |
| 242 | `b288e944e` | 11-27 | the result of a function that runs had no layout check | luminus_count/replay/compiled | S | fits none | the replay owed a layout for binders and not for the result | diff |
| 243 | `6a5d975c6` | 11-27 | a default branch's hypothesis kept a match from being written over its variable | luminus_typing/shape | F | a3 written is not checked | same as 238: the writer guesses how the rule typed | message |
| 244 | `13e9f234f` | 11-27 | judgments declared ghost Type were not objective | luminus_names/role_table | R | text | the declarations of the library's judgments disagreed with the model | message |
| 245 | `57fa1d04a` | 11-27 | the stage of one value built a token from nothing | luminus_checker_asking/unify | S | a1 two drivers | two places built tokens, the search and the stage of one value; one skipped the checks | message, blame |
| 246 | `bba57c1b7` | 11-27 | library: Fractional's content taken unmarked | library/ | L | library | the library's marks written by hand per function | message |
| 247 | `7e65b40a6` | 11-27 | a carried value walked twice at a loop's call | luminus_checker/loops | F | fits none | each carried value walked apart and again | diff, blame |
| 248 | `cdf006353` | 11-27 | what opens read at the first end only | luminus_checker/meetings | R | order | the decision accumulated from the first end, before the others were walked | message |
| 249 | `ad26abc23` | 11-27 | finish left the flag that the definition ends set | luminus_checker_asking/unify | W | state | a flag set and not reset | message |
| 250 | `00f229dba` | 11-27 | a call of a loop that does not fit blamed at the block | luminus_checker/loops | W | fits none | the jump was given the block's node | diff |
| 251 | `6df5fd598` | 11-27 | operands of a move written as erased | luminus_writer/writes | F | a1 two drivers | the checker wrote an operand as erased, the rules count it where it stands: two placements of one operand | diff, blame |
| 252 | `aa9b1f16c` | 11-27 | library: every move of an access took content unmarked | library/ | L | library | marks by hand per function | message |
| 253 | `b3aef077c` | 11-27 | the length proof of Sized taken outside the erased position | luminus_typing/cells | R | order | the rule left its erased position before the last part | message |
| 254 | `772948b66` | 11-27 | reflexivity as a hypothesis logged an erased mention | luminus_checker_search/contents | R | a2 two readers | a part made for its value alone, worked around by hand in a second place (see 280) | diff |
| 255 | `7b34d22b2` | 11-27 | the function the writer makes over a variable was one that runs | luminus_typing/quote | R | types | the writer makes every function over a variable with a fixed kind (runs) | diff |
| 256 | `695ab2886` | 11-27 | a proof the kernel refused dropped the two types | luminus_typing/forms | W | fits none | the message lost data | diff |
| 257 | `71c36cf4f` | 11-27 | a mend whose fields do not fit each other faulted | luminus_checker_tokens/pieces | F | (c) guard elsewhere | the mend assumed the fields fit, checked only by the rule | message, blame |
| 258 | `c039fb82d` | 11-27 | the constructor a type leaves answered none where an index was unknown | luminus_checker_asking/heads | R | wait | a reader answered at once where it should keep the part it was stuck on | message |
| 259 | `d1a5fdee0` | 11-27 | threads took the cores each, nested to the square | luminus_cli/parallel | B | cost | each pool sized itself; no budget of the process | diff |
| 260 | `e07b81ed8` | 11-27 | a content read by several readers, each its own way | luminus_checker/cells | F | a2 two readers | three readers of a content (cut, path, search) and a second reader by shape | message |
| 261 | `99d35e377` | 11-27 | a used-once value that is no token had parts at the loop's head | luminus_checker/loops | R | fits none | every carried value made parts | diff |
| 262 | `c259db591` | 11-27 | a read of a cell stopped on a part of a head left open | luminus_checker/places | F | wait | the read did not keep the parts it met (as content_field does) | message |
| 263 | `ba1c0ee69` | 11-27 | the search did not keep the parts of a head it compared | luminus_checker_tokens/request | R | wait | same: each reader must remember to keep the parts | message |
| 264 | `334cb0321` | 11-27 | the closure's congruence with no argument proved panicked | luminus_decide/closure | F | fits none: proof | a skipped proof position produced a step the writer cannot write | message |
| 265 | `f217846f4` | 11-27 | decided equality did not read a rule on a call of an external | luminus_checker_search/equality | R | a2 two readers | the closure read values its own way, not as conversion does | message |
| 266 | `e96035798` | 11-27 | conditional rules not matched inside calls without a rule | luminus_checker_search/conditional | R | a2 two readers | the worklist read calls as written; the closure read them opened | message, blame |
| 267 | `6c719c4aa` | 11-27 | a cast refused any unknown in either type | luminus_checker_tokens/proof_casts | R | a2 two readers | the cast had its own test of unknowns, not what conversion reads | message |
| 268 | `efddca02e` | 11-27 | conversion opened before reading a number | luminus_conversion/convert | R | a2 two readers | the eager comparison and the lazy one read numbers in different orders | message |
| 269 | `8143d464c` | 11-27 | structure: the cut of an access is written in front by cut_at | luminus_cli/tests/structure | I | tooling | the structure test's list | message |
| 270 | `6e0ef634a` | 11-27 | a lambda in a type position judged as capturing | luminus_count/log | F | types | type position not kept with a lambda | message, blame |
| 271 | `c8c0c65ca` | 11-27 | a part's solution left a function in the term; the opened binder was a hypothesis | luminus_checker_asking/heads | F | (b) shape | any binder entered became a hypothesis; the opened binder was not told apart | message |
| 272 | `09436161d` | 11-27 | a cast gave up wherever either type held an unknown | luminus_checker_tokens/proof_casts | F | a2 two readers | the cast had its own test of which unknowns matter, wider than conversion's | message |
| 273 | `5e1a41f72` | 11-27 | a proof left open made an address open | luminus_checker_tokens/request | R | fits none: proof | is_open read every unknown, proofs among them; a proof fixes nothing | message |
| 274 | `9345fe52e` | 11-27 | Valid matched to_bytes only as written | luminus_checker_search/valid | R | (b) shape | a call recognised by its written head, not by what the value opens to | message |
| 275 | `b8b7c645d` | 11-27 | an end no value reaches left its walked part placed nowhere | luminus_checker/meetings | F | fits none | the meeting changed its decision after the part was walked | diff |
| 276 | `926d8be28` | 11-27 | cherry-pick of 272 | luminus_checker_tokens/proof_casts |  | landing | the same fix landed twice | message |
| 277 | `382dd5759` | 11-27 | cherry-pick of 273 | luminus_checker_tokens/request |  | landing | the same fix landed twice | message |
| 278 | `d5214823d` | 11-27 | a cast and a request each asked whether an unknown matters | luminus_checker_tokens/request | F | a2 two readers | one rule read twice by two fixes of one unit, two answers | message |
| 279 | `fe3e1b86a` | 11-27 | conditional rules never met what a rule stepped a call to | luminus_checker_search/conditional | R | a2 two readers | the steps of conditional rules visited values as written; the closure read them as conversion does | message |
| 280 | `8e7585417` | 11-27 | the role Equal as a value left a part no rule took | luminus_checker/expression | R | a2 two readers | two places made a part for its value alone, each working around it its own way | message |
| 281 | `5b90f2336` | 11-27 | library: apart and agree took contents unmarked | library/ | L | library | marks by hand per function | message |
| 282 | `6721762aa` | 11-27 | a binding that hides a written variable passed as the next turn's value | luminus_checker/loops | R | (b) shape | the current value of a variable found by its name, so a binding of the same name hid it | message |
| 283 | `cc609eca8` | 11-27 | a hole of an equation whose sides convert not proved | luminus_checker_search/equality | R | a2 two readers | decided equality read sides its own way, without conversion's unfolding | message |
| 284 | `6d38cc5ae` | 11-28 | oracle: a ghost mark owed where nothing runs | tests/oracle | I | a1 two drivers | the oracle's reading of where nothing runs is a second copy of the kernel's | message |
| 285 | `f7547e0c2` | 11-28 | an unknown solved to a function and applied froze as the function | luminus_terms/block | F | a3 written is not checked | a function written back where the rules infer: the beta step at a solved head was taken on one narrow route, not where every term leaves the writer | diff |
| 286 | `877fb43f5` | 11-28 | a step that cannot wait took up only what the tuning let it | luminus_checker_asking/unify | R | wait | two drains, one that obeys the tuning; a reader called the wrong one | message |
| 287 | `8479a99dd` | 11-28 | landing: the answer to a branch that does not land | scripts | I | tooling | tooling | message |
| 288 | `df1ff914d` | 11-28 | a bound passed in a quiet goal read as no answer | luminus_checker_search/deciders | W | limit | a refusal of any kind collapsed to "no answer"; a budget gave an answer | message, blame |
| 289 | `bb68da7e3` | 11-28 | a content read outside the door of a loop's head | luminus_checker_tokens/reinterpreted | R | wait | a reader that must go through the door did not; listed by name in a structure test | message, blame |
| 290 | `bbc2c6cbe` | 11-28 | a merge kept an early return that skipped solving beside | luminus_checker_tokens/request | R | merge | two units changed one function; the merge kept both early returns | message |
| 291 | `51bbc6906` | 11-28 | the search took other moves on a path that contradicts | luminus_checker_asking/addresses | R | fits none | a contradiction proves every goal, and the search read proofs as choices | diff, blame |
| 292 | `6ab404547` | 11-28 | four readers added by a unit bypassed the door | luminus_checker_tokens/sliced | R | wait | a merge brought readers written before the door | message, blame |
| 293 | `c16edef89` | 11-28 | the move over bytes chosen by a comparison that answered no for an undecided part | luminus_checker_tokens/reinterpreted | F | wait | a step that cannot wait read a value as it stands, not through the door | message |
| 294 | `0314db3dd` | 11-28 | a decided hole's binders had no mark | luminus_writer/writes | R | types | the writer makes a binder with no mark, so it takes the class of its type | diff |
| 295 | `171e59889` | 11-28 | a cell held as its bytes and a request at another type were two steps | luminus_checker_asking/addresses | R | fits none | the search did not read retype of bytes as the same address | diff |
| 296 | `2e8033232` | 11-28 | oracle: a call that gives a proof read as erased | tests/oracle | I | a1 two drivers | the oracle's reading of where nothing runs is a second copy of the kernel's | message |
| 297 | `ee6e53489` | 11-28 | the cases of an address read the scrutinee outside the door | luminus_checker_tokens/cases | F | wait | a step that cannot wait read through no door | message |
| 298 | `071b292fc` | 11-28 | an attempt given up dropped captures noted before it | luminus_count/log | S | state | a mark kept the log's length, which the elaborator shrinks; the mark measured the wrong thing | message |
| 299 | `d10e3c4af` | 11-28 | a budget a search passed read as no answer | luminus_checker_tokens/pieces | W | limit | refusals collapsed to "no answer", budgets among them | message |
| 300 | `11938aa50` | 11-28 | bytes empty whole and spread spelled one state two ways | luminus_checker_tokens/sliced | R | a2 two readers | one state with two spellings ([.Uninitialized; n] and empty bytes read whole) | message |
| 301 | `bbb081c72` | 11-28 | a needless integer conversion of a field number | luminus_conversion/equation | I | none | no defect: the type already held the count | diff |
| 302 | `6011e7456` | 11-28 | a comparison as it stands answered no for an undecided part | luminus_conversion/convert | R | wait | a comparison answered yes or no where it met an unknown; four units chose wrong moves by it | message |
| 303 | `0e096846f` | 11-28 | clippy after merge | luminus_checker_tokens/reinterpreted | I | merge | merge | message |
| 304 | `d415ea8c1` | 11-28 | a token one request took was a candidate for another | luminus_checker_tokens/address | S | a2 two readers | the test of a candidate written in several places; the search by address did not read what the call had taken | message |
| 305 | `9fe09d765` | 11-28 | an operand that is a function written back and inferred | luminus_writer/writes | F | a3 written is not checked | fourth route by which a function written back stood where the kernel infers | message |
| 306 | `989642984` | 11-28 | library: a shell of an access no longer split | library/ | L | library | a premise added to the library (8ea92ead2) narrowed what the theory allows | message |
| 307 | `27cbc981b` | 11-28 | a request that asks a cell empty did not forget its bytes first | luminus_checker_tokens/reinterpreted | R | fits none | a move missing from the search | diff |
| 308 | `526565b63` | 11-28 | an entry `_` left its binder out on one path, not the other | luminus_checker/expression | R | a2 two readers | one rule, two copies, two answers (the message says so) | message |
| 309 | `1dad70a29` | 11-28 | value_operand built a sort the elaborator may not build | luminus_writer/writes | I | (c) guard elsewhere | a structure test caught it | message |
| 310 | `4820802d9` | 11-28 | the type of a value that waits did not read through a solved unknown | luminus_conversion/convert | W | (b) shape | matched its argument as it stood; a solved unknown is the same value | message |
| 311 | `a03f53f2d` | 11-28 | is_open and given_last_in were two walks | luminus_checker_tokens/request | R | a2 two readers | two walks said to find the same thing, one with a gap | message |
| 312 | `a648e7588` | 11-28 | quote wrote a list seen as an array as its list | luminus_typing/quote | W | fits none | quote's fallback opens a neutral to a value of another type | diff |
| 313 | `d19d80d0d` | 11-28 | held_bounded admitted of any value | luminus_typing/call | S | a2 two readers | two members (held, held_bounded) state one property; the kernel checked only one | message |
| 314 | `1e90b2daf` | 11-28 | oracle: a binder held or held_bounded reads lost its mark | tests/oracle | I | a1 two drivers | the oracle's reading copies the kernel's | message |
| 315 | `1ce728ca5` | 11-28 | the end of a match where the scope contradicts (revert) | luminus_checker/meetings | R | revert | an earlier change (d0b4bdd2a) taken out: it failed 24 checks | message |
| 316 | `678d0a8b2` | 11-28 | branch and bound split before reading the equalities | luminus_decide/bounded | B | cost | the wrong algorithm (no exact equality step) | message |
| 317 | `34c7b50f4` | 11-28 | cherry-pick of 310 | luminus_conversion/convert |  | landing | the same fix landed twice | message |
| 318 | `bc4644c3f` | 11-28 | a proposition left out given last whenever a binder given last read it | luminus_typing/call | R | a1 two drivers | the kernel's GivenLast and the elaborator's left_out each decided when a proposition waits | message |
| 319 | `1e1b856c5` | 11-28 | names_given_last read the pair, not the variable | luminus_checker_tokens/lib | F | fits none | a field's type changed and a reader kept the old shape | diff |
| 320 | `da1e4b2c5` | 11-28 | rules with a condition matched over values written out; exponential | luminus_checker_search/conditional | B | cost | matching over written values in place of the closure's classes (no E-matching) | message |
| 321 | `d2bffacaa` | 11-28 | a call of a member with no body was a value in hand | luminus_count/log | S | (b) shape | in_hand_value took every rigid value that is no constructor; a body-less call recognised by shape | message, blame |
| 322 | `57cf432b0` | 11-28 | a rule's left side keyed by the symbol, not matched opened | luminus_work/rules_in_force | R | (b) shape | a mention keyed by its written symbol, not by what it is | message, blame |
| 323 | `3773c1f84` | 11-28 | cherry-pick of 321 | luminus_count/log |  | landing | the same fix landed twice | message |
| 324 | `6a9b8920a` | 11-28 | cherry-pick of 322 | luminus_work/rules_in_force |  | landing | the same fix landed twice | message |
| 325 | `067d2d92f` | 11-28 | the replay panicked on a log that began past what it holds | luminus_count/replay/uses | F | (c) guard elsewhere | split_off assumed what a malformed log need not hold | message |
| 326 | `6a00ee6f1` | 11-28 | what a value stage may fill read from the role an unknown was made with | luminus_checker_asking/unify | R | (b) shape | read from the role at creation, not from the class of its type now | message |
| 327 | `eadce0206` | 11-28 | every unreached end gave the refutation | luminus_checker/meetings | R | types | "no value reaches this end" had three causes in one flag | message |
| 328 | `5b4e6ef2e` | 11-28 | what refuses a reading of what a path leaves that does not press | luminus_checker_tokens/waiting | R | (c) guard elsewhere | each reader must remember to press the claims first; listed in a structure test | diff |
| 329 | `c985567aa` | 11-28 | a call that computes past was never a node of the closure | luminus_checker_search/equality | R | a2 two readers | the closure interned values as it computed them, a second reading beside the rule's | message |
| 330 | `d7b2526c2` | 11-28 | the end of a meeting asked if a value reaches before walking it | luminus_checker/meetings | F | order | the question asked before what it depends on was walked | message |
| 331 | `d82a7aa45` | 11-28 | pieces of a mend zipped by position with pieces found | luminus_checker_tokens/mend | R | (b) shape | two lists matched by position, not by the field each names | message |
| 332 | `bd419b409` | 11-28 | the calls of the problem read as every value interned | luminus_checker_search/equality | R | fits none | triggers taken from every node | diff |
| 333 | `03155ea56` | 11-28 | Valid read the bytes' type off the value given | luminus_checker_search/valid | R | (b) shape | the type read off the value's head, not off Valid's declaration | message, blame |
| 334 | `8f817bc3d` | 11-28 | in_hand_read stopped past a bound and left a hypothesis out | luminus_checker_search/valid | R | limit | a limit that changed an answer | message |
| 335 | `9a29187f1` | 11-28 | a side that is a field left to the call opened again without end | luminus_conversion/equation | B | cost | the weak head of the side is the call itself | diff |
| 336 | `41f787623` | 11-28 | steps of conditions named by place in another list | luminus_checker_search/conditional | F | (b) shape | steps named by their index in a list, moved between lists by hand | message |
| 337 | `028b40ae9` | 11-28 | the arithmetic given every instance; quadratic to cubic facts | luminus_checker_search/equality | B | cost | no exchange of shared terms (Nelson-Oppen) | message |
| 338 | `652df5d11` | 11-28 | a match in a type opened a local in front where no statement stands | luminus_checker/front | F | fits none | opening in front asked nothing of the position | diff |
| 339 | `a22a9a0d1` | 11-28 | a call read as a node only where the goal is asked | luminus_checker_search/equality | R | types | a flag (in_case) stood for what the call reads | diff |
| 340 | `c646d6e41` | 11-28 | a proof by cases written as a function called on the value | luminus_checker_search/cases | F | a3 written is not checked | the cast writes the proof back, and the written form differs from the checked one | message, blame |
| 341 | `7731bed03` | 11-28 | a quotient of two closed forms made a new unknown | luminus_conversion/reading | B | cost | every quotient read as an unknown whatever its forms | diff |
| 342 | `7c80978ef` | 11-28 | a fact of two tokens stated where the walk stood, not where the kernel's look stands | luminus_checker_search/token_facts | S | a1 two drivers | the search had its own reading of "in hand together", not the kernel's rule | diff |
| 343 | `ae124d1aa` | 11-28 | a case read one step of its equations | luminus_checker_tokens/cases | R | fits none | a fixed point taken one step | diff |
| 344 | `4e7b6b412` | 11-28 | the facts read accesses through the one reader and broke; reverted | luminus_checker_search/token_facts | F | revert | an earlier change reverted; owed | message |
| 345 | `673456023` | 11-28 | a match whose value is a token ran as code | luminus_count/replay/runs | R | fits none | the written match had a case of its own | diff |
| 346 | `cba742948` | 11-28 | a name of a ghost scrutinee held as a value in the program | luminus_checker/rows | R | a2 two readers | how a name holds its value was copied for tracked and not for ghost | message |
| 347 | `06fae647e` | 11-28 | one unknown at one spine did not convert with itself | luminus_conversion/convert | R | fits none | the comparison of heads read any unknown as waiting | diff |
| 348 | `78b96d0a0` | 11-28 | a token's key read through the door, so a carried address never opened | luminus_checker_asking/addresses | R | wait | what to keep of a waiting part chosen at each reader | message |
| 349 | `111102fab` | 11-28 | what may not end ran nothing; a move ran | luminus_count/replay/runs | S | fits none | two readings of what runs, each wrong one way | diff |
| 350 | `15df7834c` | 11-28 | a request whose address is left out waited forever | luminus_checker_tokens/request | R | fits none | an open address was no open argument | diff |
| 351 | `99d3e15c3` | 11-28 | an argument a later end holds open was never solved | luminus_checker/meetings | R | wait | a waiting pair with nothing to wake it | message, blame |
| 352 | `b8fc6823e` | 11-28 | the facts of tokens looked accesses up by root or term only, missing those under no key | luminus_checker_asking/unify | R | a2 two readers | two readers of accesses (by root, by term), each needing the case of a waiting part added | message |
| 353 | `6d3646437` | 11-28 | a cell asked empty was read through the door before it was forgotten | luminus_checker_tokens/moves | R | wait | reading through the door kept a part a forget does not need | message |
| 354 | `84b9f3864` | 11-28 | a field of a record opened into names and its name were two entries to the facts | luminus_checker_asking/unify | S | (b) shape | one token known by two names, read as two tokens | message |
| 355 | `0aaa6afe6` | 11-28 | filling the index of the scope counted as what the reading around rested on | luminus_checker_state/kept | R | state | a memo filled inside a reading leaked its reads into that reading; answers differed with the shortcut on and off | message |
| 356 | `2d794a1aa` | 11-28 | a cell of a used-once content forgotten without reading | luminus_checker_tokens/moves | R | a2 two readers | forgotten and content_taken each read the class | message, blame |
| 357 | `8cf0e0942` | 11-28 | a branch of a proof by cases bound what the writer guessed, not what the rule gives | luminus_writer/proof | F | a3 written is not checked | the writer of a proof by cases restated which hypotheses the rule binds, in place of reading the rule's probe | diff |
| 358 | `4dd443a4a` | 11-28 | quote read a match over the motive's variable only by the variable itself | luminus_typing/quote | F | (b) shape | a name bound to the scrutinee is the same variable; quote compared by syntax | message |
| 359 | `0fe803c9c` | 11-28 | a part compared at a call with a candidate of another type | luminus_checker_asking/heads | B | cost | the comparison asked of values of different types, which conversion read as numbers without end | diff |
| 360 | `9e8f14421` | 11-28 | an order computed in binary built its call again on the wrong operands | luminus_values/numbers | R | a2 two readers | binary and by-definition computation of the same order gave two values | message |
| 361 | `bb8054247` | 11-28 | a mention of what is no definition asked a termination list | luminus_typing/termination | R | fits none | termination asked a list of every mention | diff |
| 362 | `c8b5f6268` | 11-28 | a walk taken up later did not stand in the bodies it stood in | luminus_typing/termination | S | state | ambient state (innermost body, entry, label) held as a stack the walk had left; a later walk resumed with none | message |
| 363 | `113e85b56` | 11-28 | the checker told the rules the verdict of a part bound in front | luminus_count/log | S | a1 two drivers | the rule trusted the driver's word for a verdict the rule could derive | message |
| 364 | `58985e9a3` | 11-28 | the checker said when a type was whole | luminus_typing/declarations | Sl | (c) guard elsewhere | the rule trusted the driver to call former_ends at the right time | message |
| 365 | `06a339b17` | 11-28 | what was frozen could differ from what was judged | luminus_rules/ends | Sl | (c) guard elsewhere | nothing tied the freeze to the checkpoint of the judgment | message |
| 366 | `86b339845` | 11-28 | a driver could put any refinement in force | luminus_checker_asking/unify | Sl | (c) guard elsewhere | refinement and position were public setters; the rules held only because the checker used them right | message, blame |
| 367 | `f0eea296d` | 11-28 | a walk taken up after its lambda ended met no lambda; a capture accepted | luminus_count/log | S | state | the lambdas open were a stack popped as each ended; a late walk lost its context | message |
| 368 | `2d56a85eb` | 11-28 | a Typed made in an attempt given up could be taken | luminus_count/log | Sl | (c) guard elsewhere | a value outlived the attempt that made it; nothing in its type said which attempt | message, blame |
| 369 | `17eed6305` | 11-28 | the unknown a late walk stands for dropped what may not end | luminus_typing/holds | R | wait | a placeholder held no record of the steps its value went through | message |
| 370 | `a233c4c2d` | 11-28 | a Began was Copy and could be passed with a later part | luminus_count/log | Sl | types | a token that must be used once was Copy | message, blame |
| 371 | `ddeae399c` | 11-28 | a probe left its facts in force until the driver gave them back | luminus_checker_search/cases | Sl | (c) guard elsewhere | probe and unprobe were two calls the driver had to pair | message |
| 372 | `07ee70362` | 11-28 | a comparison the checker kept was answered with a verdict it wrote itself | luminus_typing/owed | S | (c) guard elsewhere | the driver wrote "Equal" for a comparison it kept, and nothing asked it again | message |
| 373 | `ab0646007` | 11-28 | a mark of the calls raised could be spent from an attempt given up | luminus_count/log | Sl | types | a mark with a default and no attempt | message |
| 374 | `d18b9f9ad` | 11-28 | an Expected from an attempt given up could be read | luminus_typing/typed | Sl | types | a value outlived its attempt | message |
| 375 | `0a9f1a3f3` | 11-28 | a part made under other binders at the same depth was taken | luminus_typing/typed | Sl | (b) shape | binders named by de Bruijn level alone, not by identity | message |
| 376 | `60b0e5e4b` | 11-28 | a walk that never gave its part was dropped silently | luminus_typing/holds | Sl | (c) guard elsewhere | what was taken pending dropped where the walk never came | message |
| 377 | `5b7c22493` | 11-29 | -> () accepted; attributes before a declaration lost | luminus_syntax/parser | R | fits none | the parser lacked the case | diff |
| 378 | `3b1ca0adf` | 11-29 | an attempt given up kept the local members and meetings it made | luminus_checker_state/checker | R | state | the checker's tables marked by hand, two forgotten | message |
| 379 | `406fac2ef` | 11-29 | sections and codes of the diagnostics disagreed | luminus_diagnostics/code | W | text | the table of codes and sections kept by hand | message |
| 380 | `579145a6e` | 11-29 | an attempt given up did not take back every table | luminus_checker_state/checker | R | state | each field marked by hand; now every field must say how it comes back | message |
| 381 | `8eaaf19a8` | 11-29 | steps and sequences carried no attempt serial | luminus_typing/forms | Sl | types | a value outlived its attempt | message |
| 382 | `d91b3e55d` | 11-29 | a part made under a binder closed since passed the scope check | luminus_typing/typed | Sl | (b) shape | scope identity read by level; set-aside binders had no serial | message |
| 383 | `5995c49da` | 11-29 | a call leaning on an undecided member was dropped where the statement ended | luminus_count/log | S | (c) guard elsewhere | what leans was kept only where a later step would ask | message |
| 384 | `6480607eb` | 11-29 | a driver that returned early left a checkpoint open | luminus_typing/layer | Sl | (c) guard elsewhere | the end of a checkpoint was the driver's to remember | message |
| 385 | `c5dee5ae3` | 11-29 | what a walk taken up typed reached the sequence only through the driver's copy | luminus_typing/forms | Sl | a1 two drivers | the driver kept a copy of a verdict the rules owned | message |
| 386 | `77f813fec` | 11-29 | an attempt given up kept its statements in front and members | luminus_checker_tokens/in_front | R | state | marks by hand | message |
| 387 | `d0372a057` | 11-29 | a holding nested in a walk that waited taken as may not end | luminus_typing/holds | R | a2 two readers | two ways to take a holding; the answer depended on which walks waited | message, blame |
| 388 | `923137d2e` | 11-29 | a shape's levels were not stated under its mention; a shape copied its writer's reads | luminus_terms/block | S | a2 two readers | a shape's sites belong to two blocks (the writer's in work, the shape's frozen); facts of one dropped at the freeze | message |
| 389 | `7b94770c2` | 11-29 | a checkpoint left open was committed; a branch offered in a dead attempt | luminus_typing/layer | Sl | (c) guard elsewhere | commit was implied by not giving up | message |
| 390 | `bc0bfcfc3` | 11-29 | a sort written at a max asked of its levels what was asked above it | luminus_conversion/level | R | fits none | defined as the max made every level part of it | diff |
| 391 | `02e597484` | 11-29 | a subject an erased function gives held by its type's class | luminus_count/replay | S | types | the hold read from the class of the type alone, not from where the value came from | message |
| 392 | `01ce23392` | 11-29 | a match on an address asked nothing of the value; the checker held the condition | luminus_typing/tags | S | a1 two drivers | the condition was the checker's (read by shape), not the rule's | message |
| 393 | `a50c5985d` | 11-29 | the rule of a tag read a constructor its own way | luminus_typing/tags | R | a2 two readers | a second reader of "is a constructor" | message |
| 394 | `e92f6bdcd` | 11-29 | LUS7001 named a kernel that no longer exists | luminus_diagnostics/code | W | text | the message outlived the restructuring | message |
| 395 | `798880d2e` | 11-29 | an unbounded loop carried no Obligations | luminus_typing/join | S | text | the text added a rule the compiler did not yet hold | message |
| 396 | `31f7f98a4` | 11-29 | the static cell accepted in a function body | luminus_count/log | S | (e) gate | only the checker's computation refused it; where nothing computed, nothing refused | message |
| 397 | `944245ef1` | 11-29 | a local bound to a function that may not end held nothing | luminus_typing/holds | S | fits none | the binding gave its name only what is under fields | diff |
| 398 | `bcdd91436` | 11-29 | a ghost definition's value computed where the class was free | luminus_count/log | W | a2 two readers | the class of a constant read in two places (computed_here and the replay) | message, blame |
| 399 | `d8adba6db` | 11-29 | a lambda captured a whole local where it named a field | luminus_count/log | R | fits none | the capture noted the local whole | diff |
| 400 | `a5a7621ba` | 11-29 | positivity read a match on a call of an external whole | luminus_rules/positive | R | (b) shape | the branches read only where the spine began at a variable, by its shape | message |
| 401 | `686bb53e5` | 11-29 | a function type that runs read as a proposition; a linear value dropped | luminus_conversion/class | S | text | the text made a function type to a proposition a proposition; bcdd91436 then made it ghost | message |
| 402 | `a817d47d7` | 11-29 | static refused only where a lambda was open; said twice | luminus_count/log | S | (e) gate | the refusal held only where something computed the value | message |
| 403 | `bc891e7f4` | 11-29 | a projection narrowed the last capture noted wherever it read | luminus_count/log | S | (b) shape | the capture to narrow identified as "the last noted", not by its subject | message |
| 404 | `0ff54989b` | 11-29 | the owed list's .Nil taken as constructor 0 of whatever stood there | luminus_rules/known | S | (b) shape | a constructor named by a bare number, not by its former | message, blame |
| 405 | `30f1f4994` | 11-29 | a call through a field of a binder was no call through it | luminus_typing/verdict | R | (b) shape | the callee compared as the bare binder, not down its projections | message |
| 406 | `7f8c14725` | 11-29 | known_constructed asked the constructor of a value not at its weak head | luminus_conversion/known | R | fits none | a reader of the constructor that did not force | diff |
| 407 | `ae9a9c075` | 11-29 | a proof of a function type written erased whatever its kind | luminus_writer/proof | R | types | the writer makes every proof lambda with a fixed kind (erased) | diff |
| 408 | `26db542b8` | 11-29 | a field of a proposition read objective only as a parameter with Objective | luminus_typing/proposition | R | (b) shape | objectivity recognised by a syntactic pattern of parameters | message |
| 409 | `0fea81b82` | 11-29 | unification took a class of a quotient apart | luminus_conversion/unify | S | (d), (f) relation | unification took every constructor apart, a quotient's class among them | message, blame |
| 410 | `7c67dff9d` | 11-29 | two quotient types equal by their field alone | luminus_conversion/equality | S | (d), (f) relation | the row of equality per former read the fields only | message |
| 411 | `d7220cb6e` | 11-29 | two applications of an indexed former equal by fields alone | luminus_conversion/equality | S | (d), (f) relation | the row of equality per former read the fields only | message |
| 412 | `73083e6a2` | 11-29 | the attributes of a forward declaration not read | luminus_checker/definition | R | fits none | attributes read only on the definition | diff |
| 413 | `7167872e0` | 11-29 | a request a hidden constructor holds said LUS4018, not LUS4022 | luminus_checker_tokens/lib | W | fits none | the error did not ask why no token answered | diff, blame |
| 414 | `848694fa6` | 11-29 | what a checker function gives where code runs leaked its memory | luminus_count/constant | S | (e) gate | the value judged at two routes, not at a third | message |
| 415 | `a394516dd` | 11-29 | a checker call judged as a constant whole was LUS2029 (fix of a fix) | luminus_count/replay/closed | R | (e) gate | a fix at one route refused what the route does not concern | message |
| 416 | `241f4075c` | 11-29 | a level below a max refused unless the max named it | luminus_conversion/level | R | fits none | a fact has one level above, and a max was compared as one | diff |
| 417 | `9a07d620d` | 11-29 | the equality of two types of one former read fields only | luminus_conversion/equality | R | (d), (f) relation | rows per former hand-written; replaced by a row derived from the former (CIC^obs) | message |
| 418 | `346d40162` | 11-29 | unification told constructors apart before asking how values are one | luminus_conversion/unify | S | (d), (f) relation | conflict did not hold the evidence injectivity held | message |
| 419 | `6b4b80800` | 11-29 | the checker's memory leaked by a third route | luminus_count/constant | S | (e) gate | one check per route; now one predicate and one gate | message, blame |
| 420 | `20e5b7c6d` | 11-29 | a key of a token type copied the value into every call | luminus_count/log | S | (e) gate | held only because no caller could give one (a guard elsewhere) | message |
| 421 | `bd5e0df39` | 11-29 | the gate said LUS2035 of a token its own constructor built | luminus_count/constant | W | (e) gate | class and form mixed in one check | message |
| 422 | `9bf00675a` | 11-29 | three constructors of the library named by bare numbers | luminus_rules/known | S | (b) shape | a constructor named by its position | message |
| 423 | `f6fdadbea` | 11-29 | positivity read a parameter of another type by fields alone; proved Empty | luminus_rules/positive | S | a2 two readers | the type of the block read twice: own constructors with indices, another type's parameter by fields alone | message |
| 424 | `9a5e7e6a4` | 11-29 | a fact above a sort dropped as trivial; Russell's paradox | luminus_levels/facts | S | a2 two readers | each caller skipped trivial facts by its own test; now one place (keep) | message |
| 425 | `4092dc623` | 11-29 | the class of a type found by unification never judged in a check aside | luminus_count/log | S | (c) guard elsewhere | a check aside was taken back whole, and with it the fault it logged | message, blame |
| 426 | `bc666750b` | 11-29 | a sort met again above itself skipped | luminus_levels/facts | S | a2 two readers | same skip as 424 in a second walk | message |
| 427 | `6d9c8e94f` | 11-29 | examples: run binders in an older order | examples/ | L | library | examples written against an older signature | message |
| 428 | `f60e4ea25` | 11-29 | library: system.lus took entries by position | library/system.lus | L | library | library | message |
| 429 | `ded25c083` | 11-29 | library: stream.lus May without its thread | library/stream.lus | L | library | library | message |
| 430 | `d154c4eb1` | 11-29 | library: frozen_keeps_number asked decided equality to compute | library/ | L | library | library | message |
| 431 | `c7c5342d2` | 11-29 | a type stuck on a match had no head; None meant three things | luminus_checker_asking/token_requests | R | types | `None` stood for three things at once | message |
| 432 | `214065daf` | 11-29 | two addresses of two allocations not apart | luminus_conversion/addresses | R | fits none | addresses told apart only by a stated disequality | diff, blame |
| 433 | `ebcc8338b` | 11-29 | two readers of whether a value holds a binder given last | luminus_checker_asking/token_requests | R | a2 two readers | given_last_in and names_given_last, two readers that disagreed | message |
| 434 | `dccba833a` | 11-29 | an array emptied again in a loop's exit asked the deciders | luminus_checker_tokens/moves | R | fits none | no rule of computation for update twice | diff |
| 435 | `b04644cd2` | 11-29 | the static cell check took the weak head of every definition's value | luminus_count/log | B | cost | a check read every value, not the ones it concerns | diff |
| 436 | `f4245a463` | 11-29 | three codes named the wrong sections; the test failed unseen | luminus_diagnostics/code | W | text | the gate of the sessions did not run the test of the table | message |
| 437 | `32d53532b` | 11-29 | a match with no branch did not excuse the rest of a record that ended the path | luminus_count/replay | R | fits none | the excuse covered only the value, not the binders that ended the path | diff, blame |

## The sample

The 60 fixes, the commit that wrote the defective lines, and its kind. "Blame" is the commit that wrote most of the lines the fix changed; "context", where the fix only added lines, the commit that wrote the lines around them. "Read" marks the five moved by reading the diff.

| # | Fix | Day | Introduced by | Kind | How |
|---|---|---|---|---|---|
| 3 | `f2e700f44` | 11-11 | `0220b9038` 11-11 feat: classes, marks and the count of uses | feat | blame |
| 16 | `f2668da2d` | 11-11 | `69c758ffa` 11-11 feat: actions, the verdict of a call, and a new value bound in front | feat | blame |
| 12 | `9f1bd651e` | 11-11 | `0220b9038` 11-11 feat: classes, marks and the count of uses | feat | blame |
| 31 | `4b9362f9b` | 11-12 | `a4a85d01f` 11-11 feat(kernel): evaluation, conversion, typing and the admission of a block | feat | blame |
| 23 | `21123c07f` | 11-12 | `69c758ffa` 11-11 feat: actions, the verdict of a call, and a new value bound in front | feat | context |
| 47 | `74089d9b1` | 11-12 | `156eb9b39` 11-12 feat(kernel): a join point, a function bound by a statement of a sequence | feat | blame |
| 40 | `a1dfd7c29` | 11-12 | `ff5bae816` 11-11 feat(elaborator): the slice from source to frozen blocks, on the kernel's rules | feat | context |
| 59 | `265952e60` | 11-12 | `1fafc3a4f` 11-11 feat(kernel): evaluation as one machine with its stack in the heap | feat | blame |
| 33 | `45bc6145b` | 11-12 | `a4a85d01f` 11-11 feat(kernel): evaluation, conversion, typing and the admission of a block | feat | blame |
| 82 | `57e047ee9` | 11-13 | `1659e6b1c` 11-13 fix(elaborator): a join point is handed the locals whose types name what it carries | fix | blame |
| 60 | `07de80c67` | 11-13 | `af48858c8` 11-12 feat: a mention in a declared type of a member of its cycle is a call that goes down | feat | context |
| 64 | `d32109c08` | 11-13 | `40fcb6482` 11-13 fix(elaborator): a decided hole reads the hypotheses that wait on an unknown once it is solved | fix | blame |
| 95 | `504b04bfd` | 11-14 | `b348eaf9e` 11-12 feat(elaborator): a write to a local, and loop as a join point | feat | blame |
| 86 | `33f2cf7a4` | 11-14 | `b348eaf9e` 11-12 feat(elaborator): a write to a local, and loop as a join point | feat | blame |
| 111 | `dfb4be1ad` | 11-15 | `6ab4e3410` 11-12 feat: a function with a key a block binds by name is a member of its own | feat | blame |
| 138 | `1669deace` | 11-15 | `0e502dd3a` 11-15 feat(elaborator): one interface and one driver for every decider | feat | blame |
| 158 | `903384ee9` | 11-15 | `0bba8cba1` 11-15 feat: views into a number system, and #[unfolds_only_when_closed] | feat | blame |
| 179 | `7ed882b9f` | 11-15 | `156608fa6` 11-13 feat: an array is the list of its cells | feat | context |
| 177 | `7b1f96c59` | 11-15 | `41a8fdb96` 11-15 feat(kernel)!: goals and values a proposer builds are made by the rule of a call | feat | blame |
| 116 | `9cc55eda2` | 11-15 | `e5b034b96` 11-15 refactor(elaborator): a block's destination is read from the walk by its node | refactor | blame |
| 164 | `ddf2121f3` | 11-15 | `0e502dd3a` 11-15 feat(elaborator): one interface and one driver for every decider | feat | blame |
| 101 | `9112398f9` | 11-15 | `790a07c31` 11-14 fix(kernel): a declared former is positive only where its polarity says | fix | blame |
| 191 | `bf048f03f` | 11-15 | `3de088bdf` 11-15 feat(elaborator): numbers meet where nothing runs in a comparison of no typed operand and in one open binder | feat | blame |
| 190 | `f5d339ffb` | 11-15 | `0220b9038` 11-11 feat: classes, marks and the count of uses | feat | blame |
| 166 | `6861d5850` | 11-15 | `3de088bdf` 11-15 feat(elaborator): numbers meet where nothing runs in a comparison of no typed operand and in one open binder | feat | blame |
| 184 | `853533888` | 11-15 | `ca7d43ef5` 11-14 feat(elaborator): tokens leave a match where its paths meet | feat | blame |
| 193 | `a1e8fc4b5` | 11-16 | `6b9c4fa2b` 11-12 refactor: the scrutinee of a match is a typed part the rows take | refactor | blame |
| 199 | `4bb99c7bd` | 11-26 | `14b62fcb8` 11-13 refactor(kernel): a cell is kept only through the region, which asks what was read | refactor | blame |
| 266 | `e96035798` | 11-27 | `453d9e116` 11-15 feat(rules): rules of computation with conditions, read by the decided procedures | feat | blame |
| 206 | `5f716ae94` | 11-27 | `8f3e0e9ec` 11-15 perf(elaborator): a hypothesis holds where the refinement its reading read is in force | perf | blame |
| 204 | `361683b87` | 11-27 | `568240c46` 11-27 refactor(kernel): a part carries the record of its walk, and Walked, kept and the Send markers go | refactor | blame |
| 251 | `6df5fd598` | 11-27 | `29770d5e0` 11-27 refactor(kernel): the engine of the count runs over each finished statement | refactor | blame |
| 241 | `50d0a750d` | 11-27 | `f6dfdb6dd` 11-15 feat: the copies a block demands are walked when it ends; a binder that runs has a layout (LUS6002) | feat | blame |
| 270 | `6e0ef634a` | 11-27 | `7a08e8a6c` 11-15 feat(kernel): what no lambda captures is judged by Capturable (LUS4028) | feat | blame |
| 247 | `7e65b40a6` | 11-27 | `813db3713` 11-27 feat(loops): the parts of a loop's head are unknowns outside its join point | feat | blame |
| 203 | `be31b3e43` | 11-27 | `4a90a76b3` 11-27 refactor(kernel): a match and a statement that takes a value apart are values | refactor | blame |
| 245 | `57fa1d04a` | 11-27 | `699f80f39` 11-15 refactor(elaborator): one list of stages run by one driver, stage by stage over a statement's unknowns | refactor | blame |
| 257 | `71c36cf4f` | 11-27 | `32aaf9d11` 11-27 refactor(kernel): no question hands what conversion left blocked to whoever runs it | refactor | blame |
| 366 | `86b339845` | 11-28 | `0fb06bdaf` 11-27 refactor(kernel): the kernel is not generic over who runs it | refactor | blame |
| 333 | `03155ea56` | 11-28 | `f8375ad15` 11-28 wip(valid): the decider of Valid asks each field of the driver | feat | blame |
| 368 | `2d56a85eb` | 11-28 | `86b339845` 11-28 fix(rules): what is kept holds its refinement, and the rules stand under it | fix | blame |
| 288 | `df1ff914d` | 11-28 | `67d6ff857` 11-15 feat(elaborator): an attempt is a closure, and of one given up only what holds no value leaves it | feat | context |
| 321 | `d2bffacaa` | 11-28 | `cd92bab80` 11-15 fix(kernel): a value in hand reads a constructor by the one answer of whether a value is written with one | fix | blame |
| 370 | `a233c4c2d` | 11-28 | `198881dd2` 11-12 fix: a name bound in front is closed where its value is | fix | blame |
| 292 | `6ab404547` | 11-28 | `a19688970` 11-27 feat(elaborator): the pieces of an array are mended in order of address | feat | blame |
| 340 | `c646d6e41` | 11-28 | `61e3bb0ec` 11-15 feat(elaborator): proof by cases and disjunction in the driver of deciders | feat | blame |
| 356 | `2d794a1aa` | 11-28 | `6d3646437` 11-28 fix(tokens): a cell asked empty is forgotten without reading what it holds | fix | blame, read |
| 351 | `99d3e15c3` | 11-28 | `ca7d43ef5` 11-14 feat(elaborator): tokens leave a match where its paths meet | feat | blame |
| 322 | `57cf432b0` | 11-28 | `7810ae9aa` 11-11 feat(kernel): a stuck call is read by a rule of computation | feat | blame |
| 291 | `51bbc6906` | 11-28 | `a19688970` 11-27 feat(elaborator): the pieces of an array are mended in order of address | feat | blame |
| 289 | `bb68da7e3` | 11-28 | `221ade8c8` 11-27 feat(elaborator): a cell seen as its bytes and back, a step of an address | feat | blame |
| 432 | `214065daf` | 11-29 | none: the rule was never written | never | context, read |
| 409 | `0fea81b82` | 11-29 | `50db57805` 11-11 feat(kernel): a match that refines, by the unification of indices | feat | context, read |
| 437 | `32d53532b` | 11-29 | `61a976002` 11-15 refactor(kernel): the replay of the count is one engine over the paths and three analyses | refactor | context |
| 387 | `d0372a057` | 11-29 | `17eed6305` 11-28 fix(rules): the unknown a late walk stands for holds what its part will hold | fix | blame |
| 425 | `4092dc623` | 11-29 | `7444358fb` 11-27 refactor(kernel): an unknown is an open entry of the check, given its value once | refactor | blame |
| 404 | `0ff54989b` | 11-29 | `798880d2e` 11-29 fix(typing): an unbounded loop carries the Obligations of its thread with nothing owed | fix | blame, read |
| 398 | `bcdd91436` | 11-29 | `43ac87209` 11-14 refactor(kernel): one walk of a type reads the class, the judgments and what a type holds | refactor | blame |
| 413 | `7167872e0` | 11-29 | none: the rule was never written | never | context, read |
| 419 | `6b4b80800` | 11-29 | `a394516dd` 11-29 fix(count): the value of a checker call is judged for the checker's memory alone | fix | blame |
