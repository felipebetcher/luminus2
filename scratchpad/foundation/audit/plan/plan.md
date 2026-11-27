# The work left on the compiler, cut into units

What is left of the compiler, cut into units in the order they could be
built. Units done are on `main` and gone from here. Each unit's rows are
where to start; its session may find a better cut, and says so.

**Numbers are names**, kept when the order changes. The order is the order
of the sections.

**How rows are cited.** `a3.17` is the 17th row of the table of
`a3/map2.md`. Programs are under `scratchpad/foundation/audit/`. `s2 f3` is
a finding of a review, `1.10` a decision, "phases 24d" a list in
`owed.md`.

**Why this order.**
- Defects first: wrong programs accepted, crashes.
- A structure many units would pay for comes before them.
- The root of the tests is `library/`, the one copy of the library.
- Sizes follow phases 24, 24b and 24c, one session each, about 2,200 to
  3,500 lines: S about 2 hours, M 2.5, L 3, L+ 3.5.

---

## 0. The structure, before any unit

The user's order: the defects of structure the reviews and the joining
of the branches showed are fixed first, one at a time, in this order.
Each piece ends with what refuses the defect written again
(`units.md`), and starts from a program or a measure that shows it.
What is left is item 3, whose points are costs of the tests, kept for
the round on speed that comes when the language is whole; the units of
§1 wait for nothing here. Of cause 4, the tables of the compiler that
repeat the library, units 32 and 48 remove the rest.
`audit/s4/review.md` holds the causes with their instances.

3. **The cost follows what is read.** Measured on one machine of 4
   cores, the morning of November 15 against `main` that evening:
   `check.sh` grew 14% and the closing run 22%.
   - The oracle: a try walks its whole block, so a block costs its
     mutants times its size. One block of `arithmetic/midpoint.lus`,
     three blocks before ed531f58, holds 19,720 mutants and takes 241 of
     the oracle's 439 seconds of CPU. A try is to cost what follows it
     in its own member.
   - The meetings net is 84% of the CPU of the closing run, 68 ms a
     check over 49,533 checks, each a whole program checked again.
     Every check of a run keeps its records in one store, so a rewrite
     takes the record of each block it left as it was
     (`architecture.md`, What a run keeps); in a closing run they save
     904 M steps of 3,437 M. Measure first what repeats in what is
     left.
   - The programs binary: the first check of each program costs 18%
     more CPU for 5% more programs. No cause found yet.
   - `cargo test` runs its binaries one after another, and one long
     test holds a binary on one thread.

   And of one check, seen on the round on the kernel's shape, each on one
   check of the base of the library (`luminus check --root std=library
   library/prelude.lus`, about 21 G instructions in the profile `cargo
   test` builds), where the clearer design took a few percent:
   - The value conversion gives an unknown is checked at the entry's
     type where it is given (`Check::give_entry`, nothing showed its
     type): 7,319 values, 0.46 G, about 66 thousand instructions each,
     a walk of a small term under a checkpoint. A pair that kept the
     type it was compared at would show it, but conversion is untyped.
   - The notes of what a block reads, which the records need, cost a run
     that keeps none about 4%; a run that keeps them noted 8.31 M reads
     of 66,034 parts, 80% the kind of a member (`gives_proof`,
     `only_when_closed`, `height`, `known`). The merge of the records
     moved the base from 22.1 G to 23.0 G, not read further.
   - A quiet question of the closure of equality is a whole decision
     over every hypothesis in scope, and the reading of hypotheses into
     arithmetic repeats.
   - The class of a type is asked for a new key where one former stands
     in two frames that hold equal values (6,910 of 7,680 such misses):
     an environment known by its values, a frame keyed by its parent and
     its values, would make them one. The memo of values keeps an entry
     for a term asked once to the end of the check, up to 23,686 entries
     and 2 to 4 MB; Rocq keeps the type of a subterm only where the term
     holds it twice (`kernel/typeops.ml`, `HConstr.refcount`).
   - A read of a variable with no value is noted nowhere, so an answer
     that waits is hidden under every refinement that came in after it,
     not only under one that defines what it read: 20,712 class
     questions and 6,066 stuck ones. Noting such reads as the unknowns
     met are noted would make it exact.
   - The engine of the count waits on any unknown open, not only on
     those the count reads, so a quarter of the statements of the base
     are counted later than where they end (262 of 1,119 ends). Telling
     which would need the replay to say it waits before an analysis
     changes its state.
   - A message's term gives each value it settles a whole budget of
     steps.
   - A walk of a spine spends no step (`Check::spine`, `head_call`), so
     no bound of steps catches a walk repeated at each level, and only
     the time of the tests of depth shows it. A step for each level
     would, and moves every count of steps.
   - One value of a term costs about 400 instructions an evaluation
     against the run of the machine it saves: with it off the base takes
     0.3 G fewer instructions and 0.55 M more steps.

## 1. The units, in order

Stage 1, the defects and the structures their fixes need, is done.

### Stage 2: the checker whole

#### 26b. One value, stated by instance

- **Subject.** `language/theory.md`, What a type is made of: whether a
  type has one value is `OneValue` of the prelude, which a declared former
  has where it states an instance; the mend reads it for a token that
  holds no more than its type (`language/tokens.md`, The moves).
- **The cause, as unit 26 found it.** The kernel reads one value in two
  places: the class, where every `tracked` external whose binders hold no
  `tracked Type` is a token of one value (`class.rs`, `is_token_former`,
  read as `TypeClass::single`), and the walk `OneValue` (`convert.rs`),
  whose leaf is that class. Stating it by instance needs `OneValue` as a
  judgment whose instance the table holds at a former
  (`Stating::Instance(Judgment::OneValue)`), and the walk of `convert.rs`
  and the judgments of `judgment.rs` are two walks a judgment `OneValue`
  would have to be one of: that is the design, not a line.
- **The accepted set moves.** A `tracked` external with no instance stops
  being one value: two tokens of its type no longer convert, and the mend
  no longer takes one it does not name. `language/` already says so; the
  compiler trails it. The library needs an instance at every former that
  relies on it: `Access`, `Allocation`, `Shell`, `Stake`, `Opened`, and
  those the tests show.
- **Rows.**
  - a5.14: a program over a former with one value.
  - a4.28: a mend over `Shell`, `Open` and `Stake`.
- **Needs.** Unit 26 (landed).
- **Size.** M.

#### 26c. A request the deciders cannot answer yet waits

- **Subject.** From unit 62, which unit 26 carried and did not build:
  - a request whose part the deciders cannot compare yet waits, and
    writes its moves once it is answered. The program
    (`audit/s4/review.md`, §1): `big = at_most(n = _, ...)` gives
    `half_of(?n) <= p`, `?n` is `k` only when the definition ends, and
    `keep(at = at, p = 1/3)` needs `1/3 < p` from `big`. Accepted is
    right; today the search stops with LUS2002 at the call (`moves.rs`,
    `part_taken`, `Proved::Waits`);
  - an equation picks its instance at once where no operand has a type
    known, while an order waits as a walk for the type (`operators.rs`,
    `Step::Compare`); an equation stated at an unknown type with only its
    instance waiting, as Lean's `BEq ?α`, would let it wait as an order
    does.
- **The cause.** The design that opened a statement in front before its
  part and read the count ahead was set aside (`README.md`, Open, with
  the two `wip/` branches): the search keeps its own account of a path
  (`tokens/index.rs`), and a statement in front is written after its
  part. How a waiting request reserves its moves, and how a later
  request at the same address sees them, is to be designed on the index,
  the log and the open entries (`entries.rs`). Lean postpones an
  instance problem and retries it only when a metavariable in its type is
  assigned (`Elab/SyntheticMVars.lean`, `isStuckTCUnchanged`).
- **Needs.** Unit 26 (landed).
- **Size.** L.

#### 26d. An instance of `Fractional` is proved, not assumed

- **Subject.** Unit 26 made each instance of `Fractional` an `external`
  (`fractional_of_access`, `_shell`, `_allocation`, `_seen`, `_stake` in
  `library/memory.lus`, `fractional_of_device` in `device.lus`): an
  assumption with a row in `model/README.md`. Three of them pair moves
  the model already proves; `Device`'s is new, and assumed though
  `split_device` and `join_device` prove it in Luminus. And a program's
  own former gets its instance only by an `external` of its own: a user
  assumes the law of split and join where the language should check it.
  The first aim of the language is that every program the theory allows
  can be written; here the proof exists and cannot be given.
- **The cause, as unit 26 reported it.** `Fractional` is over the token
  as a function of its part alone, so an instance has the former's other
  binders, and its fields are tracked functions that mention them. Each
  way to write that as a definition is refused today: an instance that
  runs would be code with a symbol; an erased one is refused where a
  move stands (LUS4002); a tracked lambda that captures `content:
  Content(T)` is LUS4028. `Forgettable` at `Access` is a definition
  (`.(forget = forget)`) because its family takes every binder, so
  nothing is captured.
- **What unit 40 left.** `fractional_of_device` is a definition, a
  record of two tracked lambdas over `split_device` and `join_device`,
  and its row is gone: a tracked lambda's body is counted wherever it
  stands, so the record is no longer refused where a move stands. Of
  the three refusals, the third stands and is right: a tracked lambda
  that mentions `content: Content(T)` at a type variable captures what
  `Capturable` does not decide (LUS4028). The same instance with a
  premise `capturable: Capturable(T)`, as `Splits(T)` is one, stands
  (the program is in unit 40's report). The other instances have no
  moves of their own to pair (`fractional_of_access` is the assumption
  itself); what is to weigh is whether each takes `Capturable(T)` as a
  premise, which narrows it, or the trait takes the content as a
  binder of its moves.
- **Rows.** Each `fractional_of_*` a definition over the moves it pairs,
  its row gone from `model/README.md` or naming only what the moves
  owe; a program whose own former states an instance by a definition.
- **Needs.** Unit 40.
- **Size.** M.

#### 33. Steps of an address

- **Subject.** `s3 f2` with `s1 f7`:
  - each kind of step gives its relation (`Same | Inside | Covers |
    Apart | Overlap | Doubt`), its cut and its mend;
  - the class of an address is read from the congruence closure;
  - `Field`, `Cut`, `Mend`, `Sized` and `Array` become one form of an
    operation the checker writes.
- **Compiler.**
  - `addresses.rs` (`Step`, `relation`, `class`).
  - `tokens/` `cut_down`, `mended_at` and `piece_at` become loops
    over steps.
  - `form.rs` and its matches in the kernel.
- **Rows.**
  - a6.20: `at_cell` and `at_offset` with the laws of a range of a
    range, as rules, read by a program over two cells.
  - a5.16: `Device`'s cut by field with no shell, a cut of a former other
    than `Access` by a field step, as an instance of a trait of
    `memory.lus` the search writes through (`tokens/moves.rs`,
    `moved_through`, as unit 26 left the moves).
  - Also phases 24d: an equation of two addresses with no local links
    their roots.
- **No program yet** (what the closure sees; taken when a program shows
  them): two calls that differ at an argument whose cast does not compute
  (a variable of an indexed type) are not proved equal; a list equal to a
  call only by a hypothesis is not matched (matching modulo the closure's
  classes).
- **Library and model.** The range laws in `memory.lus`, as rules.
- **Needs.** Units 26 and 31.
- **Size.** M, about 2,500 lines (`s3 f2`: `addresses.rs` doubles from
  200 lines, about 250 generalized in `tokens/`; `s1 f7` small to
  medium).

#### 34. Arrays by range and by cell

- **Subject.** Phases 24d's moves:
  - an access to an array is cut where a cell or a range is asked, and
    any number of pieces are mended in order of address;
  - the contents of the pieces are spelled as `memory.md` says;
  - tokens in the contents of accesses at any depth;
  - a content that is no constructor of `Content` is opened.
- **Compiler.** The range and cell steps of unit 33, with their moves as
  instances (`cut`, `mend`, `as_cell`, `as_array`, `spread`,
  `gather`).
- **Rows.**
  - a4.42: `a4/m2/array_cut.lus`.
  - a4.6, a4.7: `a4/m2/forgetting_at_index.lus`: a cell asked empty by
    `content_at(cells, i) == .Uninitialized` is forgotten first, by
    `forget_at` of `memory.lus`, a definition over the cut by cell, which
    this unit builds; `tests/memory/cells.lus:22` changes with them. The
    forgetting itself is one move (`moves.rs`, `forgotten`).
  - a5.15: the range moves read by a program that cuts and mends.
  - a5.2: `a5/m2/candidates_deep_cell.lus`.
- **Library and model.** The range moves as instances in `memory.lus`.
  A model row and lemma for each new `external`.
- **Needs.** Unit 33.
- **Size.** L, about 3,500 lines (phases 24d).

#### 35. The facts of tokens and apartness

- **Subject.** What the checker knows of its tokens:
  - the five facts are hypotheses of every hole;
  - `bounded`, `apart`, `agree`, `below_frozen` and `placed` are stated
    where their token comes in;
  - two addresses are apart by the laws of `memory.lus`;
  - a `Pointer` in hand is bounded.
- **Compiler.** The facts stated at the binding that brings a token in,
  read as hypotheses where a hole speaks of what they speak of.
- **Rows.**
  - a5.18: `a5/m2/checker_facts.lus`.
  - a6.21: two cells of one array apart.
  - a4.1: `a4/m2/address_bound.lus`.
- **From the library (#965).** `library/programs/allocations_apart.lus` (examples/files, widths,
  lanes, error): a frame local and a constant are two allocations.
- **Library and model.**
  - The roles of the facts.
  - The laws of apartness in `memory.lus`, proved in `model/`. They can
    be prepared ahead (section 3).
- **Needs.** Unit 34.
- **Size.** M, about 2,500 lines.

#### 36. Some-types

- **Subject.** A some-type in memory and in types:
  - `Pointer` over a some-type;
  - a cell of a some-type and its access;
  - `x.pointer` with the positional parameters left out;
  - the cut through a some-type;
  - views and their two moves;
  - the erased address of a full type;
  - the layout of a some-type.
- **Compiler.** `some.rs`, `cells.rs`, the views, and the layout's
  reading of a bare former as its some-type.
- **Rows.**
  - a1.27, a1.28: `a1/p2/some_pointer.lus`.
  - a4.5, a4.15, a4.21, a4.25: `a4/m2/some_type_cell.lus`.
  - a4.22, a4.23, a4.24: `a4/m2/views.lus`.
  - a7.21: `a7/m2/some_type_layout.lus`.
- **From the library (#965).** `library/programs/some_type_by_name.lus` (array_list, twelve lines),
  a second program of a1.27, a1.28 and a4.5.
- **Library and model.** None.
- **Needs.** Units 13 and 33.
- **Size.** L, about 3,000 lines.

#### 38. A variant in a cell

- **Subject.** Phases 24e:
  - where an access states `.C`, the cell is the record of `.C`, cut
    and mended with a shell that keeps the tag;
  - a `match` on an address;
  - a write with `.Uninitialized` fields starts `.D`;
  - a variant is shown full and moved out whole.
- **Compiler.** A cut at a constructor, as a step of unit 33. The tag
  through the walk. `rows.rs` for a scrutinee that is an address.
- **Rows.**
  - a4.26, a4.32, a4.33, a4.34, a4.35, a4.36: `a4/m2/variants.lus`.
  - a2.11: `a2/p2/match_address.lus`.
  - a5.17: `a5/m2/match_address.lus`.
  - a4.2 and the `whole_coin` half of a4.4: `a4/m2/full_variant.lus`.
- **From unit 37.** The mend owes the index equation where the fields fix
  an index that does not convert with the cell's, and casts the content
  along it (`memory.md`, An index). Today that is LUS2001:
  `type (n: Natural) { Holds(k: Natural): Self(k) }` in a cell of
  `Self(3)`, after `mutable at.k = m`.
- **From unit 14, once the text settles it (section 2).** A path to an
  erased field of a record in a cell can be read nowhere. Where nothing
  runs, no path goes through an address (LUS2011). Where code runs, the
  value is ghost. `memory.md` says such a path is a projection of the
  content. The rule on erased paths lets a projection of an access's
  content through, since it reads no memory. `cells::content_field`
  already has that branch, and nothing reaches it today.
- **Library and model.** None.
- **Needs.** Units 32, 33 and 37.
- **Size.** L, about 3,500 lines (phases 24e).

#### 40. Functions and lambdas

- **Subject.**
  - A function with no value takes the kind of the expected type.
  - `function () { }` with nothing expected has no value.
  - A lambda may mention a key.
  - A lambda for a tracked function type: its tokens are its binders,
    and its result is found at its end.
  - A lambda's environment `Kept` (1.15).
- **Compiler.** The lambda in `functions.rs`, its captures in
  `count.rs`, and the search inside a lambda.
- **Rows.**
  - a1.3: `a1/p2/function_no_value.lus`.
  - a2.1: `a2/p2/fn_no_binders.lus`.
  - a2.2: `a2/p2/fn_expected_kind.lus`.
  - a2.3: `a2/p2/fn_key_capture.lus`.
  - a2.4: `a2/p2/fn_tracked_lambda.lus`.
  - a2.5: `a2/p2/fn_environment.lus`.
  - a5.31: `a5/m2/kept.lus`.
- **From the library (#965).** Two programs:
  - a `match` in a tracked lambda on a token `Out(old)` is LUS2029 where
    it passes outside the lambda (arc 1178):
    `library/programs/tracked_lambda_match_on_indexed.lus`;
  - a lambda given as an entry waits for an unknown that a token of its
    statement fixes (`syntax.md`, `7dfe977`; arc 749, examples/flag 68):
    `library/programs/lambda_binder_from_token.lus`.
- **From unit 9b.** A local function whose binder type holds a block, a
  `match`, a loop, a lambda or a `type` is not read ahead, so one with a
  binder chosen at compile time is LUS2018 where it should be lifted. A
  signature is read twice, once for the lifted path and once for the
  closure (`functions.rs`, `local.rs`); read once, it serves both.
  `KeyOutOfPlace` already covers binders chosen at compile time.
- **Library and model.** `make` of `trade.lus` and `create` of
  `invariant.lus` take the shape of 1.15. `spawn` takes it in unit 44.
- **From structure 2.** Whether the body of a function written inside a
  constant standing runs. `tests/inductive/unbound.lus`, `two`, under
  `bound-local+called-function`, is LUS6002 (`tests/meetings/waits.txt`):
  `two: Tree = { meeting = function () -> { Tree } { { meeting: Tree =
  .Node(...); meeting } }; meeting() };`. `Tree` states no class, so it
  joins its fields and is in the program, and its inline recursive
  `Forest` gives it no layout; the binder `meeting` stands in a function
  body, which the count reads as code that runs wherever it is written
  (`luminus_kernel` `CLAUDE.md`, `constant.rs`: "a body of a function
  inside a standing is code that runs again"). `language/` says nothing
  of it. `main` was silent before structure 2 because the value of a
  top-level definition was never taken (`Check::definition`), so a
  value walked apart there had its events never replayed and no layout
  was asked; the kernel asks one only where the block states it read
  `layout` (§0, item 4). Found, not decided:
  - (a) A function written anywhere is code, since its value may reach
    the program: the rewrite pair then does not keep meaning for a type
    with no layout.
  - (b) A body inside a constant runs only where its function is part of
    the value the checker computes. Sized from what was read: the replay
    is one forward pass whose analyses act at each event (an `Engine`
    kept between its runs, over each finished statement of a sequence
    of the definition's own, `replay.rs`, `count_finished`), and
    `compiled.rs` asks the layout at each `Bind`, before the standing
    ends; whether a function is in the value is known only where
    `closed.rs` reads the value form at the end of the outermost standing
    (`constant_whole`). So `Event::Function` would carry its term or
    site, `constant_whole` would list the closures the value form holds,
    and each analysis with obligations inside a function body (the
    layouts and copies of `compiled.rs`, the reasons of `runs.rs`) would
    keep them per function until the standing ends, across the runs of
    the engine, and drop those of a function the value does not hold.
    The elaborator states actions and copies from the same replay.
  - (c) "Only what was asked for exists" (`CLAUDE.md`): a layout asked
    where code is made of the function, at the copy that runs it
    (`copies.rs`), not where the function is written. Not tested.
  The leaning of structure 2 is (b): `two` computes a `Tree` and no
  function reaches the program, so asking a layout of what never runs
  refuses a program the theory allows; (c) may give it with less
  machinery, since copies are already walked on demand.
- **Needs.** Units 16 and 19.
- **Size.** L, about 3,000 lines.

#### 41b. Join points as the kernel holds them

- **Subject.** **From unit 12.** The kernel decides which function is
  "the body awaited" by order: a flag on the caller in work
  (`awaits_function`), held back while a declared type is walked and
  set again after (`termination.rs`, `hold_body`, `body_awaited_again`,
  called from `binders.rs`, `entries.rs`, `writer/applied.rs` and
  `writer/proof.rs`), so the next function rule claims the binders.
  Unit 12 fixed the instance (`meetings.rs`, `read_back`). The awaited
  body becomes a value the rule is given, not a position, so a function
  written back cannot claim it. The rule of a definition and of a join
  point are values their driver advances (`oracle/admit.rs`, `join.rs`), so
  where the body is given is a step of one of them; which, the unit
  designs.
- **Needs.** Nothing. Before 41, which builds on join points.
- **Size.** S.

#### 41. Loops carry types

- **Subject.** 1.10 at a loop's head, by `s3 f5`:
  - the body is walked once with the parts as unknowns;
  - `meetings::differing` decides them over the summary;
  - a part a step waits on and that waits on that step is opened;
  - a token invariant found at the entry and each call;
  - a loop's exit where a field is a token whose index the loop opened.

  `loops.rs` splits into writes, labels and loops (`s3 f9`). The other
  items of phases 24g come with it: a token given back in a label's
  entry, and a token in a field of a carried local.
- **Compiler.** `loops.rs` `signature` and `join_in`, one reserved erased
  binder per part, and `meetings.rs`. An unknown is an open entry of the
  kernel's table (`entries.rs`), and a statement in front is opened
  before its part, its type an entry its meeting solves (`front.rs`,
  `meetings.rs`). The parts at a loop's head as unknowns are to be
  designed on that: what an entry of a part is, and where the loop's
  meeting solves it.
  A statement in front is written after its part, with its type the
  meeting's result.
- **Rows.**
  - a3.24, a3.25, a3.26, a3.27: `a3/p2/loop_tally.lus`.
  - a3.18: `a3/p2/token_invariant.lus`.
  - a2.13: `a2/p2/meet_loop_exit.lus`.
  - a3.29: `a3/p2/fill.lus`.
- **From unit 12.**
  - Possible defect, untested: inside a loop, a plain binding `i = q`
    that shadows a written variable is passed at a call as the current
    value. `syntax.md`, Blocks, says a binding hides a name and does not
    write it. The unit writes the program first.
  - Not built: a call that comes back (`values.md`, `loop`, Where nothing
    runs; a3.23) inside a `tracked` function.
- **From unit 12, by way of unit 22.** Where a call of a loop does not fit
  its telescope, its LUS2001 is blamed on the `.Zero` end of the `match`,
  not on the call: `tests/loops/telescope.lus`, `count` against `early`.
  The error comes from the check at the loop's exit. The types at the
  loop's head are decided by the meeting of its entry and its calls, so a
  bad call is accepted by whatever the meeting chose. Blaming the call
  needs the head decided from the entry and each call before they are
  checked, which is this unit's walk with the parts as unknowns. The
  mark turns with it.
- **From unit 62.** A `match` with `break`s and writes cannot wait
  inside its loop: taken up after the loop around it went on, it no
  longer stands in that loop, so `expression.rs`, `checked`, takes up
  what a part waits on before the part meets its type
  (`tests/loops/in_an_expression.lus`, `mutable c = c + match 0 < m {
  .No { again.break(c) } .Yes { ...; 1 } }`). Without that, 12 programs
  fail under the plain order of wakes. A step kept inside a loop that
  stands in it when taken up is this unit's walk of the body.
- **Library and model.** None.
- **Needs.** Units 15, 16 and 28 (for `fill`).
- **Size.** L+, about 4,000 lines (`s3 f5`: "large, but it replaces the
  rounds").

#### 42. Logs and the trace

- **Subject.** 1.10's logs:
  - `log(binder = monoid)`, with a trait `Monoid` (a role) whose instance
    holds the operation and its laws, and an `opposite` for `Effects`
    (unit 1b);
  - a log carried at a meeting by taking the entry off its end;
  - the `did` of `Effects(append(did, done))` found;
  - a function writing a log stands where its entries are asked.
- **Compiler.** The log rule in `meetings.rs`, used by unit 15's
  meetings and unit 41's loops.
- **Rows.**
  - a1.20: `a1/p2/attribute_log.lus`.
  - a1.26: `a1/p2/written_log.lus`.
  - a2.18: `a2/p2/meet_log.lus`.
  - a2.19: `Effects` with its log.
  - a3.28: a loop over the `Effects`.
  - a5.44: `a5/m2/trace.lus`.
- **From unit 1.** `attributes::read` checks `log`'s place and arguments, then
  stops with LUS9004 (unit 2). This unit replaces that with the meaning,
  and checks the semantic half of the place: a former of class `tracked`.
  `Declared::Sort { class, .. }` already carries it.
- **Library and model.** `Monoid` and its instances; `log` on `Effects`
  and `ArrayList`.
- **Needs.** Unit 41.
- **Size.** M, about 2,500 lines.

#### 44. Waits, part one: obligations, signals, the wait

- **From unit 43.** A local function with a key binder that calls itself
  with no list is still LUS5001: its second walk (`measure.rs`) is of
  top-level definitions and of cycles.
- **Subject.** 1.14, rules 1 to 4:
  - `Obligations` and its split by `spawn`;
  - signals with levels;
  - a wait only on a signal below every level owed;
  - a turn that waits may give the next turn any measure below the
    measure of the call that entered the loop, in the order of its
    cycle. A loop entered from outside its cycle has no such bound. A
    signal no longer counts as owed for the rest of the turn;
  - a turn that waits is a call of its own loop's name from that loop's
    own body. A call of an outer loop's name from an inner loop or a
    lambda is an ordinary call of the cycle, and goes down;
  - `unbounded` entered only while owing nothing.
- **Compiler.**
  - A new `Measure` in `termination.rs`. The checker keeps the
    caller's measure as a ghost value (it already proves the entry
    measure below the caller's at the entry call) and compares each
    waiting turn against it. Where a cycle of calls is whole is what the
    builder states (`close_cycle`), read where the rules stand on the
    clock of the block in work (`Check::stand_at`); the elaborator keeps
    no copy of it.
  - The ranks the compiler claims are the cycle's place in the order of
    cycles, then the measure, then the position in the body. Every call
    and every `spawn` goes down in them.
  - `Below` is decided by the arithmetic. `Obligations` is of its thread
    (unit 20).
- **Rows.**
  - a2.20, a2.24, a3.33, a3.34, a5.32, a5.33, a5.34: programs over the
    new declarations: a lock, a join, a spin, a wait out of order.
- **From the model (#964).** A signal is named by the address of its flag.
  The program allocates the flag, then makes the signal with that
  pointer: the allocation is not inside the make. Set, observe, wait and
  a call name a signal by that location, with no counter and no extra
  word. `model/README.md` has one item per ghost operation, saying what
  the emitted code must make true.
  `language/concurrency.md`, Waits, does not state how a signal is
  represented. It says only that a turn observes a signal unset in its
  atomic step, so the text does not change. The declarations of
  `threads.lus` (`Signal` over the flag's `Pointer`) and their rows in
  `model/` carry it.
- **Library and model.**
  - `threads.lus`:
    - `Signal`, `SignalState`, `make_signal`, `set_signal` and `Below`
      are added;
    - `spawn` and `join` take `Obligations`;
    - `lock` is a fair lock by tickets, and `try_lock` is added;
    - `Blocking`, `May` and `Forever` go.
  - The model's rows and lemmas of each new `external`, and the
    `external` of the visibility of stores.
- **Needs.**
  - Units 20, 40 (`spawn`'s environment) and 43.
  - The sentence of the rule in `language/concurrency.md`, Waits, which
    #959 is writing. Until it lands, the text still says the signal
    counts as owed for the rest of the turn.
- **Size.** L+, about 3,500 lines with the library.
- **Risk.** The rule is proved over an abstract system of threads
  (`model/theories/waits/`, `no_fair_infinite_run`; `model/README.md`
  states it). The stage that ties it to the machine is still running
  (#964).

#### 45. Waits, part two: server loops and `main`

- **Subject.**
  - A loop with no measure is accepted where each turn's `did` holds an
    observable event, or makes a limit go down.
  - `Observable` is a role.
  - The tokens in scope in `main` from its first statement, and what it
    may leave at `}`.
- **Compiler.** The measure of observable events in `termination.rs`.
  `main` gets its tokens in the elaborator.
- **Rows.**
  - a3.35: a server loop, and a poll that only meets `.WouldBlock`.
  - a5.45: `Observable` declared.
  - a5.43: a `main` that uses its tokens and leaves owing.
- **Library and model.** The role `Observable` in `effects.lus`.
  `device.lus` and `effects.lus` check.
- **Needs.** Units 42 and 44.
- **Size.** M, about 2,000 lines.

#### 46. Static memory and the levels of the program

- **Subject.** `memory.static`:
  - a cell whose name is its address;
  - its access in scope in `main`;
  - `mutable name.dereference = e` of a top-level name;
  - the levels of a static cell's type are levels of the program, one
    table of the run, LUS2006 over the whole program.

  These are the static memory of phases 25 and the levels of phases 31.
- **Compiler.**
  - A static root of the place (unit 13).
  - The table of program levels in the run. The proposer raises the
    ranks, and the kernel checks each fact by lookup.
- **Rows.**
  - a3.55: `#[role(static)]`, with a program that writes a static cell.
  - a7.11: a static `List(Type)` cell read at two levels.
- **Library and model.** `#[role(static)]` on `static` in `memory.lus`.
- **Needs.** Units 13, 17 and 45.
- **Size.** M, about 2,500 lines.

#### 47. Bytes

- **Subject.** Phases 24f's moves:
  - between a cell and its bytes (`as_bytes`, `as_full_bytes`,
    `as_value`, `as_uninitialized`);
  - a narrower cell by `retype`;
  - `copy_bytes` and `freeze_bytes`;
  - the checker's memory read through them;
  - no import for them.
- **Compiler.** The bytes step of unit 33, with its moves as instances.
- **Rows.**
  - a5.20, a4.47, a3.52, a6.28, a6.29: programs over the moves of
    `bytes.lus`.
- **Library and model.** The moves over cells in `bytes.lus`. A model row and lemma for each new `external`.
- **Needs.** Units 26, 31 and 33.
- **Size.** L, about 3,000 lines.

#### 48. The rest of `Valid`

- **Subject.**
  - A tag byte read from a `u8` of the scope, or one byte at a time.
  - An array in hand is a value.
  - `address_as` keeps the bound.
  - Bytes written out before a stretch of numbers are read at their
    place.
  - Also phases 24f: `rep` at `Unaligned(T)`, and
    `array_of_plain_is_plain`.
- **Compiler.** `valid.rs` and `rep.rs`.
- **Rows.**
  - a6.25, a6.26, a6.27, a6.31: `a6/p2/valid.lus`.
- **From the library (#965).** `rep(pack(x))` is `rep(x)` at every `T`,
  since `layout(Unaligned(T))` is `.Unaligned(layout(T))` (`memory.md`,
  `7dfe977`; bytes 2760): `library/programs/rep_of_pack.lus`.
- **Removes a table** (cause 4 of `audit/s4/review.md`): budget for library
  lemmas that never stood, which the table let the compiler use unchecked.
- **Library and model.** None.
- **Needs.** Units 20, 32 and 47.
- **Size.** M, about 2,500 lines.

#### 65. A `match` on a name whose value is known

- **Subject.** A `match` on a name or a path whose value the checker
  knows, a top-level definition such as `target`, refines it as it
  stands in each branch (`syntax.md`, Refinement: "a name or a path is
  refined as it stands"; "a `match` reads alike where its scrutinee is a
  variable and where its value is known"). Today the branch of a
  constructor the value omits is checked at the type expected with the
  name read as its value: in `match flag { .A { 1 } .B { .A } }` at
  `F(flag)`, the branch `.B` is checked at `F(.A)`, so `.A` is LUS2024.
  Over a local the same rows stand.
- **Compiler.** `luminus_elaborator`: `rows.rs`, `meetings.rs`,
  `loops.rs`; `luminus_kernel`: `rules/convert.rs` (`occurs_as`),
  `writer/quote.rs` (`quote_abstracting`).
- **The causes, as unit 50 found them.**
  - Where nothing runs, `rows.rs` reads the type expected over the
    scrutinee (`quote_abstracting`, then `family_motive`) only where the
    scrutinee waits (`waits`: its weak head is a neutral), and the
    kernel's `occurs_as` finds only a value that waits, so a mention of
    a member with a body never occurs.
  - Where code runs, the ends of every `match` meet
    (`loops.rs`, `writing_part`; `meetings.rs`, `begin`): the `match` is
    given an unknown result, so no motive is read off the type expected,
    and each end is checked against that type as it stands
    (`meetings.rs`, `end`, `value_asked`). A variable is refined in the
    branch by the kernel's refinement; a global name has no variable for
    a refinement to define, so nothing reads it as the constructor.
- **What unit 50 tried, and took back.** It read the motive off the type
  expected for every scrutinee (`abstracted` in place of `waits` in
  `rows.rs`) and let `occurs_as` take a mention of a member alone as an
  occurrence of a mention of the same member, compared by block and
  member after forcing both (the scrutinee's value is a suspension, not
  a rigid). The occurrence is then found (`F(flag)` abstracts to a
  family), but where code runs the meeting gives the `match` an unknown
  result first, so no motive is read; and where nothing runs the branch
  `.B` is still checked at `F(flag)`. So the change of `occurs_as` alone
  is no fix: a branch is checked at the type expected, not at the
  motive's instance, wherever the scrutinee is no variable. The cut is a
  rule of the elaborator's `match` over a scrutinee that is no variable,
  read in both places: the type each branch and each end is checked at
  is the type expected with the scrutinee, as it stands, read as the
  branch's constructor.
- **Rows.**
  - a5.37, its sentence "each branch is checked at the type of its own
    machine" (`library.md`, The target): `a5/m2/refine_name.lus`, and
    the same over `target` in `tests/modules/std_target`.
- **Beside it.** An open point (`scratchpad/foundation/README.md`,
  Open), whether a name the
  elaborator adds for a value given straight back is a binder that runs,
  is in the same code, the ends of a `match` that meet and the name an
  end is bound as (`meetings.rs`, `EndValue::Named`), but it is another
  question: the class of a binder the elaborator adds, where this one is
  the type an end is checked at. A session that changes how ends are
  checked meets both.
- **Who reads it.** A program that branches on `target` with a type that
  differs between targets: the library's (unit 51; `system.lus` today
  branches only at one type) and code generation, where only the
  branch of the target is code (unit 57).
- **Needs.** Nothing structural.
- **Size.** M, about 1,000 lines.

#### 51. The library and the examples check whole

- **Subject.** `library/` and `examples/` check with no error. What the
  library shows; phases block 8 names some:
  - `lexicographic_accessible` at `prelude.lus:1766`;
  - a decimal numeral read in the square of its digits;
  - the class of a `type` that holds itself at other value arguments;
  - `read_after` off the syntax;
  - the brand of a value against a rollback.
- **Rows.**
  - a5.38: `luminus check` on every file of `library/` and `examples/`.
  - `rounding.lus` and `examples/error.lus` end within a minute (from
    unit 23, which made a shared term read once but could not confirm it).
- **From unit 16b.** Whether the library lines the audit cited in `arc`,
  `chain`, `mutex`, `array_list` and `logical` now pass; only the row
  programs that reduce them were run.
- **From unit 25b.** A law written `_` that no decider proves now shows
  LUS2002, where the default's refusal hid it.
- **From unit 11b.** In `check.sh`, cargo runs the test binaries one after
  another; the elaborator's and the modules' take about 155 s.
- **Needs.** Every unit of stage 2.
- **Size.** Unknown: it is what is left when everything else passes.

### Stage 3: fast checking with the cache

Unit 52 runs among the units that run alone (What may run side by
side). Units 54 and 55 come after 51, and the next stage after them.

These units close no row of the maps. `cache.md` is the user's ask, and
phases 31 and 32 hold what was measured. The design stays a hypothesis
each unit researches before it builds.

#### 52. Conversion as one run of the machine

- **Subject.** Phases 32, last items:
  - conversion is not a work list, so a value nested through a field
    that is not its last costs a frame of the thread per level;
  - a recursion opened one call at a time keeps each argument until the
    check ends. Halving 2 to the 4,000 holds more than a megabyte.

  Conversion answers equal, apart or blocked, goes on past a pair it
  cannot decide, makes a difference in one place (`Check::different`),
  and is the same comparison as the question of where two types differ
  (`blocked_beside`, `undecided.rs`, `Difference`). A pair found equal
  is an answer the region keeps with what it read (`answers.rs`). A work
  list keeps all of that; how is to be designed again on it. Today a
  walk that nests grows its own stack (`luminus_structures`,
  `GrowingStack`), bounded by `Limits::stack`. What a pair read needs
  no frame: a reading is a place in what the region notes
  (`ReadingStart`), and a pair read what was noted between its first
  turn and its answer. The frame "the answer of this pair goes to key
  k" takes the place of `first` in `compare_pairs`.
- **Rows.**
  - A value nested 100,000 deep through its first field, compared with
    itself.
  - The halving, in bounded memory.
- **Needs.** Nothing.
- **Size.** M, about 2,500 lines. No review measured it.

#### 54. The records of a block: what is left

- **Subject.** A record of a block, its key, its reads, the store and
  how a run takes one exist (`luminus_records`, `luminus_cache`,
  `luminus_cli` `records.rs`; `architecture.md`, What a run keeps). What
  is left:
  - a record of a block that did not stand, or said anything: its
    diagnostics with their places, and the terms they print as the
    elaborator wrote them. It is most of what records leave to
    elaborate: on a warm check of the base, 40 blocks of 67 and 874,895
    of 977,292 steps; before a commit, 8,259 blocks and 96.5 M of 229 M
    steps, since most programs of `tests/` are about an error. Before a
    commit records save 1.8 M steps of 230.9 M (4,876 blocks taken,
    45,663 elaborated, 31,600 records written, 123 MB), each tuning
    having its own key; in a closing run, 904 M of 3,437 M;
  - a record of a lemma that states a rule of computation
    (`rule_stands`): the order it found, kept or asked again on a hit.
    On a warm check of the base, 26 blocks and 92,700 steps;
  - a record of a module (`Below`, the text of its file) above the
    records of its blocks, and the names of blocks held once, not in
    full in each record;
  - the hashes of the base (`Naming`, `Hashes`) made once a process,
    frozen with the base, not once a run;
  - what the levels of a block read of another block
    (`Facts::read_rank`, `Facts::read`) as reads of its record;
  - whether every parting seen between a record and its elaboration had
    one of the two causes found (a shape a module not reached wrote
    first, and the paths of ranks in the bytes): one run of the tests in
    four parted before both were fixed, the first in a run before a
    commit naming nothing; the cost of noting reads in a run with
    records; the ninth value of a key that the meetings let go, 33,716
    of 249,373 writes in a closing run; the records-off tuning checking
    the rewrites too, since a record that holds where it should not
    shows only where a check holds it against an elaboration, and the
    one defect of this kind found showed in the meetings alone;
  - the levels a block reads of another block: if an answer of the
    search of ranks (a fact that closes a cycle) ever steered what the
    elaborator writes, the edges an imported block's body gives would
    be a read the record misses;
  - the store (`luminus_cache`): files of an older format
    (`store-<n>.sqlite` of another `n`) are never removed, since deleting
    one another run holds open is undefined
    (sqlite.org/howtocorrupt.html, 2.5); a read costs the depth of the
    B-tree, and one truly constant would need a hash table on the disk;
  - a queue of the blocks whose mentions are ready: a block waits on
    what it read, not on every block before it in its file. Today the
    modules wait on their imports (`check.rs`), and the blocks of a file
    go in its order.

  A hit after a rename is unit 55's row.
- **From unit 7.** The C symbol of an `external` is kept beside the
  frozen block (`Elaborated::symbols`), not in it, and a record reads it
  as an answer (`luminus_records`, `reads.rs`). Whether it moves into
  the block, which the backend reads, the unit decides.
- **From unit 2.** `FreezeError::TooLarge` is still LUS9002
  (`definition.rs`), but it is a limit of the block format (fields of
  24 bits), not a budget of the run, and no option raises it. Its code
  and wording wait on the text, which names only budgets (section 2).
- **Rows.** A warm run of an unchanged program reads records and
  elaborates nothing. A change of one line redoes its block and its
  readers.
- **Needs.** Nothing.
- **Size.** M, about 2,500 lines; the records of a failed block are
  most of it.

#### 55. Records of costly questions

- **Subject.** `cache.md`:
  - a question written with no names, keyed by a hash that ignores
    names;
  - a decided hole keyed by its goal, holding the facts its proof used;
  - the rule of cost, with counters per kind of question;
  - constants keyed by the structure of their closed term (phases 32).

  The store is `luminus_cache`: values under the BLAKE3 hash of a
  question, several to a key, each checked by its reader, let go by
  their worth (`worth.rs`). A record names a member of another block by
  the path of its names (`luminus_records`, `naming`), so a rename drops
  every record that read the member, and the interface in a user's key
  names the members its type mentions by name too.
- **From unit 6.** A `type` nothing binds that the kernel refuses is
  shown to it again by each module that writes it. Such a type is equal
  by its shape, so its verdict is a record keyed by that shape. A shape
  admitted is kept once by the kernel (`Kernel::admit_shape`) and named
  by the hash of its bytes (`shape_key_of`); one refused is not.
- **Rows.** A hole decided once serves a later hole with one hypothesis
  less. A renamed program redoes only its names.
- **Needs.** Unit 54.
- **Size.** L, about 3,500 lines. Weak: the design is still a hypothesis.

### Stage 4: code generation

`luminus_backend` is 24 lines. These units build it.
- How code is emitted is unit 56's decision, made by research. The
  choice is LLVM IR given to the system's tools, or an encoder of the
  compiler's own.
- The trusted list already names LLVM, for the re-reads of a spin loop.

#### 56. The slice of code

- **Subject.** From a checked program to a running one, for straight
  code:
  - erasure at each copy;
  - the copies of unit 10 lowered;
  - two copies that differ in a variable of the program are one;
  - two lambdas of one source lambda are one code;
  - `luminus build` and `run` with `--target`;
  - a runner of tests that run and print;
  - the backend's layout checked against the checker's (`s3 f6`).

  It also closes phases 27's last owed item: a field bound out of a
  value held `ghost` is known to be held so where code runs.
- **From unit 49.** The checker caps the alignment of a `Vector` at 16,
  where LLVM, rustc and Zig align a vector to its size, so the backend
  states the alignment on each load, store and field of one.
- **Rows.**
  - a7.17, a7.23.
  - a5.37, its build half.
  - A `main` that returns a status, run on both targets.
- **Needs.** Stages 1 and 2.
- **Size.** L+, about 4,000 lines. Weak: no precedent here.

#### 57. Control

- **Subject.** `compilation.md`, Control:
  - a `match` as a jump on the tag;
  - a statement that takes a value apart;
  - a call of a loop as a jump, with join points;
  - the order of a call that is no term.
- **Rows.** a7.25, with programs that run.
- **Needs.** Unit 56.
- **Size.** L, about 3,000 lines.

#### 58. Values and symbols

- **Subject.** `compilation.md`, Values and Symbols:
  - the value form of a `constant`;
  - a function value as a code address in the C convention;
  - the symbols of the program.
- **Rows.** a7.26, a7.27.
- **Needs.** Unit 57.
- **Size.** M, about 2,500 lines.

#### 59. The C boundary in code

- **Subject.**
  - The C calls.
  - The C prototype and the C types of declared types.
  - A function value as a C function pointer.
  - Variadic calls.
  - The linker.
  - The `external`s of a program as C symbols.
- **Rows.** a7.29 and a5.36, with programs that call `qsort` with a
  comparator, and `printf`.
- **Needs.** Unit 58.
- **Size.** L, about 3,000 lines.

#### 60. Instructions, the copies of traits, and the attributes of code

- **Subject.**
  - The backend's table of instructions, through which an operator
    stands as one instruction.
  - One copy per instance of a trait's function, with direct calls.
    `minimum` is one `min`.
  - What `inline(always)`, `inline(never)` and `rarely_called` do.
- **From unit 7.** Declarations under `std` are left out of the table of LUS6006 by
  the root they are under. The backend's table of instructions decides
  instead, by its own entry for the declaration.
- **From unit 21.** `and`, `or`, `xor`, the shifts and the float operations
  with no role are refused in an atomic region until this table states
  them as one instruction each.
- **From unit 10.** LUS6002 for a call that needs a size (`index`,
  `slice`, `allocate_array` at a type with no layout) needs this table to
  say which `Type` binder each lays out.
- **Rows.** a5.25, a1.13, each seen in the code `luminus build` makes.
- **Needs.** Unit 59.
- **Size.** M, about 2,500 lines.

#### 61. Atomics, threads and the stack

- **Subject.**
  - The atomics of `compilation.md`: the C11 order of each instruction,
    and the fences.
  - `spawn` and `join` over the target's threads.
  - `alloca`, declared with its role and lowered.
- **Rows.**
  - a7.28.
  - a5.46: `alloca` declared in `memory.lus`, and a program that uses
    it.
- **Library and model.** `alloca` in `memory.lus`, with
  its model row and lemma.
- **Needs.** Unit 60.
- **Size.** L, about 3,000 lines.

---

## What is shared

This is a map of who builds on what. It shows a session what exists, so
it does not write a second one beside it, and whom to tell when it
changes something others call. It gives no one the say over a file:
every part of the codebase is any unit's to change, at its cause, with
no leave asked. What a session owes is to say what it changed in
something others call (`scratchpad/foundation/units.md`). Paths are
under `compiler/crates/`. "Elab" is `luminus_elaborator/src/`, and
"kernel" is `luminus_kernel/src/rules/`.

The rules are the methods of one `Check`, over one type of value, and
an unknown is an open entry of its context. The elaborator holds the
check and its own state side by side (`Elaborator`). No function of the kernel
runs a closure of the driver: what brackets the driver's code is a mark
the kernel gives and only its close takes (`count.rs`, `Bracket`), a
step of a rule, or data, as the facts of a judgment are. The one code
the kernel calls is whoever finds the ranks of levels
(`luminus_cli/tests/structure.rs`, `HANDED_CODE`).

### The shared mechanisms

| Mechanism | Where | Built by | Used or extended by |
|---|---|---|---|
| The codes, one table | `luminus_diagnostics/src/code.rs` | the phases before the plan | every unit with a new code (below) |
| The table of attributes: names, places, arguments | elab `attributes.rs` | 1 and 1b (done) | 2 `budget`, 3 `polarity`, 17 `role`, 19 `depth`, 25 `instance` (also before an `external`), 29 `unfolds_only_when_closed`, 42 `log(binder = monoid)`, 38 `tag(W)` |
| `not_built` (LUS9004 with its section) | elab `expression.rs` | 2 (done) | every unit that builds a form removes its call |
| `Limits` and the budgets of the run | kernel `run.rs` | 2 | 24 (splits), 43 (measures) |
| `Context` (frames, `FunctionBody` hiding the loops around), `Unknowns` (trail; what only the elaborator knows of an unknown: its purpose, its place, what waits on it, whether it is dead, its refinement, its stage), `Logs` (absorb, truncate) | elab `context.rs`, `unknowns.rs`, `logs.rs` | 11 (done), 12 (`FunctionBody`) | 13, 15, 16, 18 (the attempt's mark), 40, 41 |
| A label's entry taking a part from anywhere in its statement; what a part hands out (`read_after`, with the written names its types mention) | elab `loops.rs` (`label`, `read_after`) | 12 (done) | 15, 41 |
| A value taking its type where nothing is asked: a block's value and a `break`'s | elab `statements.rs` (`takes_its_type`) | 12 (done) | 15, 41 |
| `Elaboration::bound_as`; `Check::holds_bound` (a `Result`, not for a binding in front) | elab `elaboration.rs`; kernel `holds.rs` | 12 (done) | 15, 41 |
| The table of shapes of a `type` nothing binds; `Elaborated::types` | elab `local.rs`, `elaboration.rs` (`shapes`), `names.rs` | 6 (done) | 6b, 55 (a verdict kept by shape) |
| The C prototype and what does not cross | kernel `crossing.rs` (`Prototype::refusals`), elab `crossing.rs` (symbols) | 7 (done) | 10 (at each copy), 54 (symbols in the block), 59, 60 |
| The walk of a type: decomposition, driver, memo, polarity | kernel `walk.rs` | 3 (done) | 4 (can be built), 9 (`HoldsChosen`), 19 and 20 (declared leaves), 39 (layout), 44 (`Obligations` of its thread) |
| The lowest level as a sort: `Form::Sort(Option<Class>, Option<Site>)`, no site being the lowest | `luminus_terms/src/form.rs` | 5 (done) | 21 (the content of an invariant), 44 |
| What a mark changes: `Check::marks_one`, `Check::mark_inside` | kernel | 5 (done) | 19, 20, 40 |
| `Obligation::Unchanged` and `Given::tracked_binder` (a tracked function holds its binders as the fields of a value held `tracked`) | kernel `count.rs` | 5 (done) | 21, 40, 41 |
| The oracle's `Mark` mutant: a mark written only where it changes how the value is held | kernel oracle tests | 5 (done) | every unit that changes a class |
| `needs_tag`, with its own memo | kernel `matching.rs` | 3 | 4, 38 |
| What can be built, a property of the walk (never, waits, yes; `Property::either`): `Check::built`, `Check::constructors_built`, `Check::constructor_built`, `Check::alone` | kernel `built.rs`, `matching.rs` (`alone`) | 4 (done) | 10, 16, 37, 39 |
| A value taken apart in front of its statement, any constructor | elab `front.rs` (`taken_apart`) | 4 (done) | 16, 26, 34 |
| The one reader of entries, by place; LUS2058, LUS2059 and their fixes | elab `call.rs` | 8 (done) | 16 (binders the search fills), 25 (instance binders), 40 (lambdas) |
| Bringing an older program in line with the rule of entries | `luminus check --fix` (`tests/CLAUDE.md`, Entries) | 8, 50 (done) | every unit that moves an audit program into `tests/` |
| A site read whole: `Read::of_site` gives `OfSite { path, mentioned }` | `luminus_terms`, kernel `level.rs` | 6b (done) | every reader of a site, the oracle's copy |
| The stack's limit bounds the stacks in use, reset with the budgets at each definition (`Check::within`) | `luminus_structures/src/stack.rs` | 6b (done) | 52 |
| The fields of a value by its constructor, read one way: `Check::fields_by_constructor`; a branch's field placed at its pattern (`Check::field_stands_at`) | kernel `typing.rs` | 37 (done) | 14, 36 (`cells.rs`, `places.rs`), 38 |
| A use of a refined local sent along its fields to the branch's field local | kernel `count.rs` (`used`, `through_refined`) | 37 (done) |
| Which fields of a record a write changes, one rule for the use whole and the mend | elab `pieces.rs` (`unwritten`) | 37 (done) | 38 | 19, 21, 40 |
| A constant as the root of a place (`places::Root::Constant`, `At::Constant`); every read takes its equation apart in one place (`places::known_read`); the field of a record in a cell (`cells::field`: `Field::Cell` or `Field::Content`) | elab `places.rs`, `cells.rs` | 14 (done) | 36, 38, 46, 47 |
| A `Frozen` at or above the address asked answers a request (`tokens::thawed`, through `addresses::relation`) | elab `tokens/frozen.rs` | 14 (done) | 16, 26, 33, 34 |
| `outer` typed as the record's address (`Known::Outer`, `Wrong::NotAFieldAddress`); `pack` and `unpack` known to the kernel (`Known::Packing`, its mention stated as `Stating::Packing`); the frame of `Unaligned(R)`; the value form `AddressAtOffset` | kernel `known.rs`, `cells.rs` | 14 (done) | 23, 47, 48 |
| What the checker computes and where: `Known::StaticAddress`, `Check::compiled_here`, `Check::computed_here`, the walk's `HoldsChosen`; a path the checker cannot decide is `StuckAt::Path`, read where a constant is computed (`stuck_at`); what is chosen at compile time is one rule, `Check::chooses_at_compile_time`, which the elaborator asks of a signature | kernel `known.rs`, `count.rs`, `walk.rs`, `constant.rs` | 9, 9b | 10, 40, 46 |
| `Place { root, steps }`: a field, an index or `.dereference`, each step decided by its kind and the type it reaches; three consumers (read, write, `.pointer`) | elab `places.rs` | 13 (done) | 14, 26 (forgetting at an index), 36, 37, 38, 46 (a static root), 47 (bytes) |
| Which binders get a cell: decided once for every kind (statement locals, pattern and branch fields, function and lambda parameters), from the scoped walk of `blocks.rs` and the binder's type | elab `blocks.rs`, `places.rs` | 13 (done) | 14, 36, 37, 38, 46 |
| The walk over an expression, split by subject | elab `expression.rs` (operands), `statements.rs`, `functions.rs`, `signatures.rs`, `tuples.rs`, `constructors.rs`, `casts.rs` | 13 (done) | every unit that adds a form |
| An array value keeps how it was written, so it writes back as an array | kernel `value.rs`, `writer/quote.rs` | 13 (done) | 34 |
| The registry of roles: `Role` (a closed enum with the name each role is written by), `Elaboration::role`, `role_in_work`, `Names::role_of`, `Roles` held by `Program`; the expected type of a role (17b) | elab `roles.rs`, `names.rs`, `definition.rs` (`state_role`) | 17 (done), 17b (done) |
| The expected type of a role: a line of `roles!`, `Variant = "name": "expected type"` (a type role with `{ n: "constructor type" }`), fitted at the attribute (`fits_expected`, LUS1015 with the expected type). A role is checked by each reader it has: the kernel's rule where it is a `Known`, its text where it has one | elab `roles.rs`, `definition.rs` (`state_role`) | 17b (done) | 31, 47, 48, and any unit that adds a role writes its line |
| The printer of core terms and `luminus dump core`; the `data` of a message and the test mark that reads it (`//~ ERROR LUS2001 expected="u32"`); `Refusal::Differs(Wrong, Differ)`, the two types a fit refused, and `Mismatched(part, expected)` for a part given back for a cast; `StuckAt::Call`; the test of one meaning per code | elab `printer.rs`, `luminus_diagnostics`, kernel `run.rs` | 22 (done) | every unit writes its messages through it |
| The driver of deciders: `Decider = fn(&mut Elaborator, &Goal) -> Elab<Answer>`, `Answer::{Proved(Proof), Fails(Failure), NotMine, Waits}`, the table by role (`TABLE`), `Goal::sub` for a part, `quietly` and `hole_quietly` for a search; a proof is a `ProofPart` (`Decided`, `Cast`) | elab `deciders.rs`; kernel `writer/proof.rs` | 18 (done) | 19, 20, 24, 27, 30, 32, 48 |
| The one role of a number's operation: `Known::Operation { operation, of }`, in place of `Computed`, `Interpreted`, `FractionFunction` and `FractionOrder`; `Known::View` for the number of a fixed integer and `bits_of` | `luminus_terms/src/form.rs`, kernel `known.rs` | 23 (done) | 28, 29 (the views), 30, 43 |
| The one reader of numbers, `Reading::Linear` or `Reading::Whole`; `arithmetic.rs` keeps only the layers of a number. The rules of numbers are in `numbers.rs`, those of lists and arrays in `cells.rs` | kernel `reading.rs`, `arithmetic.rs`, `numbers.rs`, `cells.rs` | 23 (done) | 28, 29, 30, 31, 32 |
| What a block states it read: the check reads or writes the mention itself (`Check::stated_mention`, `stated_read`); the members a rule asks of the library by a row are data the driver gives (`StatedRows`, `RowsByBlock`, `Check::rows_in_force`), and each row asked is told to it (`Check::take_rows_asked`); a frozen block's statements are given at admission (`Check::reading_stated`); `Stating::Packing` is unit 14's `packing` | kernel `known.rs`, `stated.rs`, `oracle/admit.rs`; elab `roles.rs`, `names.rs` | 23 (done) | 10 (the named member made optional for `layout` and `replicate`), 17b, 29, 31, 47, 54 (what a block depended on) |
| The engine over the count's log: one walk, an `Analysis` at fixed hooks (`uses.rs`, `closed.rs`, `runs.rs`, `region.rs`); a value kept between its runs (`Engine`), run by the elaborator over each finished statement of a sequence of the definition's own where no attempt is open and every unknown so far is solved (`Check::count_finished`), and by the kernel once per member. Every part carries the record of its walk (`Check::walked`, `Typed`); the rule that takes it places the record, and one neither taken nor given up is refused (`PartDropped`, `Misplaced`) | kernel `rules/replay.rs`, `count.rs`, `typed.rs` | 21 (done) | 12 (what may not end), 19 (LUS4028), 40 (captures), 44 |
| The atomic region: `Known::Opened`, `Known::Instruction`; `Check::called` with `(runs_action, runs)` and the instruction; `walk::Holds(Sought)`; `Check::jumps_to`; `Paths::never_returns` | kernel | 21 (done) | 19, 40, 44, 60 |
| A proof as parts, written once (`deciders::proved`, `Goal::part`, `ProofStep.names`); proof by cases, a stage after any decider that fails, with the bounds of each atom before the product (`cases.rs`); a disjunction (`disjunction.rs`); `Check::constructors_split`; `decide(P)` (`decide.rs`, `decision_value`) | elab `deciders.rs`, `cases.rs`, `disjunction.rs`, `decide.rs`; kernel | 24 (done) | 25, 27, 28, 30, 31, 32 |
| Where a part meets its expected type, one place (`expression::checked`); any value read as a function applied to its arguments (`Check::application`), with a path of `Step`s (`Unfold`, `Function`, `Argument`) for `at_path` and `replaced`; a decided equation decided once, apart, and written back where the cast reads it; an equation goal stated in one place, only where both sides are of the type (`casts::equation_goal`, with the kernel's `Check::converts_levels_aside`) | elab `expression.rs`, `casts.rs`; kernel | 27 (done) | every form; 28, 30, 38 |
| One budget for a goal and every goal asked under it (`Searching`), spent by the questions of cases and every arithmetic search; `luminus_decide::decide(problem, &mut budget)`, measured in word operations (`Limits::operations`, `Integer::words`, `Rational::words`); a failure that reads an unsolved unknown waits and is not split | elab `elaboration.rs`; `luminus_decide`; kernel `run.rs` | 24 (done) | 28, 30, 31, 32, 43 |
| What a run reports: an error of a file reached only through a root is reported where a definition of the paths that failed rests on it (a mention, a role a form reads, a lemma whose rule is on a head it mentions), once, at its place, with a note (`errors.md`, What a run reports) | `luminus_cli/src/check.rs` (`reached_failures`) | 51a (done) | 25 (a hole rests on the failed instances it searched), 51 |
| `Head`: a declared former, or a value that does not reduce (a variable, a chain of fields and calls such as `A.Owned`), in `Asked`, `unify::Token` and `addresses::Root::Head`; `candidates` and `at_class` take `asked.key()`; `role_head(check, Role)`; the open arguments of a request matched as one pattern (`request.rs`, `matching`); the kernel's `given_last` and `fill` (a key binder is not given last) | elab `tokens/`, `unify.rs`, `addresses.rs`; kernel | 16b (done) | 26, 33, 34, 35, 47 |
| An operator, `decide(P)` and the printer read the field of the instance they find; an instance counts from its statement on, or from its declaration where declared ahead; `Order` holds the ghost decisions (`decide_less`, `decide_less_or_equal`, `decide_equal`), `DecidableOrder` and `DecidableEquality` the ones that run | elab `operators.rs`, `printer.rs`; `library/orders.lus` | 25 (done) | 26, 29 |
| A judgment's leaf at a ghost or tracked declared former is an instance: `Check::instance_premises(judgment, node)` in `known.rs`, called from `judgment.rs` `declared`; `Judgment::of_declared` says which judgment decides there; `Known::Instance` checked strictly (the former's binders in order, then the premises); `Known::Former { table, memory }`; `Declaration::External` has `depth: Option<u8>`; `Splits` reads instances of `Splits` until 26 swaps in `Fractional` | kernel `known.rs`, `judgment.rs` | 19 | 20, 26 |
| A view: `Known::View` is the trait and `Known::ViewOf` its instance (five lemmas over any view; `view_of_fixed_integer`); `row_of_view` for `Equal` at a declared former with a view; `Known::NumberOf` is the number of a literal; `views.rs` (`view_of`, `range_of`, `through_goal`, `lemma`); `Check::relation` → `Related` for any type; `#[unfolds_only_when_closed]`: the machine opens such a call only on arguments closed as they stand, and `constructor_written` opens a held call where a constructor is asked; a call the elaborator writes resolves its entry names against the role's expected text (`fits_expected` compares no binder names); the search first checks whether the equalities in force have a whole-number solution (`Bounded::fixed`) | elab `views.rs`; kernel `reading.rs`, `known.rs`; `luminus_decide` | 29 | 28, 30, 43 |
| The judgments `NoSize`, `Plain`, `NoMask` on the walk: `Known::Judged(Judgment)` names a judgment's former (a definition for `NoSize` and `Plain`); `Check::goal_head` (`shape.rs`) is the one reader of a goal's head, which `judgment_goal`, the deciders' driver, `decide`, the table of instances and the arithmetic's reading call; `Judgment::at_declared(class) -> AtDeclared::{Holds, Fails, Arguments, Instance(J)}`; an instance's binders are of the former's types, and a premise may be a proposition (`Premise::Fact`), asked of the facts as `FactAsked::Premise` (one reader, `Check::facts_answering`) and decided by the elaborator as a part of the goal (`Goal::named_part`); `Check::mentions_of_its_thread(type)` and `stored_of_its_thread(formers)` (LUS4025, `Wrong::OfItsThreadStored`); `Property::constructors_read`; `Reading::named(&Certificate)`, the hypotheses a certificate names, which the kernel requires to be all of them | kernel `judgment.rs`, `known.rs`, `walk.rs`, `reading.rs`, `decided.rs`; elab `judgment.rs`, `operators.rs`, `unify.rs` (`head_of`); `luminus_terms` | 20 | 26, 44 (`Obligations` gets no `NoMask` instance) |
| A condition a decider neither proved nor refuted (`deciders::Split::Condition(goal)`); `Failure::Refuted` with one list of splits; `split_decision(check, goal, when, base, proposition)`; a status per head for the order by which rules end | elab `deciders.rs`, `cases.rs`; kernel `computation.rs` | 31 (done) | 32, 33, 34, 47 |
| A block walked once, each alternative of a term walked in its place and rolled back (`Kernel::admit_trying`); `Check::checkpoint` and `rollback` with `Checkpoint<'s, U>`, each structure of the check naming every field a try restores (the facts of levels and the sites among them), and the elaborator's `Attempt<'s>` on the same mechanism (the checkpoint, the marks of `Unknowns` and `Logs`, where the writer stood); the oracle's tries given as data when the check is made, tried where the driver first walks a term (`rules/tries.rs`, `try_alternatives`); `Read::tag` with `Tag` public; `TermBuilder::freeze_keeping` | kernel; `luminus_terms`; elab `elaboration.rs` | 11b (done) | every unit that tries and gives up |
| `luminus_structures::Map` and `Set`, ordered by insertion, in place of the standard ones, which clippy refuses | `luminus_structures` | 11b (done) | every unit |
| A default is the equation of its binder with the default, stated at the end of the statement as a comparison that waits on what it reads; a `decided` term is closed: its goal is a function type over the locals it reads and its hypotheses, each at the type the reading read it at, applied at its site (`Form::Decided { goal, locals, certificate }`, `TermBuilder::decided`, `Check::decided` and `decided_reads`, `DecidedPart`, `closed_decided`), checked by the kernel; `Decides::Field` and `Callee::Field` where a field of an instance calls no member of its own | elab `unify.rs`; kernel; `luminus_terms` | 25b (done) | 26, 28, 30 |
| One maker of each "no": `Conversion::Apart(_)` only by `Check::different()` or `different_since(since)`, which give `Blocked` where the reading met an unsolved unknown (`undecided.rs`); `Failure::refuted(..)` the only maker of a decider's failure, turned into a wait by the driver where its reading met an unknown; `Quietly::NoAnswer` and `Quietly::Blocked(Unknown)`; one list of stages in `unify.rs` (`Waits::Stages`) | kernel `convert.rs`; elab `deciders.rs`, `unify.rs` | 62 | every unit after it |
| `NoSize`, `Plain` and `NoMask` are judgments of the walk decided as `Objective` is; `Check::goal_head`; one reader of the facts a walk asks, for a decided term and a capture; `rep` reads `Unaligned`; an instance's premise may be a plain proposition; an instance that narrows its former's binders is refused (LUS1015); a `type` field holding something of its thread is LUS4025, and a token of the program's own stored in a field states a `NoMask` instance; `Allocator.State` is `tracked Type`; `Reading::named`, `FactAsked::Premise` | kernel `walk.rs`, `judgment.rs`, `decided.rs` | 20 | 26 (narrowed instances), 44, 64 |
| A goal by the rule of a call: `Check::applied(callee, values)` fits each argument to its binder (`Wrong::Unfitted`, a compiler fault with both types; an open unknown waits); `Check::type_of_value`; a goal is an `Expected` (`Check::as_type`), taken by `deciders::Goal` and the driver; `member_at`, `member_applied`, `applied_to`, `value_applied`, `equal`, `tuple_value` and the raw `give` crate-private; `hole_of(Value)` gone | kernel `writer/`; elab `deciders.rs` | 63 | 26, 32, 33, 48 build goals with `applied` and hand on an `Expected` |
| A literal its type does not show fitting is `convert(x = n).to`, its two holes decided by the driver, LUS2015 at the literal (`Role::Convert`, `Logs::literal_fits`); a float at a keyed precision is `float_literal(p, single, double)` (`Role::FloatLiteral`); one meet for operands and for arguments at one open binder (`operators::number_meet`); `Head::Unopened` in place of `Head::Move`; the kernel's array takes any count where its item is repeated | elab `literals.rs`, `operators.rs`, `logs.rs`; kernel | 30 | none |
| The table of instances: each module's `Names` holds them by (trait, former), filled as blocks are admitted. `Elaboration::instance(slot) -> InTable::{Declared(block or none, member), RestsOn(name, Failure), Absent}`, with `operators::slot_of(type)` and `operators::applied(target, at)`; every place that decides a hole asks the table first. Kernel: the instance's member states `Known::Instance { judgment, former }`, checked at admission; `Check::instance_at(judgment, former_block, former_member) -> Option<Value>`; the mention keyed by `Stating::Instance(judgment)`. `Judgment` is in `luminus_terms`: a unit that adds a judgment adds its variant there. | elab `names.rs`, `operators.rs`; kernel `run.rs`, `known.rs`; `luminus_terms` | 25 (done) | 19, 20, 26 (instances of judgments), 34, 47 |
| The leaf of a judgment at a declared former of class `ghost` or `tracked`: the instance the table holds, its premises walked (`Check::instance_premises(judgment, node)`, called from `judgment.rs` `declared`; `Judgment::of_declared(class)` says which judgment's instance decides); `Known::Instance` checked to be the former's binders in order, each given to it as itself, then premises each a judgment at a type; the row `Stating::Instance` is answered from the table the driver gives (`StatedRows`). `#[depth(binder)]` on `Declaration::External` (`depth`), read by `Check::depth_binder` | kernel `known.rs`, `judgment.rs`, `stated.rs`, `oracle/admit.rs`; elab `roles.rs`; `luminus_terms` | 19 (done) | 20, 26 (`Splits` reads instances of `Splits` until 26 reads `Fractional`), 29 |
| What a lambda captures: the count's stack of open lambdas (`Count::lambdas`, pushed by `function_begins` for a function that is no join point), the type positions (`Check::enter_type`), `Check::captured` at the rule of a variable, judged in `settle` (`replay/captured.rs`, LUS4028) | kernel `count.rs`, `replay/captured.rs` | 19 (done) | 40 (the environment of a lambda) |
| Moves of a token as calls through the instance of a trait of `memory.lus` at its former (`Fractional`, `Forgettable`, `Freezable`): `split`, `joined`, `forgotten`, `thawed`, each through `moved_through(check, node, &Instance, field, operands, count)`, the instance found by `instance_of` (the table, or a field of the key a spine projects from); `Splits` is the instance of `Fractional` (`Known::Fractional`, `is_instance`); the roles `tokens/` names are listed (`TOKEN_ROLES`) | elab `tokens/moves.rs`, `tokens/frozen.rs`; kernel `known.rs`, `cells.rs` (`part_position`), `convert.rs` (`family_head`) | 26 (done) | 26b, 26c, 33, 34, 35, 47 |
| The one meeting of a part with its type expected, which casts where the two are one function at arguments proved equal: `expression::checked` (`fit_or_cast` is gone); a value read as a function at its arguments, `Check::application`, and a path through applications, `Step` (`Unfold`, `Function`, `Argument`) for `Check::at_path` and `Check::replaced` | elab `expression.rs`, `casts.rs`; kernel `shape.rs` | 27 (done) | every unit that adds a form (`checked`), 16 (`cast_where_equal`, `replaced`) |
| The two procedures as one reasoner: the closure and the arithmetic exchange equalities until nothing is new (`equality.rs`, `exchanged`), a call of an operation of a number kept as one number (`Check::is_number_operation`), a call meeting a constructor computed (`reduced`); the splits a decider names for cases, an inverted variable first and two undecided numbers last (`deciders::Split`, `cases::inverse`, `split_decision`); a failure out of an attempt given up drops what it read (`deciders::given_up`) | elab `equality.rs`, `deciders.rs`, `cases.rs`; kernel `reading.rs` | 28 | 29 (a view's number is a node), 30, 31, 32 |
| Unification of a `match` on an unknown met by a constructor (`unify.rs`, `inverted`), and of an unknown applied to distinct variables (`spine`, kernel `solve_to_spine`, `quote_over_spine`); an equation goal stated in one place at a place (`casts::equation_goal(check, at, ..)`); equations in scope by their sides (`unify::equations_of_sides`) | elab `unify.rs`, `casts.rs`; kernel `writer/` | 28 | 16b (open arguments), 30, 40 |
| The search: a request read (`request.rs`, `read`, `Asked { types }`), each fixed argument by conversion then decided equality (`same_argument`, `answering`), facts (`facts.rs`), the requests of a call planned before any move: one candidate first, fixed parts, shares (`mod.rs`, `search_call`, `shared`), a fixed part's rest `part_rest` of `memory.lus`, a token cast in front (`address.rs`, `cast_in_front`); what a path used is the search's own account, an index of the kernel's log (`tokens/index.rs`), which the count of the finished statement judges, and a token left out is given last (`given_last`, `answer_last`) | elab `tokens/`; kernel `writer/search.rs`, `writer/logged.rs` | 16 (done), then 16b | 26, 33, 34, 35, 40, 41, 47 |
| Meetings: anti-unification at the ends of a block and a `match`, the read back over a variable; the destination of a block by its node (`loops::hand_on`, `ends_at`); a level of the writer (`loops::WriterLevel`) | elab `meetings.rs`, `paths.rs`, `loops.rs` | 15 (done) | 41 (a loop's head), 42 (logs) |
| A part decided unless a loop carries it (`meetings::decided_unless_carried`); a branch no value reaches gives its result by refutation | elab `meetings.rs` | 15 (done) | 41, 42 |
| `Check::inferable_term`, `Check::motive_matters`; the count's records, each placed where its part is taken (`Event::Part`) | kernel | 15 (done) | 19, 21, 40, 41 |
| Conditional rules in a tree of their own per head (`Head::conditional`, which conversion, the critical pairs and `Kernel::admit` never read); `Check::conditional_matches(value) -> Vec<Matched { rule, values }>`; the one matcher, called by the arithmetic and the closure; the status per head for the order by which rules end (`Rules::ordered`, `Rules::statuses`; LUS2051 where two rules disagree) | kernel `computation.rs`, `rules_in_force.rs`; elab `conditional.rs` | 31 (done) | 32, 33, 34, 47, 48 |
| Rules of a goal: a lemma to `Gives(G)` is a rule of the head of `G` (`Known::Gives`, `Rule::of_a_goal`), asked by the driver where the head's decider does not prove a goal, its conditions parts (`conditional::by_rules`); a judgment a walk reads is stated by an instance and refused as a rule (LUS2051, `OfJudgment`). A part asked by a decider that builds a value, named by a local (`Goal::named_part`); a part of function type under its binders (`ProofPart::Sequence`, `PartBinder` with its mark). `FilledCells` is a goal form. A value in hand read over a value (`Check::in_hand_value`). The one type a `match` takes its scrutinee at, an array as the list of its cells (`Check::matched_type`; the `Known::Former` of `Array` states `List` and `Content`) | kernel `rules_in_force.rs`, `writer/proof.rs`, `count.rs`, `convert.rs`; elab `deciders.rs`, `conditional.rs`, `contents.rs` | 32 | 20, 38, 48, 63 |
| Steps of an address: relation, cut, mend | elab `addresses.rs` (`Step`) | 33 | 34, 35, 38, 47 |
| The one decoder of a layout node: `LayoutNode<V>`, `ScalarKind<V>`, `Check::layout_node`, `scalar_kind`, `layout_value`, read by `layout.rs`, `rep.rs`, `valid.rs` and `known.rs` | kernel `rules/layout_node.rs` | 39 (done) | 36, 48, 56 |
| A fact read off a hypothesis, `Check::read_fact` (its relation by `Check::relation`, unit 29); `Walking::chosen`, the field variables `each_field` binds, so a type that waits only on fields before it can be built (rule 5) | kernel `reading.rs`, `walk.rs` | 39 (done) | 30, 36, 38, 48 |
| The walk of copies: every definition that runs is a root; a copy is recorded where the replay meets a call whose key and `Type` arguments are known, and walked once when the block ends; a failure in a copy is reported at the call that chose its values. LUS6004 by the graph of ECMA-335 II.9.2 | kernel `rules/copies.rs` | 10 (done) | 39, 43, 56 (lowers them) |
| Measures: lists, then an inferred measure, the turn that waits | elab `termination.rs`, `measure.rs` | 43 | 44, 45 |
| The runner's marks, `FixRound`, `tests/meetings/waits.txt` | `luminus_cli/tests/programs.rs` | the phases before the plan | every unit |
| The record of a block: its key, its reads, taken where they hold, and verified against an elaboration with the switch of records off; the store, values under the hash of a question, let go by their worth | `luminus_records`, `luminus_cache`, `luminus_cli` (`records.rs`) | the round on the kernel's shape | 54, 55, 56 |
| A rule of typing as a value its driver advances: each step asks a part, or answers that it waits with the pairs conversion left blocked, and the last answers the whole typed; a rule calls nothing of its driver and writes its own node through the work of its check (`Writer` or `Frozen`) | kernel `call.rs` (its top says the pattern), `binders.rs`, `parts.rs`, `matching.rs`, `typing.rs`, `join.rs`, `typed.rs`, `oracle/admit.rs` | the round on the kernel's shape | every unit that adds a form or a rule |
| Conversion answers equal, apart or blocked (`Conversion`, `undecided.rs`); a question the elaborator asks answers what it left blocked beside its answer (`Fitted`), and the elaborator solves from the pairs in one place (`unify.rs`, `undecided`); where two types differ is the same comparison (`Check::blocked_beside`) | kernel `convert.rs`, `undecided.rs`; elab `unify.rs` | the round on the kernel's shape | every unit; 52 |
| An unknown is an open entry of the kernel's table: its type, its scope, its value given once by one function, which checks it (`Check::give_entry`); freezing refuses an entry open (`Check::freeze`); the writer is the check's work and leaves it only frozen; a statement reserved in front binds its name before its part is walked (`Check::reserve`, `settle_reserved`) | kernel `entries.rs`, `check.rs`, `writer/writes.rs` | the round on the kernel's shape | 26, 40, 41 |
| An answer the region keeps says what it read (a refinement, an unknown not solved, where in the block in work the rules stand), and a change drops the answers that read it and no others; a term in an environment has one value | kernel `answers.rs`, `value.rs` | the round on the kernel's shape | 52, 55 |
| Where the rules stand and what is in force are data the driver gives: the position on the clock of the block in work (`Check::stand_at`), the rules in force (`InForce`, `Check::rules_in_force`), the rows of the library (`Check::rows_in_force`); what a rule tells is kept on the check where the driver reads it: the reads of other blocks, through one door (`Check::keep_reads`, `take_reads`), the leans (`Check::lean`), the sites made (`take_sites`), at a place the driver gives (`Spot`) | kernel `check.rs`, `evaluate.rs`, `rules_in_force.rs`, `stated.rs`, `count.rs` | the round on the kernel's shape | 44, 54 |

### The codes

All codes are in one table, `luminus_diagnostics/src/code.rs`. Its rows
are in the order of their numbers, by family (1xxx, 2xxx, ...). A unit
adds a new code as the last row of its family, with the next number of
that family. Then a collision shows by itself:
- two branches that each add one insert after the same row, and they
  conflict at the rebase;
- the second branch takes the next number;
- if two rows ever take one number, `Code` is an enum whose discriminant
  is the number, so the build fails (E0081).

The text can still collide: two units can each write "LUS2058" in
`language/` for two different errors, as happened. A test in
`luminus_diagnostics/tests/diagnostics.rs` holds each code to one
meaning. Every `LUSnnnn` the text writes stands in a section its row of
`code.rs` names, and a number the table lacks fails. Unit 22 adds this
test, since it already works on the messages and what each code shows.

### What each unit not yet started stands on and meets

"Stands on" is what exists that it can use instead of writing again. "Meets" is the units
that change the same mechanism or the same large file:
- elab: `equality.rs`, `rows.rs`, `loops.rs`,
  `definition.rs`, `tokens/`, `unify.rs`;
- kernel: `typing.rs`, `count.rs`, `convert.rs`, `layout.rs`.

| Unit | Stands on | Meets |
|---|---|---|
| 22 printer | codes; `data` of a report | every unit, lightly, at its messages; 17 (the rename) |
| 4 rule 5 | the walk (3), `needs_tag` (3) | 3 (`walk.rs`); 37, 38 (`rows.rs`); 39 (`layout.rs`) |
| 5 marks, lowest | the walk (3) | 3; 2 (`convert.rs`) |
| 6b two faults | the table of shapes (6) | 17 (`definition.rs`) |
| 9 constants | `not_built` (2) | 30 (`literals.rs`) |
| 10 copies | constants (9), the C prototype (7), `Check::alone` (4) | 39 (`layout.rs`) |
| 12 loops | `Context`, `Logs` (11), places (13) | 13, 15, 41 (`loops.rs`); 21 (`count.rs`) |
| 14 rest of paths | places (13) | 36, 38, 46 (`places.rs`); 37 (the fields of a value by its constructor, in `cells.rs`, `places.rs`) |
| 15 meetings | `Context` (11) | 12, 41 (`loops.rs`); 42 (`meetings.rs`) |
| 16 the search | `Unknowns` (11), entries (8) | 8, 18 (`unify.rs`); 16b, 26, 33 (`tokens/`) |
| 16b any head | the search (16) | 26, 33, 34 (`tokens/`) |
| 17b roles' types | roles (17) | 31, 47, 48 (the lemmas that become rules or instances) |
| 18 deciders | roles (17), entries (8) | 8, 16, 28, 30 (`unify.rs`); 27, 28 (`equality.rs`) |
| 19 judgments I | the walk (3), roles, deciders (18), the engine (21), what a mark changes (5), `Check::instance_at` (25) | 20 (`walk.rs`, `definition.rs`); 37, 40 (`count.rs`) |
| 20 judgments II | as 19, `Check::instance_at` (25) | 19, 44 |
| 21 atomic regions | roles (17), the lowest sort (5) | 12, 19, 37, 40 (`count.rs`) |
| 23 numbers | roles (17) | 3, 33 (`form.rs`); 17 (`state_known`); `typing.rs` |
| 24 cases | deciders (18) | 30, 31 |
| 25 instances | the attribute table (1), roles, numbers (23) | 26 (`operators.rs`) |
| 26b one value | the moves (26), the judgments (20) | 33 (`tokens/`, the mend) |
| 26c a request waits | the moves (26), the index of the search (16b) | 33, 34 (`tokens/`) |
| 27 casts | deciders (18) | 28 (`equality.rs`); `casts.rs` |
| 28 shared equalities | deciders, numbers (23) | 27 (`equality.rs`); 18, 30 (`unify.rs`) |
| 29 views | numbers (23), the attribute table | 5, 52 (`convert.rs`) |
| 30 literals at keys | numbers, cases (24) | 28 (`unify.rs`); 9 (`literals.rs`) |
| 31 rules with conditions | roles, cases (24) | 32 (`contents.rs`) |
| 32 `Full`, `Filled` | rules (31), deciders | 31, 48 |
| 33 steps of an address | moves (26), rules (31) | 26, 34 (`tokens/`, `addresses.rs`); 23 (`form.rs`) |
| 34 arrays | steps (33), instances (25) | 35, 47 (`tokens/`) |
| 35 facts | arrays (34) | 34, 47 |
| 36 some-types | places (13), steps (33), the layout decoder (39) | 14, 38 (`places.rs`); 37 (the fields of a value by its constructor) |
| 37 records by branch | places (13), rule 5 (4): `Check::built` | 4, 38 (`rows.rs`) |
| 38 a variant in a cell | places, steps, `needs_tag`, `Full` (32), the fields of a value by its constructor and the cut of an index record (37) | 36, 37 (`rows.rs`, `places.rs`) |
| 39 niches | the walk (3), copies (10), `Check::constructors_built` (4) | 4, 10, 36 (`layout.rs`) |
| 40 functions and lambdas | entries (8), the search (16b), judgments (19), the engine over each finished statement (21 and the round), `Given::tracked_binder` (5) | `functions.rs`; 19, 21, 37 (`count.rs`) |
| 41 loops carry types | meetings (15), the search, `Logs` (11), open entries (`entries.rs`), join points as rules (`join.rs`, 41b) | 12, 15 (`loops.rs`); 42 |
| 42 logs and the trace | meetings (15), the attribute table | 41 |
| 43 measures | views (29), `Limits` (2) | 44, 45 (`termination.rs`) |
| 44 waits I | the walk's property (20), measures (43), lambdas (40) | 43, 45 |
| 45 waits II | logs (42), waits I (44) | 44 |
| 46 static memory | places (13), roles (17) | 14 (`places.rs`) |
| 47 bytes | moves (26), steps (33), rules (31) | 34, 35 (`tokens/`); 48 |
| 48 the rest of `Valid` | the layout decoder (39), `Full` (32), bytes (47) | 47 |
| 65 a `match` on a known name | the rows (`rows.rs`), the meetings of ends (`meetings.rs`), `occurs_as` | none |
| 51 the library as root | everything | everything |
| 52 conversion | conversion with three answers (`undecided.rs`), the answers the region keeps (`answers.rs`), `GrowingStack` | 2 (`compare_equalities`), 5, 29 (`convert.rs`) |
| 54, 55 the cache | the records and the store (`luminus_records`, `luminus_cache`), the copies (10), the table of shapes (6), `Kernel::admit_shape` | each other |
| 56 to 61 code | copies (10), the layout decoder (39), the C prototype (7), instances (25) | each the next |

### What may run side by side

Up to three units run at once, never two of one lane (`units.md`), so
at most one of each. Within a lane a unit starts when the one before it
has landed and its needs, named in brackets, have landed. Done, and so
out of the lanes: units with no section left.

1. **Tokens and memory:** 33, then 26b, 26c, 26d [40], 34 [33], 35 [34],
   36 [33], 38 [33], 47 [33] and 48 [47], one at a time.
2. **Functions, loops and waits:** 40 → 41b → 41 → 42 → 44 [40] →
   45 [42, 44] → 46 [45].
3. **Alone:** 65 and 52, one at a time.

Then 51 alone, and the language is whole. Then 54 and 55, and the code
(56 to 61) in sequence.

These share a large file, so one after another saves rebases:
- 16 and 18, both in `unify.rs`. 18 started first, so 16 waits for it.
- 16, 16b, 26b, 26c, 33, 34, 35 and 47, all in `tokens/`.

This is the order units are launched in, not a limit on what a session
may touch.

### Where to start the research, by unit

`units.md` asks each plan to show, for each mechanism it adds, what
established projects or papers do, what was weighed, and the cost. Most
units start from the sources that `decisions.md` and the reviews (`s1`
to `s3`) cite beside their mechanism. Below is a place to start for each
unit not yet done. These are starting points, not answers.

| Unit | Where to look |
|---|---|
| 9b | Zig's `comptime`: which branches compile-time evaluation may take. Rust's const evaluation (the Miri engine). |
| 10 | rustc's monomorphization collector (`rustc_monomorphize::collector`). Zig's analysis per instance. |
| 15 | Anti-unification (Plotkin 1970, Reynolds 1970), as `meetings.rs` cites. |
| 16, 16b | VeriFast's matching of heap chunks and its auto-open. Viper and Silicon's heap chunks. Iris Proof Mode's framing. |
| 17b | Agda's `BUILTIN`, checked against an expected type. Lean's builtin attributes. |
| 18 | Lean's discrimination trees for dispatch by head. Agda's postponed problems, blocked on a meta (`s2 f3`). |
| 19, 20 | rustc's `structural_traits.rs` and its search graph, coinductive for auto traits (`s1 f1`). |
| 21 | `rustc_mir_dataflow`: one engine, an analysis each (`s1 f6`). |
| 23 | Rocq's `Register` and `Primitive`. The linear forms of `lia` (`s1 f3`). |
| 24 | Lean's `omega`, which refutes a negated disjunction whole. The `cases` and `split` tactics. |
| 25 | Rust's orphan rule and coherence. Lean's instance resolution by head. |
| 26b | Iris's `Timeless` and agreement (`CombineSepGives`): one value is no part of `Fractional` there. |
| 26c | Lean's postponed instance problems (`Elab/SyntheticMVars.lean`). |
| 27 | Lean's `▸` and Agda's `subst`. Observational type theory (Pujet and Tabareau), which the kernel follows. |
| 28 | Nelson–Oppen combination, as in Z3. Agda's injectivity analysis. |
| 29 | Rocq's `zify`: `InjTyp`, an injection with its range. |
| 30 | Rust's const generics with where-clauses, checked at the definition. |
| 31, 32 | Lean's `simp` with conditional lemmas and a discharger. Isabelle's simplifier. Dafny's sequence axioms (`s3 f4`). |
| 33, 34, 35 | VeriFast's array slices and auto-lemmas over offsets. Viper's quantified permissions (`s3 f2`). |
| 36 | Rust's unsized types and fat pointers. Σ-types and existential packages (Agda; Cyclone's existential types). |
| 38 | rustc MIR's `Downcast` projection and `SetDiscriminant`. RefinedC on tagged unions. |
| 39 | rustc's layout of niches (`rustc_abi`, `Scalar` valid ranges). |
| 40 | Closure conversion with an explicit environment. Rust's closure capture analysis and `FnOnce`. |
| 41 | Liquid Types (Rondon, Kawaguchi and Jhala, PLDI 2008). Kildall's dataflow (`s3 f5`). |
| 42 | Anti-unification modulo associativity and unit (Cerna and Kutsia 2020). |
| 43 | Lean's `GuessLex`. Size-change termination (Lee, Jones and Ben-Amram). |
| 44, 45 | Reinhard and Jacobs, *Ghost Signals* (CAV 2021). Jacobs, ISoLA 2020. `model/theories/waits/`. |
| 46 | The global universe-constraint graphs of Rocq and Lean, checked by lookup. |
| 47, 48 | CompCert's memory model (Leroy and Blazy). The validity invariants of RustBelt and Miri. RefinedC. |
| 65 | Agda's and Lean's elaboration of a `match` on a term that is no variable: the term generalized in the goal (`generalizing`), and Coq's `match ... as ... return`. |
| 52 | Grégoire and Leroy, *A compiled implementation of strong reduction* (ICFP 2002). The Krivine machine. Lean 4's kernel `whnf`. |
| 54, 55 | salsa and rustc's red-green. *Build systems à la carte* (Mokhov, Mitchell and Peyton Jones). Hashing modulo alpha (Maziarz et al., PLDI 2021); `cache.md`. |
| 56 to 61 | Cranelift and `rustc_codegen_llvm`. The LLVM LangRef. The System V AMD64 and AAPCS64 calling conventions. The mapping of C11 atomics to hardware (Batty et al.). |

## 2. Rows that fit no unit, or that need a word

Every row of the maps is placed. Four groups need a word.

- **Rows with no program a test can read.** There are fourteen rows of a
  message:
  - a1.5, a1.31, a1.32, a1.33;
  - a3.45;
  - a5.11;
  - a6.8, a6.19, a6.34, a6.36, a6.38;
  - a7.32, a7.33, a7.34.

  `tests/CLAUDE.md` says tests read no message, so none can stand in
  `tests/` as the brief asks. Unit 22 gives the runner a mark on a field
  of a report's `data`. That is the one mechanism that makes them
  testable, and `errors.md` already says what each error shows as data.
  a1.5 is a test of `luminus_syntax` instead.
- **Rows whose program is a declaration of the library.** About forty,
  among them:
  - a2.9, a2.19, a2.22, a2.26;
  - a3.1, a3.9, a3.28, a3.33 to a3.35, a3.52, a3.55;
  - a4.27, a4.28, a4.40, a4.41;
  - a5.12 to a5.16, a5.18, a5.20, a5.29, a5.32 to a5.34, a5.45;
  - a6.5, a6.9, a6.20, a6.21, a6.28, a6.29, a6.35;
  - a7.11, a7.13.

  The unit that closes each one writes a program that reads the
  declaration. Section 1 names it where the map did not.
- **Rows of code generation.** a1.13, a5.25, a5.36, a7.17, a7.23 and
  a7.25 to a7.29. Their programs are tests that run, which exist only
  once unit 56 builds a runner of them.
- **a7.40.** Its program, `a7/m2/variadic.lus`, is built by unit 7. So
  unit 2 marks LUS9004 on a probe of a form still unbuilt, and that
  probe moves as forms are built. The last form built retires it. After
  that, LUS9004 has no program, which is right: nothing is left unbuilt.

**Items that no map names but that are owed.** Each is placed:
- **From the reviews:**
  - `s3`'s two defects: units 13 and 16;
  - `s1 f5`: unit 20;
  - `s1 f7`: unit 33;
  - `s2 f5`: unit 13;
  - `s2 f7`: unit 11;
  - `s3 f6`: unit 39;
  - `s3 f9`: unit 41.
- **From phases.md:**
  - 24d's items: units 33 to 35;
  - 24e: unit 38;
  - 24f: units 47 and 48;
  - 24g: units 15 and 41;
  - 25: units 3, 4, 42, 46 and 50;
  - 27: units 9, 10 and 56;
  - 31 and 32: units 46 and 52 to 55;
  - 33: units 22 and 50;
  - block 8: unit 51.
- **From #965, the library as the root**
  (`scratchpad/foundation/audit/library/findings.md`). Each cause is
  placed: unit 16b, and programs or rows in units 3, 5, 8, 9, 10, 14, 15,
  18, 23, 27 to 30, 32, 35, 36, 40 and 48. Two causes are not minimized:
  - the conversion of a chain against a lambda's expected type (logical
    2147);
  - LUS4021 at a tracked call whose proposition hole is decided (memory
    1927, 1951).

  Small programs of the same shapes pass, so neither has a unit. Unit 51
  meets them if no earlier unit removes them, and the printer of unit 22
  is what makes them cheap to minimize.
- **From units 49 and 50, placed in no unit yet.**
  - The printer writes a field read off a field by its number, since
    the term does not hold the type of what it reads.
  - LUS2008 (`ArgumentCount`, `BinderCount`, `FieldCount`) and LUS2006
    carry no data in `blame`, since the kernel's reason holds no counts.
  - The path of an operator written with the binders of its instance
    left for the end of its statement (from unit 25b) is reached first
    by a `free` former with binders whose instance's field runs in an
    erased position; no program reaches it yet.

**What the text does not settle**, raised by a5 and a4. Section 3 lists
these fixes. Each helps before the unit named:
- the code of coherence, a5.23 (unit 25);
- which code a failed memory order is, LUS3001 or decided equality's
  (unit 21).

From #965, settled in the text at `7dfe977` (decisions 2.3), each cited
in its unit: the head of a request and an argument open in part (16b), a
lambda that waits on its statement's tokens (40), `rep(pack(x))` (48),
LUS2053 (18), and `give().made` (15). A term read twice is no rule but a
cost of `reading.rs` (23). `library.md`, `main`, lists no `Blocking`,
which the library expects: unit 44 replaces `Blocking`.

From unit 9: whether an or-pattern that covers every constructor is a
branch on a value of the program, which `values.md`, Keys, refuses with
LUS2034 under a checker call (unit 9b).

From unit 14: whether a path to an erased field of a record in a cell
reads, where nothing runs, as a projection of the access's content
(`memory.md` says it is one; the rule on erased paths refuses it)
(unit 38).

From unit 22: whether a code's row names every section that writes it,
and a diagnostic prints them all, as today (ten for LUS2001), or a
diagnostic names only the section where its error was found. No unit
builds it until the text decides.

From unit 50: three rows of `code.rs` seem to lack a section the text
writes: LUS2002 for a `match` on a quotient (`syntax.md#match`), and
LUS2011 and LUS4019, which list `memory.md` where the text uses its
anchors.

From unit 49: `memory.md` says a lane past the last of a vector is 0,
and nothing in `simd.lus` states it, so the checker does not compute it.
Either the library gains the lemma, with its row in `model/`, or the
text stops promising it.

From unit 2: what code a limit of the block format gives
(`FreezeError::TooLarge`, today LUS9002), since `errors.md`, Limits,
names only budgets of the run (unit 54).

---

## 3. What may be built beside the main line

These touch the model, the library or the text, not `compiler/`. A
session may build them while the main line runs. The cores are shared,
but none of these builds the compiler.

- **The text (`language/`).**
  - The four points above, each before its unit.
  - The import line of the `fill` example in `values.md`: `(Pointer,
    Access) = std.memory;` (a3, defects).
  - None of these needs a program; each is a sentence and its argument.
- **The library.**
  - Put `examples/` in the order of the declaration, with its entries
    named where the callee runs, before unit 8, as `7e0868d` did for
    `library/`. A name at its place is read the same today, so this is
    safe ahead.
  - Find what keeps `logical.lus`, `memory.lus`, `atomic.lus`,
    `threads.lus` and `device.lus` from checking with the library root,
    and fix what is a defect of the library (a5.38). What is a defect of
    the compiler stays with its unit.
  - Write `threads.lus` in the shape of 1.14 (signals, the lock by
    tickets) before unit 44. It cannot check until unit 44, but its
    text and its model rows can be ready.
- **The model.**
  - **The polarities unit 3 declares**, as lemmas proved on the Mac:
    `Trade` monotone in the sides it is positive or negative in, and
    `Pointer(T)` depending on `T` only through its size. `Array`'s
    `contained` binder is owed too. The lemma for `Trade`'s `Get` was false
    as stated. #964 proved what holds, and unit 4 refuses `Self` under
    a `positive` argument (LUS5004).
  - **The rule of a turn that waits** (1.14). Its first stage stands:
    `waits/termination.v` proves it over an abstract system of threads,
    in the fixed form unit 44 builds, and `waits/counterexample.v` shows
    that the turn with no bound does not end. The stage that ties it to
    the machine is running (#964), before unit 44.
  - The lemma of `text_frozen` with no premise, for unit 9.
  - The laws of apartness of `memory.lus`, for unit 35.
  - The lemmas of the signals and of the visibility of stores, for
    unit 44.
  - The lemma of `alloca`, for unit 61.
  - Each lemma lands in the commit of its unit, since the hook refuses a
    new `external` without its row. It can be proved ahead and held on a
    branch.

---

## 4. The total, and where the estimate is weakest

A unit lands once, when its rows pass, in about 15 to 20 minutes. 26 units
are left, about 71 hours of sessions by their sizes: stage 2, 17 units,
about 45 and unit 51; the cache, 3 units, about 8; the code, 6 units,
about 18. A third of each is builds and tests. The lanes bring stage 2
to about 23 hours, the length of the longest lane, and 51, if the lanes
stay full.

**Where the estimate is weakest, most uncertain first.**
1. **Code generation (units 56 to 61).** Nothing exists, no session has
   built a backend here, and the choice of how code is emitted is still
   open. Each size is a guess at the scale of a phase.
2. **The cache (units 52, 54 and 55).** The design of 52 and 55 is a
   hypothesis to be researched. Unit 55 could turn out to be two.
3. **The library as the root (unit 51).** It is whatever remains, which
   is unknown until stage 2 is done.
4. **Waits (unit 44).** The rule is proved over an abstract system, and
   its tie to the machine is still running. The library's threads change
   with it.
5. **The two L+ units: loops carry types (41), the slice of code (56).**
   Each is at the edge of a session.
6. **Rows judged by reading.** Some maps judged a row "whole by reading".
   Some of these may prove `part` once a neighbor is built. a6's map
   notes that the leaves of judgments are refused by the text and
   accepted by the compiler only because the library lags. Such a row
   joins the unit of its mechanism and makes it grow.

---

## 5. For the user: the plan in a page

- **Done:** the first defects and the structures most units build on: one
  walk of a type, places, roles, the printer, numbers, the entries of a
  call, loops.
- **Now, three at a time:** stage 2, until every rule of `language/` is
  checked and the library checks whole. 17 units.
- **Then:** the rest of the cache (54 and 55) and code generation (6
  units).
- **Beside:** the model's tie of the waits to the machine, and the open
  points of the text, each before the unit that needs it.
