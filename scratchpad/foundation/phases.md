# Phases

The compiler is written one phase at a time, in the order below. Session
#494 coordinates: it starts the sessions, agrees their plans and reads
what they built.

## How a phase runs

You are the session of one phase; the first message names it and points
at what it owes. `README.md` says what the language is for and what comes
first, and `CLAUDE.md` how a design is judged. `language/` is the
specification. `compiler/architecture.md` and the `CLAUDE.md` of each
crate say what exists: read what your phase touches.
`scratchpad/foundation/README.md`, `cache.md` and `levels.md` hold what
was measured and what the user asked, as hypotheses to weigh.

Research the best known way to do each part before you design it, and
design for every program that can be written, not for the library.

`library/` was written before any compiler checked it, so an error the
compiler gives there is a defect of either side. Weigh which one against
`language/`: when the library is wrong, fix the library; when the rule
is wrong, change the rule with the argument.

Send your plan to the coordinator (#494) before you build, and end that
turn: it reads the plan, and writes only where something in it is
unclear or seems off course; it does not decide for you. The decisions are yours, including which
programs the language accepts: research, decide, and write the decision
and its reason where it belongs. Ask the user, through the coordinator,
only where what you would decide contradicts what the user said.

`phase-N.md` beside this file holds your plan while the phase runs. When
the phase closes, what is still true moves next to the code or the rule
it is about, and the file is deleted. Every file here says what is true
now: what was done, moved or tried is in git.

The phase is done when what it owes is built and committed, and the
run that closes a phase passes (`tests/CLAUDE.md`). A report sent
while something is still open says what blocks it. The report is read by
someone who saw none of your work: what exists now, what you decided and
why, what is left, and the defects you met with what in the structure
let them be written.

- The machine has ten cores and other work runs on it, so run one build
  or test at a time. `cargo` is in `~/.cargo/bin`.
- Research goes to in-process agents, not to Board sessions: a session
  that starts agents of its own pays two hand-offs for one question.
- Commit on the current branch as you go; do not push.

## The phases

A phase is marked done here by the coordinator. From phase 5 on a phase
is one part of the language taken whole: its rule in `luminus_kernel`, its
driver in `luminus_elaborator`, its errors, and its programs in `tests/`.
The sections named are where `language/` states it. A session may move
the boundary of its phase, with the reason in its plan: take from a later
phase what its own cannot stand without, or leave to one what does not
fit. What it leaves is written in the owes of the phase that takes it, as
what is owed and why, not where it came from.

### Block 1: the slice

From a `.lus` file to "the kernel accepted it", for functions, inductive
types and `match`. It settles how terms are held, how the rules are shared
by the kernel and the elaborator, and how a test runs.

1. Done. `luminus_structures`, `luminus_terms`, `luminus_kernel`: terms,
   values, evaluation, conversion and typing.
2. Done. `luminus_syntax`: the lexer and the parser of the whole grammar.
3. Done. `luminus_diagnostics`, `luminus_cli`, `tests/`: errors as data,
   and the runner of the tests.
4. Done. `luminus_elaborator`: the slice from source to terms, on the
   kernel's rules, with unification.

### Block 2: the whole theory

5. Done. Bindings and sequences. `syntax.md`: Blocks, Definitions, Tuple
   types; `theory.md`: eta.
6. Done. Classes, marks and the count of uses. `theory.md`: Classes, Where
   marks are written, Rules; `tokens.md`.
7. Done. The rule of a call in full. `syntax.md`: Application, Functions.
7a. Done. Actions, the rest of rule 6 of `theory.md`.
8. Done. Universe levels. `theory.md`: Universes; `levels.md` beside this
   file.
9. Done. Inductive types and `match` in full. `syntax.md`: Inductive
   types, `match`.
10. Done. Termination. `syntax.md`: Termination.
11. Done, with phase 11b. The rest of conversion and equality. `theory.md`:
    Conversion and equality; `proofs.md`: Equal types, The classical
    module.

11a. Done. The rules of computation. `theory.md`: Rules of computation.
12. Done. Modules and visibility. `syntax.md`: Modules and visibility.
12a. Done. Depth that does not follow length.
12b. Done. What block 2 left.
12c. Done. The structure block 2 left to rethink.

### Block 3: the surface

13. Done. Literals, numbers in binary, fixed integers and operators.
    `values.md`: Literals, Operators.

14. Done. Constants and keys. `values.md`: Constants and keys.
15. Done. Traits and instances. `tokens.md`: Traits and instances.
16. Done, in parts A to E. `mutable` and `loop`. `values.md`: `loop`;
    `syntax.md`: Blocks.

### Block 4: proofs

`luminus_decide`, with the certificates checked in `luminus_kernel`.

17. Done. Decided arithmetic, first part, and how a hole is decided and
    its proof handed to the kernel. `proofs.md`: the opening, Decided
    arithmetic.

18. Done. Decided arithmetic, second part.

19. Done. Decided equality, equal types, no size. `proofs.md`.

20. Done. `Part` and `Rational`, and how a part is written.

21. Done. Depth, `Splits`, `Objective`. `proofs.md`.

### Block 5: memory and tokens

22. Done. Cells and paths, first part: addresses, accesses, reads and
    writes. `memory.md`.

23. Done. Cells and paths, second part: locals with an address, arrays,
    the steps of the contents. `memory.md`.

23a. Done. `Valid` and bytes. `proofs.md`: `Valid`.

24. Done. The search for tokens. `tokens.md`: The search for tokens.

24b. Done. The cut and the mend by field. `memory.md`: A record in a
    cell; `tokens.md`: The moves of the checker, What the checker knows
    of its tokens.

24c. Where paths meet. `syntax.md`: `match`, Tokens; `values.md`:
    `loop`, Tokens.

    Owes:

    - "A path that leaves a block holding a cell ends the cell first" is
      written in three places (a jump and an end of a part, `ended_value`,
      `ending_cells`), and it was missed in each once. One point where a
      path leaves a block ends what the block holds, for every way out.
    - The tokens where the paths of a `match` meet: the first branch that
      falls through fixes the tokens every other leaves, each asked at
      the end of the others; LUS4023 where one differs; the parts that
      differ open as erased fields.
    - The exits of a loop meet as the ends of a `match` do: every token
      the loop carries comes back after it, but one an exit's value took.
      A loop's call tokens are requests of the search where a use on the
      path spent them (`loops.rs`, `carried_operand`).

24d. Arrays by range and by cell. `memory.md`: Arrays; `tokens.md`:
    Cutting and mending, Opening.

    Owes:

    - The cut and the mend of an array by range and by cell (`cut`,
      `mend`, `as_cell`, `as_array`, `spread`, `gather`), with
      `offset_of_offset` and `cell_of_offset_range_is_shifted_cell`, the
      piece a request falls in decided by arithmetic, the contents of the
      pieces spelled as `memory.md` says, one move of a token of an array
      per place in a statement. `forget_at` and the pair facts of
      `library/memory.lus` wait on it (LUS4008 today). A range and a cell
      are steps of an address (`addresses.rs`).
    - The facts of `tokens.md` (`bounded`, `apart` and
      `held_ranges_do_not_overlap`, `agree`, `below_frozen`, `placed`),
      each stated where the binding that brings its token in stands, once
      for what it speaks of, and read as a hypothesis where a hole speaks
      of what it speaks of. Their reader is decided arithmetic over
      ranges, cells and addresses: two fields of one record are apart by
      their steps, and the tokens of one root are read by the class of
      the address (`addresses.rs`), so no program of a record needs one.
    - The mend compares a piece with the field of the content asked by
      conversion alone, and an erased field of data that a written field
      changes is not found at the new content (LUS3001 where it is a
      proposition that fails): decided equality and a cast of the piece,
      as the contents of the pieces of an array ask.
    - An equation of two addresses neither side of which is a local, as
      `Equal(at_cell(a, i), at_cell(b, j))`, links the steps of two roots
      where a request reads its tokens (`addresses.rs`): today a request
      takes the pieces of its own root alone where pieces under both
      would be joined.
    - A content that is no constructor of `Content`, as `content_at(cells,
      i)` after a cut, opened by `full_content_is_initialized_filled_value`
      where a step inside the cell asks it (`tokens.md`, Opening).
    - The view of a cell of a some-type at its full type, full at the
      parameters its content packs and empty at any (`memory.md`,
      Views): an array whose length an erased field gives, as a field of a
      record in a cell, is reached through it.

24e. A variant in a cell. `memory.md`: A variant in a cell; `syntax.md`:
    A `match` on an address.

    Owes:

    - A variant in a cell and a `match` on an address: the branches cut
      the cell at their constructor and cast the access along their
      hypothesis; with no access in scope the tag is read through a shell
      where the layout has a tag shape, else LUS4018 with the fix
      `#[tagged(u8)]`; a scrutinee of another kind refused by positivity
      under a type of the block (`rows.rs`, `kind`). The field address
      reads its constructor (`Field`, `constructor`).
    - The start of a constructor in an empty cell, with the shell's
      `kept`: `mutable p.dereference = .D(f = .Uninitialized);`, of a
      record by `.(...)`, of a local, and of a cell of an array.

24f. The rest of `Valid` and the moves over bytes. `proofs.md`: `Valid`;
    `memory.md`: Bytes.

    Owes:

    - A hole of `Plain(T)`, the hole of `Valid` under its two binders, at
      an array `array_of_plain_is_plain`; a tag read from a `u8` of the
      scope (the `match` on `t == i` with `tag_after`, `tag_past`,
      `tag_past_last`); bytes written out before a stretch of
      `contents(numbers(values))`, read at their place. Today each is
      LUS3005, or LUS2002 where no stage fills the hole.
    - The moves between a cell and its bytes (`as_bytes`,
      `as_full_bytes`, `as_value`, `as_uninitialized`, a narrower cell by
      `retype`), which the search writes; `tests/std/bytes.lus` then takes
      the moves over cells (`bytes_of` to `copy_bytes`, `freeze_bytes`).
    - `rep` at `Unaligned(T)` is stuck (`rep.rs`), so
      `packing_keeps_bytes` does not check.
    - `array_of_plain_is_plain` of `bytes.lus` does not check: in
      `transitivity(length_of_numbers_is_length(zeros),
      length_of_replicate_is_count(0))` the literal `0` waits on its type
      inside the comparison the end of the definition asks at last, which
      is then given up (LUS2002 with the call written out alone), and in
      the library the comparison runs to the bound of steps, 16 s
      (LUS9002). `Plain` at an array waits on it.

24g. The rounds of a loop and what enters a label. `values.md`: The
    carried type; `syntax.md`: `match`.

    Owes:

    - A token a loop carries keeps its type at the entry. Where a call or
      an exit gives it another, the rounds open the parts that differ
      (compared from the top, shared and following parts, decided
      equality for an address, a `Natural`, an `Integer` and a `Part`),
      each round checking the body again, at most `1 + N(V + 2)` rounds;
      the token that comes back at a call keeps the most of the request.
      Today a call that gives another type is LUS4018 (`loops.rs`,
      `call_loop`). A round is given up by dropping whole what it wrote:
      the region and the log of the count by the kernel's checkpoint,
      unknowns by the trail of `Attempt`, and every log the elaboration
      appends to held in one value a round is given empty and that is
      absorbed by a function naming each field, so a log added later
      does not compile until it says how it is kept. `meetings.rs`,
      `differing`, is the comparison.
    - A token given back in the entry of a label (a `match` that jumps
      out of itself, with code after it) does not reach the label's body:
      the label's parameters are fixed before the entry is walked
      (`loops.rs`, `label`, `handed_to_label`). Its non-jumping ends meet
      as a `match`'s do.
    - A part a `match` on a variable leaves different is an erased field
      of each branch's value (`meetings.rs`); `syntax.md` asks the
      `match` of the scrutinee over them, so that a later `match` on the
      variable reads it back.
    - A token in a field of a local a loop carries (a tuple a call gave
      back, not opened), spent by a use of that field and given back as
      another, is carried as the whole local: the record of its fields,
      that one asked of the search (`loops.rs`, `carried_operand`). Today
      the call passes the local whole (LUS4001).
    - A branch no value reaches, in a `match` whose tokens cross, gives no
      tuple (LUS9003, `meetings.rs`, `give`).

25. The `Effects`, `main`, the target, invariants and atomics.25. The `Effects`, `main`, the target, invariants and atomics.
    `library.md`, `concurrency.md`.

    Owes:

    - `memory.static` (`values.md`, `memory.static`),
      a cell of static memory whose name is its address and whose access
      is in scope in `main` from its first statement: the cell, its
      access and `main` come together. Today `name =
      memory.static(...)` is LUS2029, and `mutable name.dereference = e;`
      of a top-level name LUS2040 (`loops.rs`, `written_through` reads a
      local alone). Its levels are phase 31's.
    - A path that gives an `Exited` (`syntax.md`, "A path that gives an
      `Exited`"; `exit` of `effects.lus`) is not read: nothing in the
      compiler names `Exited`.
    - A written trace where one is found (`syntax.md`, "A written trace
      where one is found"): a function value whose type writes the trace
      of its `Effects` stands where `Effects(append(_, done))` is asked,
      wrapped in a lambda; the reverse is LUS2001. Not built.
    - `std.target` is not written.
    - The formers `Trade`, the wand, `Capturable` and `NoMask` read a
      property of a type and are positive in no argument where the rules
      know them (`positive.rs`, as `Objective` is).

26. The rule of waits, once `language/` states it (to do 2 of
    `README.md`).

### Block 6: the backend

`luminus_backend`, `luminus_cli`.

27. Erasure, monomorphization and layout. `compilation.md`.

    Owes:

    - Erasure, layout and code read `Check::class_of`, `Check::held`,
      `Check::single`, `Check::call` and `Read::acts`, and add no rule of
      their own.
    - A call that is no term stands only as the value of a statement or as
      the result of a body or a branch, in the order it runs.
    - A `type` needs a tag by `Check::needs_tag` (`matching.rs`); a
      `match` with a default branch says which constructors have a branch
      of their own; a statement that takes a value apart is a jump on the
      tag with the rest of the block as one target.
    - A copy is keyed by the member and the value forms of its keys and
      `Type` binders (`architecture.md`, Constants and keys). A constant
      stuck at a key of its definition is computed at each copy, with
      LUS2029 there. LUS6004 (`InstanceGrows`, an instance binder that
      grows around a cycle) is in `code.rs` and raised nowhere. Not
      refused yet: a function type with a key or a `Type` binder given a
      value in the program (LUS2018), and a `Type` binder on a lambda that
      runs.
    - A call of a join point that is no jump, where nothing runs or in
      local recursion, compiles as a call. LUS5002 is the source's rule
      (`loops.rs`) and the kernel checks nothing of it.
    - A field a pattern binds out of a value held `ghost`, where code
      runs, is not known to be held `ghost` when a call through it is
      judged.

28. Code for arm64 and x86-64, and the tests that run and print.
29. The C calling convention, externals and linking.
30. Atomics and threads.

### Block 7: the cache and the command

`luminus_cache`, `luminus_cli`.

31. The order of work of a run and the records a block leaves: design and
    the store. `cache.md` beside this file.

    Owes:

    - `check` (`luminus_cli`, `check.rs`) elaborates the blocks of a file
      in order and takes the modules a height at a time, starting its
      threads once per height: a chain of modules pays a start of threads
      per link. Owed: a queue of the blocks whose mentions are ready and
      of the modules whose imports are done, and a record taken in place
      of `elaborate`. `Elaborated::reads` and `names_read` are what a
      record holds, and `check` drops both today.
    - A `Module` holds its place in the run (`Header::position`), which
      the path order of LUS2051 compares. A record kept for another run
      needs the order of two modules by height and path, not that number.
    - A checked module is not shared between the programs of the test run:
      each checks `tests/std` again, 40 ms for the prelude and 70 ms with
      `memory`, about half of each of the 2,500 checks of `meetings` and
      of the 1,000 of `programs` before a commit, so `pairs=all` takes
      minutes. Standing a frozen module beside
      (`Kernel::beside`) needs the number of a file not to be the place of
      its module in a run.
    - The levels of the program (`theory.md`, Universes; `levels.md`):
      the levels the type of a cell of static memory
      names are one at every mention, never instantiated, and the facts of
      the whole program about them go up a level around no cycle. A
      block's ranks cannot show that: a block that mentions the cell after
      the one that defines it may need a program level above a level of
      its own. So the run holds one table: a rank for each program level,
      and every fact a block's walk kept that has a program level at an
      end, with the path of the block's level at the other. The proposer
      raises the ranks as the facts come, in the order of the run, and
      the fact that closes a cycle is LUS2006 at the place it was written;
      when the run ends the kernel checks each fact of the table against
      the ranks, by lookup, as `check_table` does for a block. A block's
      record holds the facts it added. Until then a cell of static memory
      whose type names a level is LUS9003.
    - A block exports its `Levels`; a path is a list of sites, numbered by
      first appearance. What a block read of another's levels is the ranks
      and the edges of that block, for a path it raised. A record holds
      what the block states of its levels and the kernel's verdict, each
      kept by what was read.
    - A block is given the rules of exactly the blocks before it in its
      file, and the snapshot is a value (`Rules`). `Part::Rules` is told
      for each head whose rules a comparison asked (`computation.rs`): a
      record holds for the rules on those heads.
    - A block is written to disk as its words (`luminus_terms`,
      `share.rs`), which two builders that wrote the same block freeze to
      alike.
    - `Limits::space` bounds the bytes of one check, so a run's memory is
      that bound times its threads. What a file holds outside its checks
      is about 2.5 KB a block (a chain of 100,000 definitions holds 200 MB
      before any is computed), not profiled.

32. Records of costly questions inside a block, and the rule of cost.

    Owes:

    - A question that reads no level is keyed by `Term::structure`
      (`share.rs`). An answer dropped at a member or at the end of a
      refinement and found again by the same key (7% of the types found,
      4% of the classes, on `tests/`) is reused across branches only with
      a key by shape.
    - The record of a computed constant is keyed by the structure of its
      closed term (`architecture.md`, Constants and keys; with phase 31).
    - Conversion is not a work list: a value nested through a field that
      is not its last costs a frame of the thread a level (README Open).
    - A recursion conversion opens a call at a time keeps the argument of
      each call until the check ends, now the bits of a number: halving 2
      to the 4,000 down to one holds more than a megabyte. Conversion that
      goes to the weak head where the other side is no neutral would run
      it as one run of the machine, which collects.
    - A block reads a lemma at one mention, so at one choice of levels: a
      block that reads one rule at two levels makes them one, which may
      close a cycle of levels (LUS2006). A rule read at two choices needs
      a mention for each reading, told by the place of the reading. A rule
      that only the kernel's walk reads is LUS7001; none was found (README
      Open).

33. The whole command: `check`, `build`, `--fix`, warnings, JSON, dumps.

    Owes:

    - A term is not written in a message: the value unification would give
      in LUS2021, the two sides of a mismatch, a definition behind its
      module (`errors.md`, Terms). The three close names of LUS1004 are
      the only names an error computes. One printer serves these and
      `luminus dump core`, which does not exist.
    - A run has no root unless `--root` gives one, the library included.
      An error of a root stands in a file of the report named `<roots>`,
      whose text is the roots as given.
    - `Limits::stack` and `Limits::steps` have no option of the command
      (`arguments.rs`).
    - The class a declaration owes is blamed on the last member of its
      block, since the classes of a block are asked once every member is
      declared (`count.rs`, `settle_owed`): the error stands at the wrong
      member.
    - A type that reads a value decided late is LUS2025 where the call
      written in place is LUS2024: two codes for one fault.
    - LUS2053 is not asked of a default on a field of a constructor
      against whether the field runs.
    - A tuple with no type to take that marks a field `ghost` where its
      value is held so is not read.
    - The elaborator's refusals that name a rule are not checked against
      the kernel: a valid program the elaborator refuses is seen only by a
      program written for it. The net runs the kernel on each block the
      elaborator refuses with a fault of a rule and fails where the kernel
      accepts; it needs the elaborator to freeze a block that has an
      error, each failed part written as the source gave it.

### Block 8: acceptance

Every crate. The compiler over `library/` and `examples/`, the loops of
the library in their new form, and what that shows.

Owes:

- `library/prelude.lus` 1766: `lexicographic_accessible`, the label of the
  function it is in, called inside a lambda of its body, is LUS1004.
- A vector literal (`memory.md`, Vectors): where a `Vector` is expected,
  a list of exactly `count(lanes)` items is `splat` of the first then
  `insert` of each next, a value form where all are literals. Not read:
  no program of `tests/` writes one; `examples/lanes.lus` does.
- A list written in the left side of a rule of computation is no
  pattern (`rules_in_force.rs`, `Rule::read`; kernel `CLAUDE.md`): it
  asks a key of the tree for a list, read a cell at a time as a closed
  number is, in the match and in the path order. No rule of `library/`
  or `examples/` writes one.
- The loops of `library/` and `examples/` take the form of `loop` (README,
  to do 1).
- A value made after a checkpoint of the region is not used after its
  rollback, and no type says so: a value is an index, and one kept past a
  rollback names whatever is made next (`value.rs`, `checkpoint`,
  `rollback`; README Open). Typing it asks a brand on every value.
- The variables quote makes for the names of a branch, and the names of a
  statement that opens read back where the value does not wait, have a
  sort for a type, which no rule reads (`writer/quote.rs`, `variable`,
  `Value::sort(None)`). A wrong type that nothing checks.
- A decimal numeral is read in the square of its digits
  (`luminus_structures`, `natural.rs`): a million digits is seconds.
- The class of a `type` that holds itself at other value arguments (`V(n)`
  holding `V(.Successor(n))`) is expanded until the bound of the check,
  minutes, and then refused (README Open).
- A parameter with a default that the result of a constructor leaves out
  is read as repeated; where unification would find another value, a valid
  program is refused (README Open).
- What is read after a part that writes is found off the syntax
  (`loops.rs`, `read_after`): a name read only through a path the syntax
  does not show is not handed out. While its sequence is typed a join
  point's name is a variable, so a value a loop gives does not compute in
  a type written after it in the same block (README Open).
- A step of the walk (no comparison) that waits on a kind while its `type`
  lacks constructors would be forced at the end of each constructor; none
  was found to wait so. A value written back where code runs is not read
  again; a mention it holds that no rule walked would be a disagreement
  with the kernel. Both latent.
