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
was measured and what the user asked, as hypotheses to weigh. The earlier
compiler, in `/Users/me/dev/luminus/compiler`, shows what was tried and
what it cost; none of its code is kept.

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
fit.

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

23. Cells and paths, second part: locals with an address, fields, arrays,
    static memory.

    Owes:

    - The steps of the contents (`proofs.md`,
      Contents) and `Filled` at an array, which read a list of cells that
      only an array gives; a fact `Solid(T)` or `Filled(v)` in scope
      answering a hole of `Full` where the layout of `T` waits
      (`contents.rs`); `mutable v.f = e;` of a local with no address,
      which `memory.md` reads with the cut of a record (a record is its
      fields, a whole use the constructor of them as they are then); a
      `match` on an address (`syntax.md`, A `match` on an address), whose
      branches cast the access along their hypothesis and which reads the
      tag through a shell where no access is in scope: a scrutinee of
      another kind for `rows.rs`, `kind`, refused by positivity under a
      type of the block.

    - A local with an address makes its definition an action: one call of
      `Check::reason` where the local is bound (`action.rs`; `theory.md`,
      Rules, rule 6). The loop that carries its cell is phase 24's
      (`phase-23.md`).
    - An array and a vector are values of `memory.lus`: an array is one
      more case of `Check::list`, whose node holds its type already, with
      the rows of `Equal` at arrays. Today `prelude.lus` 2311
      (`array_length`) is LUS2001. A list written in the left side of a
      rule of computation is no pattern yet (`rules.rs`; kernel
      `CLAUDE.md`).
    - The levels of the program are phase 31's, `memory.static` phase
      25's, `.pointer` of a constant, the model of a record as its
      fields and a `match` on an address phase 24's (`phase-23.md`).
    - A path is not refined as it stands (`syntax.md`, Refinement): `match
      pair.first` learns of `pair.first` only in the type expected, and
      `F(pair.first)` stays stuck in the branch. Owed: where the value a
      statement opens is a variable with no value, its names are variables
      and the variable is defined as its constructor over them to the end
      of the sequence (`typing.rs`, `open_statement`); a scrutinee that is
      fields of records from a name is then the nested pattern on the
      name. README Open says the whole.
    - Two branches that use one record, one whole and one field by field,
      are refused as disagreeing (`count.rs`, top, Records;
      `BranchesDisagree`): they are to be read as one use.

23a. `Valid` and bytes. `proofs.md`: `Valid`.

    Owes:

    - From phase 23: `rep` at an array is `rep_cells` of its cells, so
      that `Filled` of a whole array computes to `FilledCells`: a whole
      array a program has in hand (`held`) is then shown to have its
      cells filled. Two lines of `waits.txt` (a local array read whole
      into another).

24. The search for tokens. `tokens.md`: The search for tokens.

    Owes:

    - Built by phase 23, and grown here: the base of the search
      (`luminus_elaborator`, `tokens.rs`): the innermost access in scope
      at the address asked, a local or a field of one, used where the
      binder stood (`Check::found_at`). The search proper grows this one
      stage.
    - Moved from phase 23, the model of a record as its fields, which
      the cut and the mend are (`memory.md`, Records, A record in a
      cell): two branches that use one record, one whole and one field
      by field, are refused as disagreeing (`count.rs`, top, Records;
      `BranchesDisagree`), and are one use; `mutable v.f = e;` of a local
      with no address binds `v` again to its constructor with the field
      replaced, checked in one go; a field of a cell, `x.f` and
      `x.f.pointer` of a local with an address (`cells.rs`); and a
      `match` on an address (`syntax.md`, A `match` on an address),
      whose branches cut the cell at their constructor and cast the
      access along their hypothesis, and which reads the tag through a
      shell where no access is in scope: a scrutinee of another kind
      for `rows.rs`, `kind`, refused by positivity under a type of the
      block. A record, a cell of one and a branch on one are one
      model, built once.
    - Moved from phase 23, with the token a loop carries below: a loop
      whose body writes a local with an address carries its cell, its
      content an erased written variable of the loop and its access over
      it, so a counter, an accumulator or a buffer filled in place is a
      plain loop (`memory.md`, A local with an address); and a jump out
      of a block that holds a cell ends the cell first (`expression.rs`,
      `ended_value`, LUS9003 today). Each is a token carried across a
      jump whose type the turn changes: one mechanism with the next
      item.
    - A string literal, a `Pointer(Text)` whose bytes
      are a `Text` in an erased position (one more literal node of the
      terms), used through `Frozen(literal, bytes)`, which the search
      reads. `p.dereference` and `mutable p.dereference = e;` are calls
      that leave their access out (`expression.rs`, `dereferenced`;
      `loops.rs`, `written_through`): the search finds it, forgets a
      content of class `free` before a write, and takes the equation
      `same` of a read apart where its value is bound.
    - Moved from phase 23: `.pointer` of a constant (`values.md`, The
      address of a constant), the address of its value in read-only
      static data, a value form that comes with
      `Frozen(table.pointer, .Initialized(table))`, which the search
      reads, as a string's bytes are.

    - A token a call leaves out is an unknown of role `Token`, which no
      comparison solves; its stage of `settle_statement` has no filler and
      the elaborator reports it as not read. The `tracked` result tuple
      found at each exit is the same stage. What the search builds is a
      call written through `read_entries` and `argument` (`call.rs`), and
      finds what it leaves out the same way. A token the search fills is a
      slot of the count, which the fault "never used" names.
    - The search builds and opens a value only where
      `Elaboration::may_write` lets the constructor be written, which is
      all that keeps a private constructor private (`architecture.md`,
      Modules). A field path through a private constructor whose class is
      not known, as a field of a type parameter, is LUS4022 today
      (`expression.rs`, `taken_out`): the search's rule says whether it is
      refused. README Open holds it.
    - A part bound in front of its statement is a name of the scope with
      no source name, whose text is the part as written
      (`front::as_written`); the search reaches the fields it leaves
      through it.
    - Which tokens convert is `Check::single` and `TypeClass::single`
      (`convert.rs`, `class.rs`): the search reads them and adds no rule.
    - A token a loop carries keeps its type at the entry. Where a call or
      an exit gives it another, the rounds that open parts and the choice
      of the token that comes back are the search's; a carried value taken
      on an exit is the same question (elaborator `CLAUDE.md`, "Not there
      yet"; README Open, the carried type of a loop's token).
    - A token with no name (`tokens.md`) is not read.

25. The `Effects`, `main`, the target, invariants and atomics.
    `library.md`, `concurrency.md`.

    Owes:

    - Moved from phase 23: `memory.static` (`values.md`, `memory.static`),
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
    - The levels of the program (`theory.md`, Universes; `levels.md`),
      moved from phase 23: the levels the type of a cell of static memory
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
the library in their new form, the tests of the earlier repository, and
what that shows.

Owes:

- `library/prelude.lus` 1766: `lexicographic_accessible`, the label of the
  function it is in, called inside a lambda of its body, is LUS1004.
- `library/prelude.lus` 3245: `same: Equal(a, b, T = List(Content(T)))` is
  LUS2001.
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
