# Phases

The compiler is written one phase at a time, each by one session, in the
order below. Session #494 coordinates: it starts each session, agrees its
plan and reads what it built.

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

Send your plan to the coordinator (#494) before you build, and end that
turn: it reads the plan for a wrong direction and answers. The decisions
are yours. Bring to the coordinator only what changes which programs the
language accepts with no clear right answer, or what contradicts what the
user said.

The phase is done when what it owes is built and committed. A report sent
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

17. Decided arithmetic, first part, and how a hole is decided and its
    proof handed to the kernel. `proofs.md`: the opening, Decided
    arithmetic.

    Owes:

    - The stage "a decided goal" of the end of a statement has no filler.
      An unknown left open goes to the stages of `settle_statement`
      (`luminus_elaborator`, `unify.rs`); a decided proof enters where
      `settle` calls `hypothesis`, as one more answer at that stage, and
      adds no pass.
    - What an operator owes is a binder its call leaves out: an unknown of
      role `Binder`, filled today only by a hypothesis in scope or by the
      one value of its type, asked under the refinement it was made under
      (`unify.rs`, `settle`). 46 statements of the library stop at LUS2002
      on a `_` or a proof left out: `library/prelude.lus` 526, 554, 603,
      631, 685, 692, 706, 716, 725, 752, 761, 771, 779, 787, 803, 823,
      834, 874, 931, 1143, 1161, 1192, 1216, 1229, 1272, 1299, 1319, 1328,
      1363, 1382, 1392, 1401, 1419, 1562, 1592, 1593, 1703, 1812, 2012,
      2524; `library/fixed_integers.lus` 807 (what an operator owes on two
      values that are not closed, "cannot infer `fits`"), 866, 888, 905,
      921, 946.
    - `!=` deciding two numbers goes through `decide_not`
      (`operators.rs`), and the functions that decide an equality of
      numbers need the holes above. `arithmetic.rs` reads a value as a
      linear form over atoms compared by conversion: the decision starts
      there.
    - A decision of the fixed integers on literals (`3 < 4` is `.Yes`), a
      checked form, and an equation read through `pattern` at a signed
      type stay stuck: `equation.rs` reads a result and its equation only
      (kernel `CLAUDE.md`, "Not there yet").
    - A decided proof of an equation enters where `equation_in_scope`
      looks (`expression.rs`), for the cast at equal types.
    - A decided proof opens a neutral only through `opened` and
      `Check::weak_head` (`convert.rs`), or counts in `Region::settled`; a
      stuck call is read through `Check::weak_head`. Phases 17 to 19 add
      no rule of their own there.
    - A name the rules come to know whose type converts with a type of
      another head is kept where every question looks, as `Equal` is
      (`unify.rs`, `Hypotheses`, `head_of`).
    - An inferred measure (LUS5005, `values.md`, How it ends): a fuel the
      checker writes, whose calls owe `m' < m`, a decided hole; the
      kernel's rule does not change. Today a loop with no list and no fuel
      is LUS5005 with its ways out (`loops.rs`).
    - That what a binder its type calls through is given ends is not
      checked (`CalledThroughNotKnown` checks only that it is known and
      runs no action; kernel `CLAUDE.md`, "Not there yet"). What may not
      end now exists (`holds.rs`).
    - A function written with its whole signature for a field whose type
      calls an earlier field left to its default is LUS2001 where a lambda
      stands: the signature is compared before the default is filled.
      Reproduced: `Adds(Natural) = .(sum = function (a: Natural, b:
      Natural, owes: Unit = _) -> Natural { a })`.

18. Decided arithmetic, second part.
19. Decided equality, equal types, no size. `proofs.md`.

    Owes:

    - The default branch `_ { }` binds no hypothesis. Owed: one erased
      name for each constructor that has a branch of its own, of type
      `function (fields, Equal(scrutinee, .C(fields))) -> Empty`, stated
      in the term as the other hypotheses are (`luminus_terms`,
      `BranchForm::hypotheses`), bound in `bind_hypotheses`
      (`matching.rs`); then the fact of a row reached on two paths
      (`syntax.md`, `match`: none of the earlier rows made only of
      constructors) is a function the elaborator writes from those on its
      path (`rows.rs`). Kernel `CLAUDE.md` lists it under "Not there yet".
    - A decided proof enters where `respected` looks (`rows.rs`), for a
      `match` on a quotient that gives data.
    - The cast inserted at equal types is written only over a variable or
      a value that waits. Two arguments both written with constructors, as
      `.Successor(n)` and `.Successor(m)` with `Equal(n, m)` in scope, are
      a mismatch: decided equality reads through them (`expression.rs`,
      `cast_where_equal`).
    - A `cast` on a constructor of a `type` with an index waits unless the
      constructor's type converts with the type cast to (`theory.md`,
      Indexed types). README Open holds the route weighed and its cost on
      every `match`; no program needs it yet. Listed here as the phase of
      equal types; it may stay open.
    - A cast that waits between two function types is compared with
      another value that waits by calling both; no program reaches it
      (README Open).

20. `Valid` and bytes. `proofs.md`: `Valid`.
21. Depth, `Splits`, `Objective`. `proofs.md`.

    Owes:

    - A former of the library that reads a property of a type is positive
      in no argument where the rules know it, as `Objective` is
      (`positive.rs`, `strictly_applied`). `Splits` has no way to say so
      today: a declared former is positive in each argument of a sort.

### Block 5: memory and tokens

22. Cells and paths, first part: addresses, accesses, reads and writes.
    `memory.md`.

    Owes:

    - A file that writes a step of Cells and paths reaches `std.memory`:
      the scan (`blocks.rs`, `reaches`) is to report such a step, and
      `sources.rs` adds the edge as it adds those of the bare modules.
    - A `match` on an address is a scrutinee of another kind for
      `rows.rs`, `kind`, and positivity refuses it where it stands under a
      type of the block.
    - An address is what a member with no body gives (`Head::Member`).
    - The values of `memory.lus`: a string, a part, `.Uninitialized`, with
      the rows of `Equal` at addresses (`equality.rs`, `Check::row`). The
      floats too: a float literal is `from_bits` of `floats.lus` at its
      bits, which has a key, and a literal at a key is not read; the rows
      of `Equal` at floats, the operators on floats and on addresses, and
      the rows of the table of instances at a `Part` and at the floats
      (elaborator `CLAUDE.md`, "Not there yet").
    - A declared value of a `free` type that is no address is LUS2031
      (`usage.rs`, `DeclaredValueNothingGives`; `syntax.md`, Definitions).
    - A write through a field, an index or an address is LUS9003.
    - A function the checker runs, `-> constant U`, is LUS9003 (only
      `memory.lus` writes one): it enters `Check::known` and
      `callee_verdict` as a closed value, and gives its equations at
      `Head::Member`, opening through `opened` and `Check::weak_head` or
      counting in `Region::settled`, kept as one neutral as a definition
      is (`Region::mentions`). It needs the checker's memory. LUS2035
      (`ComputedValueCannotReachRuntime`) is in `code.rs` and raised
      nowhere. Kernel `CLAUDE.md`: "Not there yet, of rule 6".

23. Cells and paths, second part: locals with an address, fields, arrays,
    static memory.

    Owes:

    - A local with an address makes its definition an action: one call of
      `Check::reason` where the local is bound (`action.rs`; `theory.md`,
      Rules, rule 6). A local with an address that a loop writes is
      LUS9003.
    - An array and a vector are values of `memory.lus`: an array is one
      more case of `Check::list`, whose node holds its type already, with
      the rows of `Equal` at arrays. Today `prelude.lus` 2311
      (`array_length`) is LUS2001. A list written in the left side of a
      rule of computation is no pattern yet (`rules.rs`; kernel
      `CLAUDE.md`).
    - The levels of the program (`levels.md`): a cell of static memory is
      the first term that names one, and each needs one rank across the
      blocks of a run, where a level of a block has a rank for each block
      that reads it. `memory.static` and `.pointer` of a constant come
      with it.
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

24. The search for tokens. `tokens.md`: The search for tokens.

    Owes:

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
      each checks `tests/std` again, about ten milliseconds, so
      `pairs=all` takes minutes. Standing a frozen module beside
      (`Kernel::beside`) needs the number of a file not to be the place of
      its module in a run.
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
