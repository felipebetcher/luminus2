# Foundation

The round that takes the repository from its layout to a compiler that
checks every Luminus file here. This file holds what is settled and not
built yet, and what is open.

## Settled, not built

- No crate of the earlier compiler is kept. What is kept is `language/`,
  the library, the examples, the tests, and what that compiler answers for
  each program.
- `async` and `await` left the language and the library.
- The compiler is written one phase at a time, by one session at a time.
  The session that coordinates writes what the phase is to do. The session
  of the phase researches, with no subagent, the best known way to do it,
  wherever that is: papers, provers, compilers, databases, build systems,
  solvers, any code. It answers with a short plan: the types, the
  functions, the cost in time and space, and how it joins what exists.
  Once the plan is agreed it writes the code, and only then the next
  session starts. Nothing is written in parallel, so that each thing has
  one implementation. What is written is the best version found, above all
  for an algorithm whose cost grows, a data structure and a type that
  rules a wrong state out; no shortcut stands in for it.
- While the language still moves, a phase is checked lightly: the build
  passes, the programs of the phase give what they should, and the
  coordinator reads the plan and the public types. A full reading of a
  block of phases comes when the block closes.
- The loops of the library wait for the compiler to read a `loop`, which
  then checks their conversion.
- `Blocking` leaves the language, and a wait on another thread is proved
  to end. One token, `Obligations(thread, owed)`, of its thread and never
  stored, holds the signals the thread owes; only `spawn` splits it. A
  thread waits only on a signal whose level is below everything it owes. A
  loop that waits names at its entry the finite set of signals it may wait
  on, and for the rest of a turn that waits the signal waited on counts as
  owed. Such a turn needs no measure. Levels are pairs of naturals in
  lexicographic order. The findings are Board files `f_1vupjy360c` (the
  logic) and `f_1gag4t2265` (what the model owes).
- `unbounded` is the one mark of code that may not end. A thread enters an
  `unbounded` loop, or waits on the outside world, only while it owes
  nothing. `exit` is called anywhere.
- A loop with no measure is accepted where each turn reads or writes
  through the `Effects` and the thread owes nothing across turns.
- The `lock` of the library is a fair lock, by tickets; the compare and
  swap of today is `try_lock`.
- The model proves the rule of waits for memory that interleaves. That a
  store ends up visible to the other threads is an `external` of a module
  of the library, as `classical.lus` is: the lock over weak memory orders
  imports it, a lock over `.Sequential` cells imports nothing, and a
  program for another machine writes its own.

## To do, in rough order

1. The loops of `library/` and `examples/` (15 loops in 10 files, each
   written with no name, which the parser reports as LUS0001 and reads
   past: `luminus_syntax/tests/syntax.rs` lists them) take the form of [`loop`](../../language/values.md#loop): a name,
   the variables bound before the loop and written with `mutable`, the list
   holding only invariants, `name()` and `name.break(...)` for `self` and the
   exits, and as invariants only what the carried types do not find: a
   relation between a token and the written variables that the entry does
   not show, as `fill` states. Until then those files keep the old form, and
   a test drawn from them waits.
2. The rule of waits, settled above: in `language/`, the turn that waits
   in the rule of termination, `Obligations` among what is never stored,
   and what `unbounded` asks; in the library, the signals, the lock by
   tickets, `spawn` and `join`, and the module of the memory assumption,
   with `Blocking`, `May` and `Forever` gone; in `model/`, the machine
   with signals and obligations, that it has no fair run without end, and
   that the signals are erased.
3. `language/` against the earlier compiler: write each rule that code
   has and the document lacks.
4. The tests: the earlier repository has 4,141 programs, 126 of them with
   `async` or `await`. Bring them in the form of `tests/CLAUDE.md`, with
   what the earlier compiler answers for each: a mark on the line of each
   error and warning, and no file of expected text.
5. The interfaces: every crate with its public types and signatures, no
   body, from `luminus_structures` up.
6. The bodies.
7. The model, from its review (Board file `f_otspzcv465`): a build in
   continuous integration that fails on a warning and on a name Rocq
   made, with the output of the assumption files held against a reference;
   the test that holds the tables of `model/README.md` against the library
   and the proofs, which the earlier compiler had
   (`lus_cli/tests/lus_cli/model.rs`); the litmus tests of the stronger
   `SeqCst` in `model/litmus/` with what `herd7` answers, and the cases
   of an update in place and of IRIW; the copy of gpfsl kept as a fork in
   git, since gpfsl has moved on the lines the copy changed. The backend
   emits the barriers of a `SequentialCell` on arm64 as machine code it
   writes itself, not as a `fence` LLVM may move a load across.

## Open

- Nothing proves that a program the checker accepts has a proof in the
  logic of the model. The model proves each `external` and that the logic
  is sound for the machine; the rules of the checker, the pairing of an
  `external` with its lemma and the lowering to the machine are trusted.
- Nothing proves that conversion ends with every rule the kernel has
  together: proofs that are one, an equality that computes by the head of
  a type, a `cast` that computes by two heads and is its value between
  types that convert, every `type` with indices, and quotients. The
  published proofs cover less. Pujet and Tabareau prove normalization and
  decidable conversion for an impredicative sort of propositions with an
  observational equality and `cast`, with the natural numbers alone and
  without cast on reflexivity (POPL 2023); with cast on reflexivity as a
  rule of conversion, again for the natural numbers, formalized in Agda,
  and they expect the other inductive types to add no difficulty, which
  is a conjecture (TOPLAS 2025, theorems 5.3 to 5.6). Their set model
  covers the whole scheme of inductive types for consistency, and
  canonicity is proved for types with no index. Quotients are implemented
  there and proved nowhere. Abel and Coquand's loop (LMCS 2020) needs an
  impredicative sort of propositions and a `cast` that is its value
  between convertible types; they leave open whether it needs the first.
  The language has no impredicative sort, the kernel reduces no term of a
  proposition, and the bound of the check refuses what does not end and
  accepts nothing at the bound. Read by session #866, whose report holds
  the places.
- A `cast` on a constructor of a `type` with an index waits unless the
  type the constructor gives converts with the type cast to, and a
  `match` on a cast that waits waits with it (`language/theory.md`,
  Indexed types). A closed program loses nothing, and in an open context
  a `match` on the proof gets what the cast would. A route nobody took,
  weighed in phase 12b from Pujet, Leray and Tabareau, "Observational
  Equality Meets CIC", TOPLAS 2025, sections 2.2, 4.2 and 7.4, read by
  session #873. There a constructor carries the equations of its indices
  as proofs, a cast on it casts those proofs, and what comes out is a
  normal form of its own, which they call unavoidable; a `match` on it
  computes only because their `match` refines nothing: its motive is
  over the index and the value, and the branch is cast along the
  equation. Here a branch is typed with the index defined in place, so
  taking it at an index that is only equal would ask the term to state
  each local the branch reads whose type names the index, each cast back
  along the equation, and the result cast forward; two casts on one
  constructor would need a rule that joins them, and a recursion would
  have to see through a cast constructor. That is a cost on every
  `match` on a `type` with an index, for a conversion that only an open
  context with an equation of indices asks. Their proofs of
  normalization cover the natural numbers.
- Nothing proves that the comparison of two equalities of types ends
  with the right answer where a `type` holds itself. The row of
  `Equal(List(A), List(B))` holds that equality again under the head, and
  conversion answers that a pair of equalities it meets inside its own
  rows is one (`luminus_kernel`, `convert.rs`, `compare_equalities`). The
  argument: every `Equal` is read by one rule, the rows are unfoldings,
  and two unfoldings that no finite depth tells apart are one, as two
  recursive types are compared. Recalled and not read: Amadio and
  Cardelli, "Subtyping recursive types", TOPLAS 1993. No program of
  `tests/` reaches the answer: two such equalities that differ as written
  and agree by their rows were not found.
- The row of two applications of one `type` is the equality of the types
  of the fields of each constructor, never of the parameters. A `type`
  stands at the level of its fields, so a former made injective in a
  parameter through a field stands above that parameter, which is what
  keeps the diagonal of Hur's paradox out with the classical module
  imported (recalled, not read: Hur, "Agda with the excluded middle is
  inconsistent?", 2010). No published proof covers the rule with every
  `type` the kernel admits.
- What phase 11b left:
  - What an `Equal` stands for is found again at each opening. A row
    holds telescopes whose frames an opening fills, and depends on which
    side is written with a constructor, which a refinement changes: what
    is kept would be forgotten with each refinement and wrapped again at
    each opening. No count shows the openings repeating.
  - The branch of every other constructor, `_ { }`, has no hypothesis:
    `syntax.md` gives a row reached on two paths the fact that the
    scrutinee is none of the earlier rows made only of constructors.
    The kernel's part is one erased name of the default branch for each
    constructor that has a branch of its own, of type `function (fields,
    Equal(scrutinee, .C(fields))) -> Empty`, stated in the term as the
    other hypotheses are; the fact of a row is then a function the
    elaborator writes from those on its path. It is for phase 19, whose
    decided equality is what reads a disequality of constructors, with
    the row checked once (phase 16).
  - The cast inserted at equal types is written over an argument that is
    a variable or a value that waits. Two arguments that are both written
    with constructors, as `.Successor(n)` and `.Successor(m)` with
    `Equal(n, m)` in scope, are the mismatch: the proof is of their
    fields, and decided equality (phase 19) is what reads through.
  - A cast that waits between two function types is compared with
    another value that waits by calling both; no program reaches it.
  - A parameter with a default that the result of a constructor leaves
    out is read as repeated; where unification would find another value
    for it, the rule of a constructor refuses a valid program.
- What phase 11a left, of the rules of computation:
  - Nothing proves that conversion ends once rules are read together
    with unfolding, a `match` and a call of a function. The path order
    ends the rules alone, with a definition above those whose body is
    written before; the published combinations of first-order rules with
    a typed calculus (recalled, not read: Breazu-Tannen and Gallier 1989,
    Okada 1989, Blanqui's calculus of algebraic constructions 2005) do
    not cover definitions by structural recursion as the kernel has
    them. The bound of a check refuses what does not end.
  - Nothing proves that the values a match binds have the types the
    lemma states for its parameters. The call is compared with the left
    side at those values, and a member a value is written with is
    compared with the one the left side names, levels included; that
    this is enough for every left side is the question of Blanqui, "Type
    safety of rewrite rules in dependent types" (abstract read).
  - A right side that is not first order, as the fusion of two `map`s,
    whose right side holds a function, is refused as not shown to end:
    the order would be the higher-order path order (recalled, not read:
    Jouannaud and Rubio).
  - A critical pair is joined by conversion as it stands, and a
    parameter is split once: a rule whose pair joins only by another
    order of reading, or only after a field of a constructor is split,
    is refused.
  - A block reads a lemma at one mention, so at one choice of its
    levels: a block that reads one rule at two levels makes them one,
    which may close a cycle of levels (LUS2006) where two mentions would
    not.
  - The block states the rules its elaboration read. A rule that only
    the kernel's driver over the frozen block would read is then not
    stated, and the block is refused by the kernel (LUS7001); none was
    found.
  - What a rule reads a call as is found again each time the call is
    opened: no count shows it repeating.
- What phase 12 left, of modules:
  - A rule of computation is stated in the file of the head of its left
    side (`language/theory.md`), so a program cannot state a rule about
    a definition of a module it does not own. The wider rule to look at
    if programs ask for it: a rule on a head of another module whose
    left side names a definition, a type or a constructor of the
    stating module, as Rust lets an instance of a foreign trait stand
    on a local type. It is not free. Two modules that do not reach each
    other can each state such a rule on one head, `f(.A(x), y)` in one
    and `f(x, .B(y))` in the other, and the two left sides unify at
    `f(.A(x), .B(y))` in a third module that reaches both: that pair is
    checked by neither lemma, so it would have to be checked where the
    two meet, at an import, where nobody can change either rule. The
    rules in force in a file would also be a union over the modules it
    reaches, which is no longer a lookup by the head. Agda takes the
    rules of every module imported and checks confluence against the
    imported module's own rules alone (`Interaction/Imports.hs`,
    `mergeInterface`; issue #8273).
  - A field path through a private constructor is refused where the
    class of the field is not known, as a field of a type parameter
    (LUS4022): at an instance where the field is copied it is a valid
    program the compiler refuses. The exact rule is the search's
    (phase 24).
  - Nothing of visibility is checked by the kernel
    (`compiler/architecture.md`, Modules), so that a private
    constructor stays private rests on the elaborator's lookup.
- Universe levels are checked for every program a file can write but one
  kind: the levels of the program, which the type of a cell of static
  memory names, wait for the phase that makes cells
  ([levels.md](levels.md)).
- Typing is shared in full between kernel and elaborator for the rules of
  block 1, for the classes and the count of uses, and for the rule of a
  call with implicit binders and defaults (`compiler/architecture.md`, Who
  runs the rules, A call, Classes and the count of uses). Whether it holds
  for the rules to come is shown by each. It holds for the refinement of
  a `match`: the unification of indices is one rule both runs take
  (`luminus_kernel`, `unify.rs`, `matching.rs`).
- A row of a `match` reached on two paths is checked on each, where
  `syntax.md` asks one body checked once with its names as variables:
  the body once for each leaf that takes it, exponential for or-patterns
  over many places. The statement it needs exists: the join point
  (`luminus_kernel`, `join.rs`), which `loop` and local recursion use.
  What is left, for the second session of phase 16, is binding it in
  front of the `match` before the tree is walked, the statement
  reserved in front (below), and calling it at each leaf with the
  names of the row. Its body may read the locals around it, since nothing closes over
  them; the count logs the body once, skipped where it stands, and
  replays it at each call (`count.rs`, `Splice`); its name where no call
  stands is an erased function used where it runs. Evaluation,
  conversion and freeze read it as the function it is. Sources: the join
  point of Maurer, Downen, Ariola and Peyton Jones, "Compiling without
  continuations", PLDI 2017 (rules JBIND and JUMP: the body is typed
  under the context around it and the parameters, a jump is saturated);
  OCaml `Lstaticcatch` and `Lstaticraise` (`lambda/matching.ml`,
  `precompile_or`: the variables of an or-pattern are the parameters of
  the handler); GHC `Lint.hs`, `varCallSiteUsage` (each jump is charged
  what the body uses of the linear variables around it); read by
  session #874. What stands in the way in the elaborator: the statement
  is bound in front of a `match` whose branches are being written, and a
  branch written before it holds the variables around the `match` by
  their distance, so the statement has to be reserved before the tree is
  walked, when it is not yet known which rows two leaves take. A binding
  whose pattern has sides is read once already, through a tuple
  (`rows.rs`, `bind_sides`); with `else` it is not read (LUS9003), since
  its sides go on with the block and its exits leave it.
- A path is not refined as it stands (`language/syntax.md`,
  Refinement): `match pair.first` learns of `pair.first` in the type
  expected and through the casts of equal types, and a type that
  computes on it, `F(pair.first)`, stays stuck in the branch. The same
  holds of the pattern nested on the name, `.(first = .Zero)`: a
  statement that opens a record gives each name the field of the value
  for its value (`luminus_kernel`, `typing.rs`, `open_statement`), so the
  name is no variable a branch can define. What it asks, for phase 23
  with the paths of a record: where the value opened is a variable with
  no value, the names are variables and the variable is defined as its
  constructor over them to the end of the sequence, as a statement that
  takes a value apart defines what its unification solved; a scrutinee
  that is fields of records from a name is then the nested pattern on
  the name.
- What is read after a part that writes is found off the syntax, on
  the way out of the part (`luminus_elaborator`, `loops.rs`,
  `read_after`): a name written later on that way, or handed on by a
  part or a loop around it. A name the program reads only through a
  path the syntax does not show, as a jump of a loop around it whose
  name is not written after the part, is not handed out, and a loop
  whose body never leaves is counted as leaving (`tests/meetings/
  waits.txt`, phase 16b).
- While the sequence that binds it is typed, a join point's name is a
  variable (`join.rs`): a value a loop gives does not compute in a type
  written after it in the same block, where the theory would unfold the
  call on closed arguments. An evaluated sequence opens it. Giving the
  name its head while the sequence is typed asks the head of a
  sequence not yet written.
- A `match` on a value in the program runs where a value nothing keeps
  flows (`count.rs`, `taken`), as a call there does: a binding of a
  proposition that is not written `ghost` and takes a value used once
  apart uses it. Whether the class of the binder (ghost) or what runs
  decides there is read from `syntax.md`, Blocks, as "runs once and is
  counted once, at the class of the binder"; the count takes what runs.
- A part whose walk waited on an unknown, and which gives a new value
  once it is walked, is refused (LUS2002) unless it is the whole value of
  the statement still in work: terms were written around where it stood,
  so no statement can be bound in front of it, and a statement that ended
  bound its name as the value of the call (`luminus_elaborator`,
  `walk.rs`, `front.rs`; `tests/elaboration/order.lus`). It is a valid
  program the compiler refuses. What it asks is a statement reserved in
  front when the walk is kept, whose kind is decided when the walk is
  taken up: nothing can have opened the value of an unknown that has
  none. It is the reservation a row checked once asks (below), and a
  `type` in a block asks it too, as a member written over the locals it
  mentions; the three are phase 16's, with the function written in a
  body.
- A block is elaborated a second time where a rule read the value of a
  call of a member that the block's answer makes an action
  (`luminus_elaborator`, `actions.rs`). A value that waits on the answer,
  as a comparison waits on an unknown, would keep it to one pass; it
  needs statements kept open to the end of their block.
- The class of a `type` that mentions itself at other arguments that
  are values, as `V(n)` holding `V(.Successor(n))`, is expanded until
  the bound of the check and then refused, never accepted, and reaching
  the bound takes minutes. Whether every field of such a chain shares a
  class is not decidable; a finite rule that accepts the chains programs
  write was not looked for. A mention at types of one known class adds
  nothing (`luminus_kernel`, `class.rs`).
- A block is written again where a rule branched on the kind of a
  function type that read a `type` of the block which lacked
  constructors, and the kind rose once they were all there: a call
  through such a function type, or a function written against it, in a
  cycle with a `type` declared ahead. The rule leans on the least kind
  (`luminus_kernel`, `count.rs`, `kind_read`); waiting in its place
  asks a walk kept across statements, which is the statement reserved
  in front (phase 16). No program of `tests/` has it: the one cycle of
  that shape tried is refused by the kernel as `Undeclared` (LUS7001),
  a defect of its own, a `type` declared ahead with two functions the
  type mentions back through one of them.
- The count of uses of a body that is of the block of a `type` and is
  written before the type's constructors reads the class the
  constructors so far give. A body the type does not mention back is a
  block of its own after the type, so this asks a type that reaches the
  body through its fields; none was written. The kernel counts with the
  whole type and would refuse what the elaborator let through.
- Termination is argued on paper only: that the order of pieces is well
  founded for every `type` the kernel admits, a piece applied included,
  and that a block typed with the definitions of an open cycle opaque
  has a model once the lists are checked.
- A recursion the lists do not show writes a fuel: one that goes down by
  several parameters together (a swap of two lists), by what a call
  gives back, or through a parameter of a lambda given to another
  function. A list of sets of parameters compared as multisets would
  take the first, and a summary "this binder is called only on pieces of
  that one" the last; with either, finding the lists is no longer one
  column fixed by one choice.
- Which shortcuts of evaluation enter the rules, where each is trusted.
  In the rules: the skip on one object, the pairs found equal, two calls of
  one definition tried as written, the higher definition opened first, and
  the type found for a term in an environment. Not in them: pairs found
  different, and the value of a definition's body kept across its
  mentions. The rest is to be argued one by one. What is measured: with
  the kept answers, the step of a function computed in binary, the test
  of two proofs before either opens and the neutrals kept as stuck all
  off (`Shortcuts`), every program of `tests/` and every block the oracle
  admits answers the same; the switch for computing first turned off the
  arithmetic of conversion too, which is a rule.
- Whether the kernel's walk can leave the path of a check, to run apart
  from the elaboration or later. It is the only thing that has refused a
  block the elaborator accepted (LUS7001), and what it caught, by cause,
  is the measure. Eight causes in all, each one term the elaborator wrote
  that the kernel's walk types otherwise, all found by programs:
  - fixed: a solution of an unknown written with no type, so a function
    stood where none was expected (`FunctionUnexpected`, `91bf00b`); a
    new value named in front of a sequence inside an expression
    (`NewValueInsideExpression`, `21123c0`); data taken out of a proof in
    a block, judged against the wrong type, a soundness hole the
    elaborator alone let through (`DataOutOfProof`, `21b4ffa`); a use
    the elaborator logged otherwise than the kernel (a fault of the
    count, `9f1bd65`); a type written back with a kind its rule would
    not find (`Kind`, `448d52a`);
  - open, owed to phases 14 and 16 (`tests/meetings/waits.txt`, and
    `phases.md`): a lambda whose walk waited, given to a call as the
    value of a statement (`Mismatch`); a call of a member not decided
    yet, named in front inside a tuple (`NewValueInsideExpression`,
    shown by every pair of rewrites only); a hypothesis the kernel does
    not find on a recursion through unknowns (`FieldCount`).
  The oracle shows the kernel alone refuses every one of about 26,000
  wrong blocks; none of the eight is a check the elaborator made and the
  kernel lacked. So far the kernel's walk is where the elaborator's
  mistakes are seen, and three are open: moving it off the path would
  move those to a later report.
- A walk that nests as a term or a value nests costs a frame of the
  thread's stack a level, on a stack that grows: 3.5 to 21 kilobytes in
  a build that is not optimized, about a third optimized, against the
  few bytes a level of the machine of evaluation takes. A list written
  as a million nested constructors is so checked in gigabytes, and
  refused past `Limits::stack`. A list written as one literal is one node
  of n parts, walked by a loop: a million items are checked on a stack
  that does not grow. An array is the same node once arrays are values
  (phase 22); conversion as a work list of pairs would do the same for a
  value nested through a field that is not its last.
- The cache: hashing modulo alpha equivalence, sharing of equal terms,
  the orchestrator. What the user asked and what was measured is in
  [cache.md](cache.md); the design is to be made from it. What exists:
  a frozen block holds each structure once with its sites beside it
  (`luminus_terms`, `share.rs`), which is the skeleton for sites, with
  names still in the binders; each block is admitted by the kernel where
  it is elaborated; `check` orders the work by module and by block, the
  modules of one height at the same time; and each block gives what it
  read of the others: the parts of members, and the names it looked up
  in other modules. Not there: blocks of one file elaborated at the same
  time, and a record taken in place of an elaboration.
- A value made after a checkpoint of the region is not used after its
  rollback, and no type says so: a value is an index, and one kept past
  a rollback names whatever is made next. A collection moves nothing a
  checkpoint can name, since a checkpoint is taken outside a run of the
  machine; typing the rest asks a brand on every value.
- A term is not written in a message: the value unification would give
  in LUS2021, the two sides of a mismatch, a definition behind its
  module (`language/errors.md`, Terms). One printer serves them and
  `luminus dump core` (phase 33).
- Outside libraries beyond BLAKE3 and SQLite.
- The carried type of a loop's token opens parts by first-order
  generalization over heads, so the `Effects` stays a named exception: its
  invariant `append(did, t)` needs generalization modulo the unit and
  associativity of `append`, which is finitary, not unitary (Cerna and
  Kutsia 2020, in the survey below). A declaration on a type former, "this
  index grows by this function, with these laws", would make it general and
  would also serve the `items` of an `ArrayList`, which grows by
  `with_last`. It costs a form of declaration and a finder of `did` over the
  declared function; worth it when a second former needs it.
- The join of a `match` (`syntax.md`, `match`) still names an access and the
  `Effects`. Where its scrutinee is not a variable it could open the parts that
  differ as a loop does, for every token.
- The search chooses a candidate by its address for a list of formers of the
  library (`tokens.md`). A loop's choice of the token that comes back is
  general; the search's could be the same.

## Sources read

- How other provers split kernel and elaborator (Rocq, Lean 2 to 4, HOL
  Light, Isabelle, Matita, Andromeda): Board file `f_2omoytux5l`.
- Unknowns and unification. Read at the source: smalltt, `README.md`
  (metas as closed functions over the scope, "linear in the size of the
  local scope"; the three states of unification; a solution quoted with no
  definition unfolded); Lean 4, `src/Lean/MetavarContext.lean`, the module
  comment and `MetavarDecl` (an unknown with its local context, `?m := ?n
  xs` where a binder is abstracted); the earlier compiler's
  `lus_core/src/meta.rs` (an unknown that refers to a shared scope).
  Recalled, not read: Nanevski, Pfenning and Pientka, "Contextual modal
  type theory", 2008; Abel and Pientka, "Higher-order dynamic pattern
  unification", TLCA 2011; Gundry and McBride, "A tutorial implementation
  of dynamic pattern unification"; Agda's constraints and blockers; Rocq's
  `evar_map`; Mokhov, Mitchell and Peyton Jones, "Build systems à la
  carte"; salsa and rustc's queries.
- Universe levels. Read at the source: Rocq `kernel/loop_checking.ml`
  and `.mli` on the branch of PR #22721 (the model of values, the forward
  inference of `check_canset`, `entails`, the elimination of
  `eliminate_can`), the text of PR #22721 and #22571, and
  `dev/doc/universes.md` (minimization by variance); Lean 4
  `src/kernel/level.cpp` (`is_geq`, `normalize`) and `type_checker.cpp`
  (`infer_constant`, the levels of two constants in
  `lazy_delta_reduction_step`); the earlier compiler's
  `docs/scratchpad/levels/README.md` on `levels/lazy` and
  `scale/math_corpus.py` on `bench/scale`. Abstract only: Bezem and
  Coquand, "Loop-checking and the uniform word problem for
  join-semilattices with an inflationary endomorphism", TCS 2022; Sozeau
  and Bezem, "Algebraic Universes and Variances For All", TYPES 2025.
  Recalled, not read: Harper and Pollack, "Type checking with universes",
  1991; Sozeau and Tabareau, "Universe polymorphism in Coq", ITP 2014;
  Cotton and Maler, "Fast and flexible difference constraint propagation
  for DPLL(T)", SAT 2006; Cormen, Leiserson, Rivest and Stein, section
  24.4 (a feasible potential shows no negative cycle); Bender, Fineman,
  Gilbert and Tarjan on incremental cycle detection; Agda's level
  solver.
- Inductive types and `match`. Read at the source: the earlier
  compiler's `lus_core/index_unify.rs` and the heads of
  `lus_kernel/matching.rs` and `positivity.rs` (a trace of the steps
  that the kernel replays, and the same logic twice); Lean 4
  `src/kernel/inductive.cpp` (`is_valid_ind_app`, no type being declared
  in an index, issue #2125); Agda `TypeChecking/Telescope.hs`
  (`instantiateTelescope`: a variable is not solved with a term whose
  variables depend on it). Read by sessions #862 and #863, whose reports
  hold the places: Cockx, Devriese and Piessens, "Unifiers as
  equivalences", ICFP 2016; Cockx and Abel, "Elaborating dependent
  (co)pattern matching", ICFP 2018; Cockx's thesis, chapters 2 and 3;
  Agda `Rules/LHS/Unify.hs` and `Positivity.hs`; Lean 4
  `Meta/Match/Match.lean` and the PRs #8037, #9951, #10823 on what a
  `match` compiled to `casesOn` costs; Rocq `kernel/typeops.ml`,
  `indtypes.ml` and `dev/doc/case-repr.md`; the Equations paper, ICFP
  2019; Maranget, "Compiling pattern matching to good decision trees",
  2008, and "Warnings for pattern matching", 2007;
  `rustc_pattern_analysis`. Recalled, not read: Goguen, McBride and
  McKinna, "Eliminating dependent pattern matching", 2006; Dybjer,
  "Inductive families", 1994.
- Termination. Read, each through a fetch that quotes it: Agda
  `TypeChecking/Reduce.hs`, `unfoldDefinitionStep` (a function whose
  termination is not confirmed unfolds: the guard is commented out; one
  that failed the check does not); Lean 4
  `Elab/PreDefinition/WF/GuessLex.lean` (one measure for each function of
  a cycle, the combinations bounded at 32, a rank for each function, the
  greedy choice of a column); Rocq `kernel/inductive.ml` (the size a
  variable has, a nested `fix` given a strict argument, reduction inside
  the guard). Read: the head of the earlier compiler's
  `lus_kernel/ending.rs`, and Board file `f_tbycm6t13a`, points 2, 5 and
  10. Abstract only: C. S. Lee, "Program termination analysis in
  polynomial time", GPCE 2002 (graphs where an argument comes from one
  parameter at most). Recalled, not read: Lee, Jones and Ben-Amram, "The
  size-change principle for program termination", POPL 2001; Bulwahn,
  Krauss and Nipkow, "Finding lexicographic orders for termination
  proofs in Isabelle/HOL", TPHOLs 2007; Abel and Altenkirch's `foetus`
  and Abel's sized types; Ben-Amram and Codish on SCNP, TACAS 2008;
  Dafny's and F*'s `decreases`; Tarjan 1972; the Rocq guard and
  propositional extensionality.
- A loop's carried tokens. Read at the source: Verus
  `source/vir/src/sst_to_air.rs` (a loop havocs its modified variables and
  assumes only their type invariants; `loop_isolation` keeps the loop's
  query apart from the function's) and its guide on `while`; Rondon,
  Kawaguchi and Jhala, "Liquid Types", PLDI 2008 (templates from the shape
  of the types, a least fixpoint that only weakens, the same answer in any
  order); Balabonski, Pottier and Protzenko, "The Design and Formalization
  of Mezzo", TOPLAS 2016, section on the join (no principal join with
  tokens used once; a heuristic choice and a warning; no loops, only
  annotated tail recursion); RFC 2094 (NLL: lifetimes grow by fixed-point
  iteration, types at a loop head are fixed); Cerna and Kutsia,
  "Anti-unification and generalization: a survey", IJCAI 2023, arXiv
  2302.00277 (first-order lgg unique, Plotkin and Reynolds 1970, Huet 1976;
  modulo A, U, AU finitary; modulo beta and eta nullary; Pfenning 1991 for
  patterns in the calculus of constructions). Recalled, not read: Flanagan
  and Leino, "Houdini", FME 2001 (drop candidates until inductive), the
  source of following a written variable; Bourdoncle, "Efficient chaotic
  iteration strategies with widenings", 1993 (an inner component kept
  between rounds of the outer one), the source of the cost of nested loops.
- Conversion and equality. Read by sessions #866 and #867, whose
  reports hold the places and the quotes, and by no one else: Pujet and
  Tabareau, "Observational equality: now for good", POPL 2022 (the rules
  of `cast` and of the equality by the head of a type, a `cast` between
  two heads as a neutral, quotients); "Impredicative observational
  equality", POPL 2023; "Observational Equality Meets CIC", TOPLAS 2025
  (cast on reflexivity as a rule of conversion, fording of indices, what
  the proofs cover); Abel and Coquand, "Failure of normalization in
  impredicative type theory with proof-irrelevant propositional
  equality", LMCS 2020; Gilbert, Cockx, Sozeau and Tabareau, "Definitional
  proof-irrelevance without K", POPL 2019 (which propositions are taken
  apart into data, marks against inferring a type); Altenkirch, McBride
  and Swierstra, "Observational equality, now!", 2007; Lean 4
  `src/kernel/type_checker.cpp` (`is_def_eq_proof_irrel` before any
  reduction since PR #15103, `is_def_eq_unit_like`, `try_eta_struct`) and
  `quot.cpp`; Rocq `kernel/conversion.ml`, `cClosure.ml` and
  `relevanceops.ml` (a mark read at the head, `FIrrelevant`,
  `case_inversion`), and the observational branch (cast on reflexivity by
  a rule that calls conversion); Agda `TypeChecking/Conversion.hs`. Read
  at the source: the heads of the earlier compiler's `lus_kernel/conv.rs`
  and `equality.rs`, and its review, Board file `f_qguakz4i0q`.
- Modules. Read at the source: the earlier compiler's
  `lus_elab/graph.rs` (the graph read again to a fixpoint, since a
  pattern on a module hid a root only where its entry stood), its
  `tests/modules`, and `docs/rationale.md`, 2.9 and what it says of
  private constructors. Read, each through a fetch that quotes it: Zig
  `src/Zcu.zig` and `src/InternPool.zig` (`Namespace` as two maps of
  declarations by name; the dependencies of incremental compilation,
  `namespace_name`: "the (non-)existence of some name in a namespace");
  `rustc_resolve` `lib.rs` and `ident.rs` (ribs; the tables of another
  crate "not populated until accessed"; `visit_scopes`, with the
  standard prelude a module looked in last); OCaml
  `typing/persistent_env.ml` (an interface read at the first lookup of
  its name, digests of the interfaces imported); Lean 4
  `PrivateName.lean` and `ConstMap.lean` (private names mangled with
  their module, imported constants in per-file tries); Agda's manual,
  "Rewriting" (rules imported transitively, for subject reduction),
  `Interaction/Imports.hs` and PR #7934. Summary only: Rocq's manual on
  rewrite rules and modules; Lean's `finalizeImport`. Recalled, not
  read: Rossberg, "1ML", ICFP 2015; Mokhov, Mitchell and Peyton Jones,
  "Build systems à la carte"; Rust's orphan rule; Tarjan 1972.
- Rules of computation. Read at the source: the earlier compiler's
  `lus_kernel/rewrite.rs`, `lus_core/rewrite.rs`, `lus_elab/rewrite.rs`
  and its rationale (one split of one parameter; overlaps refused; a
  left side that holds its own head not asked); Lean 4
  `Meta/DiscrTree/Main.lean` (the arity on each key, the edge of a
  variable always tried, children in a sorted array); Dedukti
  `kernel/dtree.mli` (a tree of switches on the stack of arguments).
  Read, each through a fetch that quotes it: Agda's manual, "Rewriting"
  (a rule fires only on a term otherwise neutral; confluence by the
  triangle property; termination not checked; the rules of a module
  imported with it); Rocq's manual, "User-defined rewrite rules"
  (neither confluence nor termination checked; type preservation left
  to the user). Abstract only: Blanqui, "Type safety of rewrite rules in
  dependent types", FSCD 2020. Recalled, not read: Cockx, Tabareau and
  Winterhalter, "The taming of the rew", POPL 2021; Knuth and Bendix
  1970; Newman 1942; Dershowitz, "Orderings for term-rewriting
  systems", 1982; CeTA; Robinson 1965; Bagwell, "Ideal hash trees",
  2001; Maranget 2008.
- Prompting Claude Fable 5.2:
  https://platform.claude.com/docs/en/build-with-claude/prompt-engineering/prompting-claude-fable-5-2
- The components of agent memory:
  https://www.anthropic.com/research/components-of-agent-memory
