# Foundation

The round that takes the repository from its layout to a compiler that
checks every Luminus file here. This file holds what is settled and not
built yet, and what is open.

## Settled, not built

- What is kept from before the compiler is `language/`, the library, the
  examples and the tests.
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
3. The interfaces: every crate with its public types and signatures, no
   body, from `luminus_structures` up.
4. The bodies.
5. The model, from its review (Board file `f_otspzcv465`): a build in
   continuous integration that fails on a warning and on a name Rocq
   made, with the output of the assumption files held against a reference;
   the test that holds the tables of `model/README.md` against the library
   and the proofs; the litmus tests of the stronger
   `SeqCst` in `model/litmus/` with what `herd7` answers, and the cases
   of an update in place and of IRIW; the copy of gpfsl kept as a fork in
   git, since gpfsl has moved on the lines the copy changed. The backend
   emits the barriers of a `SequentialCell` on arm64 as machine code it
   writes itself, not as a `fence` LLVM may move a load across.

## Open

- A pair of numbers the closure asks the arithmetic of (`equality.rs`,
  `numbers_equal`) is a quiet goal of its own, whose arithmetic matches
  the rules with a condition again over a closure of its own; the
  closure in work could answer it from the problem it already shares.
- The proofs of the conditions of every instance, and of every equation
  the closure states from one, stand in the proof whether its
  certificate reads them or not (`conditional.rs`, `Steps::proof_placed`).
- Where the closure of a goal of arithmetic stops at the budget
  `merges`, the driver goes on to the closure's own decider and to cases,
  which spend the budget `steps` before the goal is refused: a chain of 16
  calls with a match for each instance took 95 seconds to say so.
- A message of a constant stuck where the checker's memory is names the
  stuck value `_`: the printer cannot write a value that names a variable
  of the checker's run (`printer.rs`, `printed`, which gives up whole).

- A tuple whose type no binding states, in a branch of a `match`, is
  walked when its type is known (`walk.rs`, `take_up_alone`) under a
  closed front, so a read in it whose token needs a cut is LUS2002 ("a
  move the checker cannot write here"): `got = match b { .No { (first =
  0, second = 0) } .Yes { (first = p.left, second = p.right) } };` with
  `p` a `Pointer` of a record and its access in scope. With the type
  stated on `got` it passes. The cause: the tuple waits as a
  `Step::Check`, which reserves no statement, and it is taken up where
  the statement ends, after the body of its branch ended and the meeting
  of the branches decided the tokens each end leaves. The cut
  (`pieces.rs`, `cut`) is a statement in front of the statement in work
  and its pieces are tokens of the branch, so no place is left to write
  it. The fix needs the end of a front (`front::body`, `Writing::finish`)
  to be an end where a walk that stood in it chooses, as the end of a
  statement is (`walk::chooses`), before the meeting reads the tokens.
  Its cost: a tuple then takes its own type at the end of its branch, so
  a later part of the statement that would have given it a dependent
  tuple type or a some-type no longer can. Not small: it changes which
  programs pass.
- A part read where nothing is counted and a part read where it stands
  are one type (`Typed`), so nothing refuses an operand of a move
  written by the erased reading, which the checker then does not count
  and the kernel does (LUS7001 until unit 26d). Two programs hold it
  (`tests/traits/fractional_defined.lus`, `tests/tokens/erased_content.lus`);
  a type of its own for a part read erased would, across the eighty
  callers of `written_typed`.
- The same kind, three more times in unit 34: a part made for its value
  alone and left to no rule (`equal_of_role`), a value solved for a binder
  left out at a position held `tracked` (`apart` of `memory.lus`), a lambda
  that captures `x: T` of a `T` not known capturable. The kernel judges
  what the term holds; the checker judges what it walked and logged, so
  what is in the term and in no walked part is judged by the kernel alone
  (LUS7001, a defect said where a rule of the language is broken). The
  checker reporting the faults of the kernel's replay of the frozen block,
  each at its place, in place of its own log, would refuse the kind. Two
  programs still show it, each LUS7001 where LUS4028 or LUS4002 is owed:
  `f = function (T: Type, x: T, a: List(T), b: List(T), same: a == b) ->
  List.Prepend(x, a) == List.Prepend(x, b) { congruence(function (rest) {
  List.Prepend(x, rest) }, same) };` and, with `external look: tracked
  function (T: linear Type = _, at: Pointer(T), x: Content(T) = _, access:
  Access(at, x)) -> (access: Access(at, x));`, a tracked function over an
  `Array(T, 2)` of a linear `T` that cuts it at 1 and calls `look(at =
  at_offset(at, 0), access = one)`.
- The number of the format of a block's bytes (`FORMAT`, `luminus_terms`
  `bytes.rs`) is raised by hand, and two units that each raise it to the
  same number merge with no conflict (units 33 and 26b both wrote 3).
  A number made from what the format is, or a test that fails where the
  bytes of a kept block changed and the number did not, would refuse it.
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
  a `match` on the proof gets what the cast would: the program is
  `tests/equality/casts_open.lus`, where `.Reflexivity` as it stands is
  refused and the same through the proof is accepted. So no program the
  theory allows is unwritable for it, and phase 19 kept the rule. A route nobody took,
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
  - A cast that waits between two function types is compared with
    another value that waits by calling both
    (`tests/equality/casts_open.lus`).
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
- A row of a `match` reached on two paths has one body, a join point
  bound in front before the tree is written (`luminus_elaborator`,
  `rows.rs`); an or-pattern in a binding with `else` is a label whose
  body is the rest of the block. The hypothesis that a row's path is none of the
  earlier rows made only of constructors is phase 19's.
- What is read after a part that writes is found off the syntax, on
  the way out of the part (`luminus_elaborator`, `writes.rs`,
  `read_after`): a name written later on that way, or handed on by a
  part or a loop around it. A name the program reads only through a
  path the syntax does not show, as a jump of a loop around it whose
  name is not written after the part, is not handed out. A loop whose
  body never gets to its end never comes back (`count.rs`, `JoinEnds`).
- While the sequence that binds it is typed, a join point's name is a
  variable (`join.rs`): a value a loop gives does not compute in a type
  written after it in the same block, where the theory would unfold the
  call on closed arguments. An evaluated sequence opens it. Giving the
  name its head while the sequence is typed asks the head of a
  sequence not yet written.
- A call or a `match` whose walk waits where code runs has a statement
  reserved in front (`luminus_elaborator`, `walk.rs`, `front.rs`), which
  binds a new value once the walk gives one, while its sequence is open.
  One taken up after its sequence ended is still refused (LUS2002,
  `late` in `tests/elaboration/order.lus`): the sequence is the body of a
  function, and a call given that function already read what it runs
  for its own verdict. That verdict has to lean on the reservation as it
  leans on a member not decided yet, which is the wait to the end of the
  block (phase 16c).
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
  - fixed in phase 16, which emptied `tests/meetings/waits.txt`: a lambda whose walk waited, given to a call as the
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
- A part asked as a closed fraction against a part held that is no number,
  `keep(p = 2/3)` with `h: Access(at, v, part = p)`, passes the budget of
  the arithmetic (LUS9002) where it is short (LUS4019). Not the cause of
  `memory/aligned.lus` (the equalities now cut before a split, and this
  passes the budget all the same): its problem holds fourteen guarded
  facts and ten products of up to three factors, from the reading of
  `2/3` as a quotient of parts.
- The search chooses a candidate by its address for a list of formers of the
  library (`tokens.md`). A loop's choice of the token that comes back is
  general; the search's could be the same.
- Whether the search for tokens can read what a path used from the count
  rather than an account of its own (`tokens/index.rs`). It asks what a
  path used inside a statement not finished, where some parts are walked
  before the rule that places them takes them: the value of an inner
  block, a part bound in front, a scrutinee the rows take. Placing each
  where it is walked binds it in front whatever its rule decides, a
  binder the program did not write. Such a binder runs only where what it
  binds is in the program (`language/values.md`, What runs), so the
  LUS6002 that `inductive/unbound.lus` gave under
  `under-match+called-function` no longer stands in the way.
  `wip/writing-part-opened-first` and `wip/search-reads-the-count-ahead`
  hold what was built toward it: the writing part opened before its
  walk, and a reading of the count ahead of the engine, which agreed on
  every program as written and parted on ten checks of the meetings.
- What the round on the kernel's shape left of the structure:
  - A comparison kept to wait (`Waits::Comparison`) holds the two types
    whole and is asked whole when woken; its pairs would be enough.
  - The places a cast goes along come from the cast's own walk of the
    two types (`casts.rs`, `differing`), not from the pairs conversion
    found apart, which carry no place in the type as written.
  - A rule logs an event where it enters a position (`EnterHeld`,
    `EnterResult`, `EnterConstant`, the placeholder of a subject), and
    the take of the part could write it, at about seventy places: a
    position and its part would be one event, and the placeholder that
    `take_subject` rewrites would go.
  - A read of the value of an open entry answers `Refusal::Stuck`, and
    each rule branches on it. A wait made where the value is read and
    carried by its type to the step that waits would make the branch one
    that cannot be forgotten.
  - A branch of cases refuted at closed values, and a failure that
    crosses an attempt inside a decision, still make their message
    under a quiet question.
- The test of meetings reads the library's names by their spelling
  (`luminus_cli/tests/meetings/features.rs`: `Quotient`, `Computes`,
  `Pointer`, `Access`, `layout`, `size`, `align`, `NoSize`, the traits);
  only the propositions moved to roles. Asking the run which declaration
  plays each role would let `tests/modules/roles/` play them under other
  names.
  - The oracle never tries an `OwnSort` mutant in place, so each is
    checked whole.
  - The tables of the region past 2^32 entries: a magnitude refuses
    where the table of words cannot index it (`State::magnitude`), but
    the other tables and the runs of values (`Region::reserve`) stop
    with a fault there, as `luminus_structures::Id` does. For them to
    refuse, each maker of a value answers a `Result`.
