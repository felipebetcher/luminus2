# Foundation

The round that takes the repository from its layout to a compiler that
checks every Luminus file here. This file holds what is settled and not
built yet, and what is open.

## Settled, not built

- No crate of the earlier compiler is kept. What is kept is `language/`,
  the library, the examples, the tests, and what that compiler answers for
  each program.
- The unifier stays in the elaborator: it is what the rules call where a
  comparison meets an unsolved unknown (`Run::flexible`).
- The kernel pass stays, on its own thread, as the one trusted point. The
  thread that runs it gives it its stack: the bound on how deep a check
  nests is a number of that thread (`Limits`).
- A value is written back as a term by the elaborator, which copies the
  site the value stands at. A site read under a mention is a path, and the
  block then holds a table from such a site to its parent and its inner
  site; a site stays a number, so no form changes.
- Only a rule gives a fact about levels.
- Levels: a mention writes one site; a level of the block mentioned is a
  path under the site, made only where a rule reads it. A site a declared
  type writes is a level of the block; a site only a body writes is an
  instance the kernel reads through.
- The facts about levels a definition needs are recorded by the
  elaborator's run of the rules and handed over with the definition. The
  kernel's run checks each fact it needs against them and makes none.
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
3. The codes of `language/errors.md` become data of `luminus_diagnostics`,
   and the file goes when that crate holds them.
4. `language/` against the earlier compiler: write each rule that code
   has and the document lacks.
5. The tests: the earlier repository has 4,141 programs, 126 of them with
   `async` or `await`. Bring them in the form of `tests/CLAUDE.md`, with
   what the earlier compiler answers for each.
6. The interfaces: every crate with its public types and signatures, no
   body, from `luminus_structures` up.
7. The bodies.
8. The model, from its review (Board file `f_otspzcv465`): a build in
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
- Typing shared in full between kernel and elaborator. Rocq and Matita
  share conversion and reduction; only Lean 2 shared the typer, and Lean 3
  left that design. What is shared now: evaluation, conversion, the
  telescope that takes the binders of a function type one at a time, the
  rules of a declaration, and typing over a finished term, each generic
  over who runs it. Whether an elaborator's walk over the source needs a
  rule beyond those is shown when it is written.
- Which shortcuts of evaluation enter the rules, where each is trusted.
  In the rules: the skip on one object, the pairs found equal, two calls of
  one definition tried as written, the higher definition opened first, and
  the type found for a term in an environment. Not in them: pairs found
  different, and the value of a definition's body kept across its
  mentions. The rest is to be argued one by one.
- A check nests on the stack of its thread, and refuses at a bound of
  depth where a deeper stack would go on. Evaluation and the comparison of
  last arguments loop; typing a term nested deeper than the bound, and
  comparing one, do not.
- The cache: hashing modulo alpha equivalence, sharing of equal terms, the
  skeleton, the orchestrator, the kernel in parallel. What the user asked
  and what was measured is in [cache.md](cache.md); the design is to be
  made from it.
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
- Universe levels: Bezem and Coquand, "Loop-checking and the uniform word
  problem for join-semilattices with an inflationary endomorphism", TCS
  2022; Rocq `kernel/loop_checking.ml` and PR #22721.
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
- Prompting Claude Fable 5.2:
  https://platform.claude.com/docs/en/build-with-claude/prompt-engineering/prompting-claude-fable-5-2
- The components of agent memory:
  https://www.anthropic.com/research/components-of-agent-memory
