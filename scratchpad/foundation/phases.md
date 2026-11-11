# Phases

The compiler is written one phase at a time, each by one session, in the
order below. Session #494 coordinates: it starts each session, agrees its
plan and reads what it built.

## How a phase runs

You are the session of one phase. The first message names it.

1. **Read.** `README.md`, `CLAUDE.md`, `compiler/architecture.md`,
   `scratchpad/foundation/README.md`, `cache.md` and `levels.md` beside it
   (what the user asked of the cache and of levels, and what was measured:
   hypotheses to weigh, not rules), the `CLAUDE.md` of each crate you touch
   and its public types, and the parts of `language/` your phase implements.
   `language/` is the specification. The earlier compiler is in
   `/Users/me/dev/luminus/compiler` (crates `lus_*`), for reading only: it
   shows what was tried and what it cost, and none of its code is kept. Its
   syntax and some of its rules are older than `language/`.
2. **Research** the best known way to do each part of the phase, wherever
   that is: papers, provers, compilers, databases, build systems, solvers,
   any code. Read the source or the paper itself for what you rely on. The
   pointers a phase gives are places to start, not the limit.
3. **Answer with a plan** and end your turn. The plan is short, about a
   hundred lines: the public types, the main functions, the algorithm of
   each part with its cost in time and in space and where it comes from,
   what you weighed against it, and how it joins the crates that exist and
   the phases to come. Say which of what you cite you read and which you
   only recalled. The plan states what you decided and why. It is not a
   list of questions: the coordinator reads it for a wrong direction, and
   answers "build" otherwise.
4. **Build**, then report in about forty lines: what exists now, what you
   decided on the way and why, what you left out and why, what the next
   phases should know.

**The decisions are yours.** This codebase is yours, and so is the design
of your phase. Where you have the argument, decide: a layout, an
algorithm, a name, a change to what an earlier phase built, a rule of
`language/` whose right reading is clear, a line of
`scratchpad/foundation/README.md`, `cache.md` or `levels.md` that what you
found shows to be worse. Write the decision and its reason where it
belongs and go on. Bring to the coordinator only what changes which
programs the language accepts with no clear right answer, or what
contradicts something the user said (`README.md`, `CLAUDE.md`, the "What
the user asked" parts of the notes). When the coordinator raises a point,
weigh it as you would your own: take it, or say why not and go on.

**Finish the phase.** Do not stop while work of the phase is still owed.
A status note is welcome, but carry on without waiting for an answer to
it. If you notice yourself offering to wait or asking whether to go on, go
on to the next part. An error, a timeout, a failing tool or an empty
result is an ordinary obstacle: find its cause and work through it. Stop
early only where the phase cannot move without the user, and say plainly
what is missing.

**Write for a reader who was not there.** The plan and the report are read
by someone who saw none of your tool calls. Put what matters first, in
whole plain sentences, with one name for each thing and no name you made
up during the work left unexplained.

You do the work yourself. For exploring code or for research you may start
Board sessions on Sonnet or Haiku (`start_session`), not in-process
agents: the user follows Board sessions. Check at the source what they
bring before you rely on it.

What is asked of the code:

- The best version found, above all for an algorithm whose cost grows, a
  data structure and a type that rules a wrong state out. No shortcut
  stands in for it, and no case is handled apart where a general rule
  covers it. A design is for every program that can be written; the
  library is evidence only.
- One implementation of each thing. Before writing a function, look for
  the one that already does it and widen it. Rename and reshape what
  exists whenever that leaves the whole simpler.
- The data structures are designed for the whole language, even where the
  phase implements a part of its rules.
- What `CLAUDE.md` says: whole words for names, time and space at the top
  of each algorithm with its source, the `CLAUDE.md` of a crate says what
  the crate is for, `compiler/architecture.md` what spans crates.
- A rule you find wrong, missing or ambiguous in `language/`: fix the text
  and list it in your report.
- When your phase builds what `scratchpad/foundation/README.md` lists as
  settled and not built, or closes what it lists as open, edit that file.

What is asked of the process:

- One build or one test run at a time on this machine; it has ten cores
  and other work runs on it. `cargo` is in `~/.cargo/bin`.
- Check lightly. While you iterate, run the one test that concerns the
  change. Before you report: `cargo build`, `cargo clippy` and `cargo fmt`
  clean over the workspace, and the tests of your phase pass.
- A test is a program and what the compiler must say of it
  (`tests/CLAUDE.md`). Before the compiler reads a program, a crate is
  tested by a few Rust tests through its public interface.
- Commit on the current branch, in commits that each say one change
  (Conventional Commits, with a body, no attribution lines). Do not push.
- Leave nothing behind that is not of use: no dead code, no file of notes
  outside `scratchpad/`.

## The phases

A phase is marked done here by the coordinator. The list after block 1 is
adjusted when block 1 closes.

### Block 1: the slice

From a `.lus` file to "the kernel accepted it", for functions, inductive
types and `match`. It settles how terms are held, how the rules are shared
by the kernel and the elaborator, and how a test runs.

1. Done. `luminus_structures`, `luminus_terms`, `luminus_kernel`: terms,
   values, evaluation, conversion and typing.
2. Done. `luminus_syntax`: the lexer and the parser of the whole grammar.
3. Done. `luminus_diagnostics`, `luminus_cli`, `tests/`: errors as data,
   and the runner of the tests.
4. `luminus_elaborator`: the slice from source to terms, on the kernel's
   rules, with unification.

What phase 1 leaves to those after it:

- The rules nest on the stack of the thread, about two kilobytes a level,
  and the bound on depth is 400 by default. A body of thousands of
  statements and a long chain are valid programs: where `Let` and blocks of
  statements come, a sequence goes by a loop and not by nesting, and the
  thread that runs a check gets a stack and a bound sized for what is left.
- A value made after a checkpoint is not used after its rollback, and
  nothing checks that yet.
- Block 2: two `match`es that wait are compared more coarsely than
  `theory.md` says; a constructor with indices is refused; the declared
  type of a member mentions only the members before it; `Run` has no door
  for a fact about levels yet, and a sort holds no level.

What phase 4 leaves to those after it:

- A new rule of typing is a method of `Check<R>` that is given the type of
  each part by its driver (`luminus_kernel`, `typing.rs`), with the
  kernel's walk over terms as its first driver. The default of a binder is
  still checked by the kernel's driver alone: it moves into the rule when
  the elaborator reads defaults.
- A call of a function written in place has no term the kernel can type,
  and is LUS9003 until a binding is a term.
- Block 2: the entries of a call and of a pattern go by name or by
  position by the class of the callee; until then both are read. The
  motive of a `match` is the type expected, whatever the scrutinee. A
  sort written back gets a new site, since a value holds no level. The
  variables a quote makes for the fields of a branch have a sort for a
  type, which no rule reads. A constructor with an index reaches the
  kernel and is LUS7001 (`tests/elaboration/kernel.lus`), which block 2
  turns into an accepted program.
- Block 3: an unknown read outside the environment of its scope waits
  (`luminus_elaborator`, `unify.rs`), and the rule of a call with implicit
  binders leans on solving it there. A rule that waits, other than a
  comparison, is "cannot infer" where it stands: postponing the walk of a
  node is one more kind of what waits on an unknown, and needs the scope
  kept as a chain, since the binders around the node may have closed. A
  sequence of statements is to be one form of many bindings, walked by a
  loop in the elaborator, the kernel, quote and freeze. The grouping into
  blocks reads tokens, so a local that hides a name of a cycle joins the
  cycle; the exact walk needs every binding form. A term in a message is
  not written yet.
- Block 7: `check` elaborates the blocks of a file in order and the files
  at the same time. A queue of the blocks whose mentions are ready, and a
  record taken in place of `elaborate`, enter at that call;
  `Elaborated::reads` is what a record would hold.

### Block 2: the whole theory

`luminus_kernel`, `luminus_elaborator`, `luminus_structures`. Classes,
marks and the count of uses; universe levels; inductive types in full
(parameters, indices, positivity, records, some-types); `match` in full;
termination; the rest of conversion and equality; modules and visibility.

### Block 3: the surface

`luminus_elaborator`, `luminus_terms`. Application with implicit
parameters and holes; literals, fixed integers and operators; blocks,
`mutable` and `loop`; constants and keys; tuple types, traits and
instances.

### Block 4: proofs

`luminus_decide`, `luminus_kernel`. The two decided arithmetics with
certificates the kernel checks; decided equality; the judgments (no size,
depth, `Splits`, `Objective`); `Valid` and bytes.

### Block 5: memory and tokens

`luminus_elaborator`, `luminus_kernel`. Cells and paths; the search for
tokens; the `Effects`, `main`, invariants and atomics; the rule of waits
once `language/` states it.

### Block 6: the backend

`luminus_backend`, `luminus_cli`. Erasure and monomorphization; layout;
code for arm64 and x86-64; atomics and threads.

### Block 7: the cache and the command

`luminus_cache`, `luminus_terms`, `luminus_cli`. What a run keeps for the
next; the whole command (`check`, `build`, `--fix`, warnings, JSON).

### Block 8: acceptance

Every crate. The compiler over `library/` and `examples/`, the loops of
the library in their new form, and what that shows.
