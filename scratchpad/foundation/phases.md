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
3. **Answer with a plan** and end your turn. The plan is short, at most
   about a hundred lines: the public types, the main functions, the
   algorithm of each part with its cost in time and in space and where it
   comes from, what you weighed against it, and how it joins the crates
   that exist and the phases to come. Say which of what you cite you read
   and which you only recalled. Where what is settled in
   `scratchpad/foundation/README.md` or in a crate looks worse than what
   you found, say so with the argument.
4. **Build** once the coordinator agrees. Then report, in at most about
   forty lines: what exists now, what you left out and why, what the next
   phases should know.

You do the work yourself. For exploring code or for research you may start
Board sessions on Sonnet or Haiku (`start_session`), never an in-process
agent; check at the source what they bring before you rely on it.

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
  where the right reading is clear and you can argue it, and list it in
  your report; otherwise say it in the plan or the report.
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

1. `luminus_structures`, `luminus_terms`, `luminus_kernel`: terms, values,
   evaluation, conversion and typing.
2. `luminus_syntax`: the lexer and the parser of the whole grammar.
3. `luminus_diagnostics`, `luminus_cli`, `tests/`: errors as data, and the
   runner of the tests.
4. `luminus_elaborator`: the slice from source to terms, on the kernel's
   rules, with unification.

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
