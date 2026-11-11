# Foundation

The round that takes the repository from its layout to a compiler that
checks every Luminus file here. This file holds what is settled and not
built yet, and what is open.

## Settled, not built

- No crate of the earlier compiler is kept. What is kept is `language/`,
  the library, the examples, the tests, and what that compiler answers for
  each program.
- One value type for the kernel and the elaborator: values in a region,
  copied freely.
- The rules live in `luminus_kernel`, generic over the unknowns. The
  kernel's instance has a type of unknowns with no value. Conversion
  answers equal, different, or stuck on this unknown. The unifier stays in
  the elaborator.
- The kernel pass stays, on its own thread, as the one trusted point.
- A term is made only by the constructor of its form. A function is built
  from "given the parameter, the body", so no index is written by hand. A
  mention is made new, copied from a value, or read by the evaluator; its
  declared type is read only through it.
- Only a rule gives "checked", "equal" or a fact about levels.
- The signature takes a definition only from the kernel.
- Levels: a mention writes one site; a level of the block mentioned is a
  path under the site, made only where a rule reads it. A site a declared
  type writes is a level of the block; a site only a body writes is an
  instance the kernel reads through.
- `async` and `await` leave the language.

## To do, in rough order

0. `language/library.md` and `language/concurrency.md` hold two things:
   the rules the compiler keeps on the names it knows, and what the files
   of the library offer. What a file offers goes to the top of that file;
   the rules stay in `language/`.
1. The loops of `library/` and `examples/` (236 lines in 25 files name
   `loop`) take the form of [`loop`](../../language/values.md#loop): a name,
   the variables bound before the loop and written with `mutable`, the list
   holding only invariants, `name()` and `name.break(...)` for `self` and the
   exits, the `Host` and the accesses the body changes as invariants. Until
   then those files keep the old form, and a test drawn from them waits.
2. The codes of `language/errors.md` become data of `luminus_diagnostics`,
   and the file goes when that crate holds them.
3. `language/` against the earlier compiler: write each rule that code
   has and the document lacks.
4. The library: 4 of the 36 files name `async` or `await` (`driver`, `io`,
   `group`, `channel`). What else rests on them is not measured.
5. The tests: the earlier repository has 4,141 programs, 126 of them with
   `async` or `await`. Bring them in the form of `tests/CLAUDE.md`, with
   what the earlier compiler answers for each.
6. The interfaces: every crate with its public types and signatures, no
   body, from `luminus_structures` up.
7. The bodies.

## Open

- Typing shared in full between kernel and elaborator. Rocq and Matita
  share conversion and reduction; only Lean 2 shared the typer, and Lean 3
  left that design. A small prototype, with unknowns deferred as
  constraints, comes before the rest of the rules.
- Which shortcuts of evaluation enter the rules, where each is trusted: the
  skip on one object and the memo of pairs found equal are sound inside a
  check; the rest is to be argued one by one.
- Levels: whether the kernel checks a list the elaborator's instance of the
  rules recorded, or keeps what its own typing needed.
- The lifetime of the kernel's region, since it keeps values across
  definitions.
- The cache: hashing modulo alpha equivalence, sharing of equal terms, the
  skeleton, the orchestrator, the kernel in parallel. Named by the user; to
  be written down with them.
- Outside libraries beyond BLAKE3 and SQLite.

## Sources read

- How other provers split kernel and elaborator (Rocq, Lean 2 to 4, HOL
  Light, Isabelle, Matita, Andromeda): Board file `f_2omoytux5l`.
- Universe levels: Bezem and Coquand, "Loop-checking and the uniform word
  problem for join-semilattices with an inflationary endomorphism", TCS
  2022; Rocq `kernel/loop_checking.ml` and PR #22721.
- Prompting Claude Fable 5.2:
  https://platform.claude.com/docs/en/build-with-claude/prompt-engineering/prompting-claude-fable-5-2
- The components of agent memory:
  https://www.anthropic.com/research/components-of-agent-memory
