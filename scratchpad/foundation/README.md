# Foundation

The round that takes the repository from its layout to a compiler that
checks every Luminus file here. This file holds what is settled and not
built yet, and what is open.

## Settled, not built

- No crate of the earlier compiler is kept. What is kept is `language.md`,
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

0. `language.md` becomes the directory `language/`, once its seams are
   checked: `theory.md` (1.1 to 1.5), `syntax.md` (2.1 to 2.9, 2.13),
   `memory.md` (2.10), `values.md` (2.11, 2.12, 2.14, 2.15), `proofs.md`
   (3), `tokens.md` (4.1, 4.3 to 4.7), `compilation.md` (5), and a
   `README.md` that lists them. What 4.2, 4.8, 4.9, 4.10 and 6 say of the
   files of the library goes to the top of each file; the rules the
   compiler keeps on the names it knows stay in `language/`. The codes of
   section 8 become data of `luminus_diagnostics`; until that crate holds
   them they stay as `language/errors.md`. Each reference of section 7 goes
   to the file it supports.

1. `language.md`: take `async` and `await` out. Section 4.11 is 1,120
   lines; 70 more mentions stand in the other sections, most in 2.5 and in
   section 5.
2. `language.md` against the earlier compiler: write each rule that code
   has and the document lacks.
3. The library: 4 of the 36 files name `async` or `await` (`driver`, `io`,
   `group`, `channel`). What else rests on them is not measured.
4. The tests: the earlier repository has 4,141 programs, 126 of them with
   `async` or `await`. Bring them in the form of `tests/CLAUDE.md`, with
   what the earlier compiler answers for each.
5. The interfaces: every crate with its public types and signatures, no
   body, from `luminus_structures` up.
6. The bodies.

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
