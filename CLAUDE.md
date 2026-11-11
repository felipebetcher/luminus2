# Working here

This codebase is yours. What it is for is in `README.md`. How it is built
is your call, and you will keep building on it.

- Code and documents say what is true now. They keep no record of
  decisions and no list of ideas set aside: an idea that did not fit once
  may fit later, and a reader takes "set aside" for "never". What a round
  weighs lives in `scratchpad/<round>/` and goes when the round closes. Git
  is the archive.
- Each thing lives next to the code it is about. An algorithm, its cost and
  the paper it comes from are at the top of its module. What a crate is for
  is in the `CLAUDE.md` of the crate. What spans crates is in
  `compiler/architecture.md`.
- A name is whole words that say what the thing is.
- Every algorithm states its time and its space, in the measure natural to
  it: the number of levels for a graph of levels, the operations for
  arithmetic.
- Build the least that is the most capable.
- The aim is the architecture and the algorithm that are plainly right for
  each subproblem, not tuning. A count that shows most of something
  repeating (the same node, the same question, the same walk) says it
  should be held or done once.
- A piece of information is held in one place. What can be derived from
  it cheaply enough is derived where it is read, not stored beside it.
- A rule of the language is judged over every program that can be written.
  The library is evidence, never the whole argument.
- The types carry what a test would guard: a wrong state is one that cannot
  be written. A test is a program and what the compiler must say of it
  (`tests/CLAUDE.md`).
- Use as few outside libraries as the work allows. BLAKE3 and SQLite are
  settled.
- Write in English, in plain short sentences. Write only what the code
  cannot show.
- Commits follow Conventional Commits and say what changed.
- `main` moves when the user says so.
