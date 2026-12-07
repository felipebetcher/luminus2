# Working here

This codebase is yours. What it is for is in `README.md`. How it is built
is your call, and you will keep building on it.

- The text of the language, `language/`, is the authority. The compiler
  accepts what the text accepts and refuses what it refuses, for the
  reason the text gives. A program or a mark changes only where the text
  refuses the program as written.
- Fix a defect at its cause, as a rule of the language and not as a case
  for the program that showed it. What you find broken on the way, fix.
  A change is kept where the code is better after it.
- A test is a program and what the compiler must say of it
  (`tests/CLAUDE.md`).
- You choose what to run, by your own reading of what a change touched
  (`tests/CLAUDE.md`, Running). While you work, the program or the
  folder you work on, in seconds. Before a push that changes
  behaviour, the folders the change reaches, or the quick run of every
  program as written, under a minute. The whole run of the programs
  once, when the task is whole, about two minutes. The closing run,
  `cargo test -p luminus_cli --test programs -- tunings=all pairs=all`,
  once, when a phase closes. A commit that changes no behaviour (a
  move, a visibility, a comment) needs the build and the tidy.
  `compiler/check.sh` runs everything, format, lints and every test, in
  about five minutes: it is there for a change whose reach you cannot
  tell, and nothing asks for it otherwise. `main` moves with the work:
  push when a piece of work is whole, and whoever finds `main` broken
  fixes it.
- Every test and lint runs in the one profile `cargo test` builds, with
  no `--release`: that profile rebuilds in seconds after a change.
- Cost is read in counts the machine's load does not move: steps,
  instructions and the bytes held. A count past what a change should
  cost is the finding; a time never is.
- Code and documents say what is true now. They keep no record of
  decisions and no list of ideas set aside. Git is the archive.
- What a module does, its cost and the paper it comes from are at the
  top of its file. What spans crates is in `compiler/architecture.md`.
  A `CLAUDE.md` says how to work in its folder: what the folder is for
  and what goes wrong there. It does not describe the code.
- A name is whole words that say what the thing is.
- Use as few outside libraries as the work allows. BLAKE3 and SQLite are
  settled.
- Write in English, in plain short sentences. Write only what the code
  cannot show.
- Commits follow Conventional Commits and say what changed.

# How a design is judged

These are the principles of the project. Each gives its reason, so that
where two of them pull apart you can weigh them; `README.md` says what
comes first (every program the theory allows can be written, then speed,
then simplicity).
They are for the compiler's own code as much as for the rules of the
language.

- **The right structure, not tuning.** The aim is the architecture and the
  algorithm that are plainly right for each subproblem. A count that shows
  most of something repeating (the same node, the same question, the same
  walk) says it should be held or done once: design for that. Shaving a
  constant off the wrong structure is not the work.
- **Build the least that is the most capable.** One general mechanism in
  place of several narrow ones is less to trust and more that is accepted.
- **The general case in place of the special case.** A rule covers every
  program that can be written, and the code covers every case of its rule.
  Nothing is handled by the name of a thing of the library, and the
  library is evidence for a design, never the whole argument: programs
  nobody has written yet will not have its shapes.
- **One place for each piece of information.** What can be derived from it
  cheaply enough is derived where it is read, not stored beside it. Two
  copies drift apart, and the second one costs space on every node.
- **One implementation of each thing.** A rule of the language is written
  once, in the rules, and whoever needs it runs it. Two copies of a rule
  drift until one place accepts what the other refuses.
- **Equal by its shape is the same object.** A name, a place in the source
  and a numbering stay beside the structure, never inside it. Then a
  rename changes one table, equal terms are compared by one comparison,
  and an answer found for a shape serves wherever the shape appears.
- **The cost follows what is written or read, never what is around it.**
  No operation costs the size of the scope, the block or the program when
  it touched a part. Every algorithm states its time and its space at the
  top of its module, in the measure natural to it: the number of levels
  for a graph of levels, the operations for arithmetic.
- **Only what was asked for exists.** What can be made on demand is not
  made ahead: the cost then follows what a program uses, and what is never
  read is never built.
- **Whoever searches leaves evidence that is cheap to check.** A search
  ends in a small certificate, and whoever checks reads it and repeats no
  search. This is what lets a rule decide what a search proposes: it is
  shown what was found and answers by lookups.
- **Wait in place of doing again.** Work that cannot go on is kept where
  it stopped and taken up from there. Starting it over throws away what
  was done and, where it has effects, does them twice.
- **An answer keeps what it depended on.** A change then drops the answers
  that read what changed and no others. Forgetting everything to be safe
  is paid again at every step.
- **A sequence is a loop over an array, not a nesting.** Flat and
  contiguous structures with indices, in place of trees of pointers and
  recursion on the thread's stack: a body of a hundred thousand statements
  is a valid program, and its depth must not be its length.
- **What is finished does not change.** What crosses a boundary (another
  thread, another block, the disk) is frozen, and is shared with no lock
  and no copy.
- **The types carry what a test would guard.** A wrong state is one that
  cannot be written, so nothing has to remember to check for it.
- **A defect that recurs is a defect of the structure.** When the same
  kind of mistake appears twice, or one appears that should not have been
  possible, change the structure so that it cannot be written, rather than
  fixing each instance: every fix of an instance is paid again by the
  next phase that adds a case.
- **A limit only refuses.** No answer depends on a budget: at a bound the
  compiler says it stopped, and nothing is accepted because something ran
  out. The same holds for every memo and every shortcut: it may save work,
  never change an answer.
