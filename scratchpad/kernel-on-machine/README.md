# The kernel on the machine

The round moves the rules of the kernel onto the machine
(`compiler/crates/luminus_machine`): each rule of typing becomes a
rule of the machine, written in the machine's model, and the suite of
`tests/` judges each step. It answers whether the machine's design holds
the real language, before its speed is worked on.

## Settled

- **The rules move, rule by rule, in the compiler.** A rule moved is
  written in the new model, not wrapped: what it reads of its parts is
  asked (`ask`), what it states of levels is told as facts, what it
  counts travels up in its answer, and what it tries goes in an attempt.
  Evaluation, conversion and values stay plain functions the rules call.
- **One text of each rule.** A rule moved is a coroutine. The kernel runs
  it on the machine. A driver not moved yet (the elaborator's) runs the
  same coroutine inline: it resumes it and answers each request at once,
  by its closures. So no rule has two texts while the drivers move.
- **The kernel's state is the language's world** (`luminus_rules::World`):
  a rule holds a shared handle and reaches the state only in
  `World::with`, which cannot hold an `.await`. Handing it by value at
  each resume was tried: the world is lost where a rule returns by `?`.
  A borrow handed at each resume needs a coroutine resumed with a new
  lifetime each time, which `nightly-2026-11-17` does not implement.
- **The world only grows while a check runs.** Its arenas are appended
  to and never rolled back: a value made in a trial that fails is
  unreachable, not undone. What the kernel memoized by hand (the types of
  terms in `Region::types`) is the machine's memory. What the kernel
  rolled back by hand (`Checkpoint`) is the state of an attempt.
- **Tests:** while a rule moves, the programs it concerns, by filter.
  The whole suite only at a milestone. The machine is not tuned yet.
- **The compiler moves to `nightly-2026-11-17`**, for coroutines.

## Phases

Done: the compiler on the nightly; the machine's crates in
`compiler/crates`, their structures in `luminus_structures`; the world.

2. The kernel's driver on the machine: `Infer` and `Check` are questions,
   and `Kernel::admit` conducts the members of a block. Rules not moved
   yet run inline inside one step. Check: `tests/levels`, then the suite.
3. The rules of typing move, the engine's first (function, sequence,
   tuple, match, numbers, equality, memory, ...). Check: each by filter.
4. Levels: a fact about levels is told; the ranks are a round; whether two
   mentions are one is a choice of a later stage. Check: `tests/levels`,
   with `a_first` and `b_first`.
5. Uses: the events of the count travel up in answers in source order,
   and the replay of a member reads them. Check: `tests/usage`.
6. Milestone: the whole suite.

## How a rule moves

Today a rule of typing (`function.rs`, `function_type_levels`) is a
method of `Door` given each part by its driver as a closure: the
kernel's driver reads a finished term and calls `door.infer`, the
elaborator's reads the source. A rule moved keeps that shape: it is a
`#[rule]` coroutine, and each closure returns a request the rule
awaits. The kernel's closures ask the machine (`Infer`, `Check` of the
sub-term: memoized, and a part that waits does not block the others).
The elaborator's closures, until its driver moves, are requests that
answer at once with what its synchronous code finds.

A rule not moved yet runs inside one step, in `World::with`, and its
parts are walked synchronously as today. So the rules move from the top
of the walk down: `Admit` of a block, a member's `define`, then the
forms by how often they are met (call, function, mention, variable,
sequence, ...).

What moves with a rule:
- **Its answer.** `Infer` and `Check` answer a handle to a `Typed` kept
  in the world. A question is a word (`ValueId`); `Infer { term,
  environment }` is two words, so the kernel's questions are interned in
  the world.
- **The walk's state it reads across an await** (`Check`'s
  `level_refused`, `comparing`, `frame_taken`, `frame_binder`,
  `given_last`, `walking`, `recursion`): other rules run between two of
  its steps, so each such field becomes a local of the rule or a part of
  its question.
- **Where a part was walked** (`Made`, the position of the count): a
  part answered by the memory was walked elsewhere. The uses a part made
  travel with it, and the rule that takes it places them (the kernel's
  `Apart`, made the rule for every part: phase 5).

## Open

- How a part (`Typed`, with its parts and what it holds) is an answer:
  a handle into the world, or a value of its own.
- What of `Check` is state of a walk (`level_refused`, `comparing`,
  `frame_taken`, `given_last`, `walking`, `recursion`): each becomes a
  local of a rule, a question, or a fact.
- Whether the elaborator's driver moves in this round, or only reads the
  rules inline (a driver that resumes a rule and answers each verb at
  once).
- The kernel collects its arenas (`Collection`), which moves values a
  waiting rule holds by handle: on the machine it runs with no
  collection, as `tunings=all` already does.
