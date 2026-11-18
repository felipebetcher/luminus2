# The kernel on the machine

The round moves the rules of the kernel onto the machine of
`scratchpad/proof/machine/` (`RUST.md`): each rule of typing becomes a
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
- **The kernel's state reaches a rule by value.** A coroutine cannot be
  resumed with a borrow of a new lifetime each time (tried on
  `nightly-2026-11-17`: `for<'a> Coroutine<&'a mut World>` is not
  implemented). So the language's world (the block in work, the imports,
  the arenas of values) is a `Box` handed to the rule at each resume and
  handed back at each yield. `#[rule]` threads it: a rule reads it as a
  local between two awaits, and the borrow checker refuses a borrow of it
  held across an await. The engine is generic over the world and knows
  nothing of it.
- **The world only grows while a check runs.** Its arenas are appended
  to and never rolled back: a value made in a trial that fails is
  unreachable, not undone. What the kernel memoized by hand (the types of
  terms in `Region::types`) is the machine's memory. What the kernel
  rolled back by hand (`Checkpoint`) is the state of an attempt.
- **Tests:** while a rule moves, the programs it concerns, by filter.
  The whole suite only at a milestone. The machine is not tuned yet.
- **The compiler moves to `nightly-2026-11-17`**, for coroutines.

## Phases

0. The ground. The compiler builds on the nightly. The machine's crates
   move into `compiler/crates` (`luminus_machine`, `luminus_rules`,
   `luminus_rule`); their structures join `luminus_structures`, one of
   each. The prototype's tests come along: the corpus against Machine.v.
   Check: the compiler's `check.sh`, whole, once; the machine's tests.
1. The world through `#[rule]`: `Rules::World`, resumes that hand it in
   and out, and the inline driver. Check: the machine's tests, and a
   kernel rule that moves with nothing else.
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

## Open

- How a part (`Typed`, with its parts and what it holds) is an answer:
  a handle into the world, or a value of its own.
- What of `Check` is state of a walk (`level_refused`, `comparing`,
  `frame_taken`, `given_last`, `walking`, `recursion`): each becomes a
  local of a rule, a question, or a fact.
- Whether the elaborator's driver moves in this round, or only reads the
  rules inline.
