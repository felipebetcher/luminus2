# The checker on the machine: the design

The rules of the language are written again, for the machine, as
features: each construct of `language/` is a file that declares its
questions, its rules and its facts, and no feature reads the state of
another. The kernel of today is not adapted: it is read for what it found
and run beside the new one as a measure, and where the two disagree the
language decides.

## What there is, and what there will be

Today the elaborator (`luminus_elaborator`) reads the source and writes a
block of finished terms; the kernel (`luminus_kernel`) checks the block
in one synchronous walk. The rules of typing are one text, in the
kernel, and the elaborator drives them from the source through `Door`.

At the end of the round:

- `luminus_checker` holds the rules, one feature to a file, on the
  machine. The kernel is its questions on finished terms: "is this block
  well typed". It searches nothing: a block of finished terms has no
  hole, by type.
- The elaborator writes terms with holes and asks the same questions of
  them. A rule that needs a hole's value waits on it; conversion that
  meets a hole fills it. So the rules are one text and the elaborator
  repeats none of them: what it adds is the reading of the source, the
  holes it opens, and its searches (instances, overloads), each an
  attempt.
- `luminus_kernel` is gone, and the elaborator's own mechanisms of
  waiting (`Step`, `waits_on`, checkpoints) with it.

## What the kernel of today taught, and is not taken

- One log of uses for a member, written in walk order and patched by
  index; a replay that names events by index. Here what a part used
  travels up in its answer, and nothing is patched.
- A region of values taken back by a trail when an attempt fails. Here
  values only grow; a failed attempt leaves values nobody reads.
- Locals named by the order they were made, which `captures` and
  conversion read. Here a variable is its level: the order is the text's.
- The position of a part held in the walk's state (`erased`, `tracked`,
  `held`...), set before a part and read by it. Here a part answers as if
  it stood where it counts once, and the rule that places it scales it.
- "The mention typed last" (`callee`), read by the call after. Here the
  call reads its callee's answer.

## The store of values

A value is a handle into a store shared by every rule, interned by shape:
two equal values are one handle, whichever rule made them and in what
order. The store only grows (`Interned`, beside `Arena` in
`luminus_structures`: a push finds an equal value or adds one).

- A variable is its de Bruijn level. A value is read in a context and
  holds nothing of it, so one value serves every context it is read in.
- An environment is an interned list of values, a closure a term and an
  environment. A term is named with its block (`Source`), since a closure
  of an imported definition holds that block's terms.
- A definition is unfolded where it is read: a neutral of a mention keeps
  its unfolding in a cell filled once, a pure function of the neutral,
  so whoever fills it writes the same value. Only definitions of finished
  blocks are kept so; one of the block in work unfolds by its position
  (below), and is not kept.
- What a branch of a `match` knows of a variable (the refinement) is in
  the context, not in the value: reading a value to its head reads the
  context.

Evaluation and conversion are plain functions of the store and a
context. Conversion answers what it needs that only a question says
(`convert.rs`, `Need`): the facts `a + k <= b` that make two sorts one,
two marks of one binder that must hold a value of its type alike, and
the row an equality of two function types takes by their marks. The
rule that asked checks them (`features/conversion.rs`): no fact is told
and no question asked from inside a comparison. A budget of steps is the rule's; at
the bound it refuses.

## Questions

A question is one word: a handle into a table of the world, interned.

- `Infer { term, context }` answers a `Typed`.
- `Check { term, context, expected }` answers a `Typed`, its type the one
  expected.
- A context is interned: the type of each variable, by level, the value
  of each variable a binding gives, the refinements in force, and the
  position in the block (the members it sees defined, by the order of
  the text). A term with no free variable is asked in the empty context.
- A property of a type (its class, whether it has one value, whether it
  holds a code address, a judgment) is a question of its own, `Class {
  type, context }`..., its rule the walk of the type's parts. A type met
  again inside its own reading is the question asking itself, answered
  by its assumption (`Question::assumption`): the least class, the
  greatest judgment.

The rules of a form answer `Infer` or `Check` for the terms of that form:
the form is the question's subject, so a feature adds its forms and
nothing else answers them.

## Answers

A rule asks its parts and places each through one call
(`features/answers.rs`), saying where it stands; each analysis takes its
share from that call, and what only the rule knows is told to all of
them as an event. A `Typed` is a handle to:

- the type;
- what the term used, by variable: how often (0, 1, many), at which path
  of a record, and the first place, for the error. A part answers as if
  it stood where a use counts once; the rule that places it multiplies
  by where it stands (0 in a type or a ghost argument, the binder's
  count for an argument) and adds the uses of its parts. A `match` joins
  its branches: a variable used once must be used once by each. A binder
  is closed by its rule: a function's by the function, a binding's by the
  sequence, each against the class of its type;
- what the term needs of where it stands, judged by the rule that places
  it: that it stand where nothing runs (a mention of an erased function,
  a call that is no term), that nothing it holds be dropped;
- what a member's analyses read: the mentions of members of the cycle
  with their arguments (termination), whether it runs an action (rule 6),
  what may not end.

A fault is a refusal of the question, with its data (the code, the
place, what the message names). A rule asks its parts in the order of
the source and stops at the first that refuses, so the fault reported is
the first in the source, whatever ran first.

## The count of uses

`language/theory.md`, Classes; `language/memory.md`, Records. What a term
used is part of its answer, so a part typed once and placed twice counts
twice, and nothing is logged in an order.

- **A path** is a variable, by its level, and the fields taken of it:
  `v.buffer` is `(v, [buffer])`. A use of `v` alone is a use of each of
  its fields.
- **A count** is 0, 1 or many, or *disagrees*: two branches that used a
  path differently. Counts add (`0 + x` is `x`, any other sum many, a
  disagreement stays one) and multiply by the position (`0 x` is 0, `1 x`
  is `x`, many by many is many). A count keeps the sites of its first two
  uses, for the fault.
- **Where a term stands** (runs, tracked, erased) is part of its
  question: a binder bound inside a tracked body is held by the table of
  a value held `tracked`, and one inside an erased part `ghost`, and the
  sequences and branches that close them cannot see the function around.
  A type is asked erased, and counts nothing.
- **What a term answers**: its uses, a map from path to count; and what
  flows out of it, the paths
  its value is (a variable, a path, what a block or each branch ends in),
  which the rule that places it counts at the class of the binder it
  flows into. A call's value flows nothing: its arguments were counted
  at the callee's binders.
- **Placing a part** is the rule's: an argument's uses count as they
  are, since the call runs once, and what flows out of it is counted at
  the class of the binder it flows into (many for a `free` one); the
  parts' uses add.
- **Branches** join path by path: equal counts stay, others disagree. A
  path of the scrutinee is counted in a branch through the fields the
  branch binds.
- **A binder closes** where it is bound: a function's binders by the
  function, a binding's by the sequence, a branch's fields by the branch.
  The rule reads the class of the binder's type (a question of its own)
  and asks of each path of it what the class allows: any count for
  `free`, exactly 1 for `linear` and `tracked`, 0 for `ghost`. A
  disagreement fails where the class asks exactly 1. The paths of the
  binder leave the answer there, and what is left is the uses of the
  variables around it.

The answer is interned, so equal uses are one handle; the map is sorted
by path, and adding two is a merge.

## The block

- A member is a question: its declared type is checked to be a type, its
  body against it. Its answer is what the block's analyses read.
- The block's analyses are rules over its members' answers:
  - termination, over the mentions of the cycle;
  - actions, the least set the rules allow over the cycle: a round,
    started from "nothing acts";
  - positivity, a round over the fields of the block's types;
  - levels: each fact a rule needs is told to the block, in the space
    where the rule runs (a fact `lower <= upper`, two mentions of one
    member that are one, the level of a field), as one fact of the
    engine, a set read whole; once the block's try has settled with no
    choice left the engine freezes the set and answers the block's read
    of it, and the block finds its table: the least ranks that hold
    every fact, or the cycle that refuses the block. It is written into
    the admitted block, for the blocks that read it. Nothing is
    searched, and nothing of it is taken from the proposer.

## The elaborator on the checker

Today the elaborator is the `Run` the kernel's rules run over: the rules
drive, and call it back through a closure for each part. On the machine
the call turns around.

- **A part not written yet is a hole.** The elaborator writes `f(?a,
  ?b)`, each hole standing for a node of the source, and asks the
  checker's question of the whole. The rule of the call asks `Check { ?a,
  context, the binder's type }`; the elaborator answers a question about
  a hole by a rule of its own: it reads the node against the type asked,
  writes its term, and fills the hole. So the elaborator computes no
  expected type of its own, and no rule of typing is written twice.
- **The terms are in a store that grows** while the rules run, read by
  the checker as it reads a block today; a frozen block is the store of a
  check that ended.
- **A value may wait on a hole**, as it waits today on an answer no
  rule gave yet (`Head::Unanswered`, `luminus_checker/src/waiting.rs`):
  a step of evaluation that meets one stops in its value, which stands
  for what it is once the hole is filled; a comparison that meets one
  stops, kept where it stopped. The rule waits on the fill and takes up
  each from where it stopped. Every memo keeps what went through a
  hole: a value that waits is read on, never read as final.
- **Conversion that meets a hole fills it**: it answers its fills beside
  what else it needs, and the rule tells them. A hole filled
  twice is one where the two fills convert: the machine's join of a fill
  is by conversion, so the verdict does not follow the order of the
  producers.
- **The searches** are the machine's: implicit arguments and defaults
  are holes with stages at the end of a statement (tokens, one value, the
  table of instances, hypotheses, deciders, defaults); instances and
  overloads are attempts in order; the actions are a round. The table of
  levels is the kernel's, read whole once the block's try settles. The deciders and the search for
  tokens stay one rule each, local algorithms over values.
- **What goes** with the kernel: `walk.rs`, `Step`, `waits_on`, the
  checkpoints and the trail of unknowns (a rule that cannot go on waits
  where it stands), and the count's log and replay.
- **A fault names a place of the source**, with the data its message
  names: the elaborator maps a term to the node it wrote it for, and
  each member is asked in an attempt of its own, so one fault does not
  hide the faults of the members after it.

## The measure

`Kernel::admit`, under a switch of the tests, admits each block by both
and writes what each said: accepted, or the first fault's code and
place. A block the checker cannot read yet (a form with no rule) is
counted apart. The report is per block, and a difference names the
member. The suite's programs and the oracle's mutants are the blocks.

## The order of the work

Each step is judged by the blocks it lets the checker read, against the
kernel of today:

1. The store, evaluation and conversion; sorts, function types,
   functions, calls, variables, mentions; levels as facts.
2. Tuples, projections, sequences; `type`s, constructors and `match`,
   with refinements.
3. Classes and the other properties of types; the count of uses, as
   above.
4. Numbers and arithmetic; equality, `cast`, `ap`; quotients.
5. Memory: cells, paths, arrays, addresses.
6. Actions, termination, what may not end, copies, positivity.
7. Judgments, decided holes, certificates; rules of computation.
8. The elaborator on the checker (above), in this order: the checker
   at parity with the kernel on the suite and on the oracle's mutants;
   in the checker, the store of terms that grows, holes in values,
   conversion that fills, quote; the machine's join of a fill by
   conversion; the admission of a block and `luminus_decide` moved to
   the checker; the elaborator's core on the machine, all at once (its
   1044 functions over the kernel's `Check` change together); its
   searches, deciders, printer and diagnostics ported on that core in
   parallel; the kernel of today deleted.
