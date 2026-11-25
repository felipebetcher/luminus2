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
  - actions, the least set the rules allow over the cycle: each
    member's attempt reads the members of the block as no action and
    tells the block what it found, a fact read whole (its reason of its
    own, the members it mentions where it runs, the members it read as
    none); once the attempts have ended the block finds the least ranks
    by one walk and states them, and asks again where they are stated
    the questions of a member that read as none one found an action. A
    round does not fit: the cycle goes through the checker's question of
    a body, which assumes nothing of itself;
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
  writes its term, and requires the hole to be that term, which
  unification joins with whatever else was said of the hole. So the
  elaborator computes no expected type of its own, and no rule of typing
  is written twice.
- **The terms are in a store that grows** while the rules run, read by
  the checker as it reads a block today; a frozen block is the store of a
  check that ended.
- **What goes** with the kernel: `walk.rs`, `Step`, `waits_on`, the
  checkpoints and the trail of unknowns (a rule that cannot go on waits
  where it stands), the stage driver (`unify.rs`, `stages`), reads of
  what an unknown is now (`converts_as_it_stands` and the rest, below),
  the tables an attempt did not undo, and the count's log and replay.

### Holes

- **A hole is a cell of the engine,** made where the part stands, with
  the scope there (`luminus_rules::hole`). A term mentions it as
  `Form::Unknown { unknown, under }`, `under` binders opened since its
  scope. A frozen block holds none, by type: `Read for Block` has
  `Unknown = Never`.
- **What is known of a hole is what was told of it.** Each restriction
  `?a = v` is told where a rule meets it, in that rule's group. The
  engine keeps one binding per hole in each layer, the deeper hole bound
  to the outer one; where a tell meets two values that are not one
  handle, it makes a task in the teller's group that runs the language's
  rule `equate` on them (`../proof/Machine.v`, "the holes"). The task
  works for the block of that group, so it reads the block's facts, as
  `equate` must to unfold a member of the block (`block_open`). The order
  the restrictions come in changes no verdict: the search's hole
  programs end alike in every order (`../proof/search/`). The occurs
  check through the bindings is the engine's, since no rule can ask
  whether a hole is bound now.
- **A hole is bound to a term of the store that grows**, under its
  scope, as Lean and the elaboration-zoo bind a metavariable to a term.
  Evaluation reads it under the values of the scope where it is
  mentioned, with no quote, and freezing writes it in place.
  Unification writes its solutions into that store (`rename`).
- **The checker holds a hole only as a value that waits on it**:
  `Head::Hole`, with the values of the hole's scope where it is
  mentioned, as `Head::Moved` waits on a move. Evaluation that needs the
  head of such a value reads the hole's `Final` and waits in place.
  Conversion that meets one on either side requires `Unify`, the pair
  it met with its context, and goes on: it solves nothing itself. The
  kernel's listing has no rule for `Unify`, and a block of finished
  terms never asks it.
- **Unification is the elaborator's rule for `Unify`**, and the
  `equate` the engine runs for two values of one hole:
  - Miller's pattern rule, as the inverse of a partial renaming: the
    elaboration-zoo's `invert`, a map of the spine, O(spine · log
    spine);
  - one walk of the other side for scope and occurrence (`rename`);
  - pruning of renamings only, as the zoo does; Abel's and Gundry's
    errata show the general rule has been wrong in print;
  - of two holes, the one made deeper is solved.

  Anything else waits on the holes that block it. It is written from
  the language (`language/syntax.md`, Unification) and the research
  (`holes.md`). `luminus_elaborator/src/unify.rs` has each of these, and
  is one reading of them, not the one to copy.
- **A comparison either restricts or tests.** `fits` and `same`
  require: a mismatch is a conflict of the attempt, which no rule sees;
  only an attempt turns it into a refusal, and it drops what it told. A
  test, `converts`, compares in the mode that tells nothing
  (`Holes::Wait`, beside `Levels`): where it meets a hole with no head,
  it waits. The shortcut that compares two calls of one definition as
  written applies only where neither mentions a hole, so it never
  decides one.
- **A comparison is a question its caller requires**, `Converts` (the
  question, the context, the two values and the comparison), owned by
  `Conversion` and `Question::REQUIRED`, so no rule can ask it: a
  refusal is a conflict, which no rule catches, and the log keeps it
  (`Failure::Unmet`). Its answer is kept, as every question's is.
- **Only unification tells a hole.** Every other rule says what it
  found of one by requiring `same`: the term the elaborator wrote for a
  node, an instance, a default, the moves of the token search. The
  structure test holds that `fill` is called by the rule for `Unify`
  alone.
- **A hole its maker decides** is bound by its rule alone, with
  `decide`: a node's hole by its form, what a binding gives its name
  (`Give`), the kind of a function type with no mark (`FindKind`), a type
  told at once (`told`). The language says which holes these are, by
  their description (`Equation::decided`, `Stands::decided_by_its_rule`,
  the one place). The engine holds it (Machine.v `Decides`,
  `resolve_tell`, `Twice`): a tell leads no further than such a hole; of
  two holes a tell meets, the other is bound to it; and a tell that would
  bind it, or a second binding of it to another value, ends the run at
  the fault of the rules. `Unify` meeting one waits on it in place of
  solving it (`rename.rs`, `decided`; `unify.rs`, `decided_by_its_rule`),
  so the fault is never met: over the measure, no definition reaches it,
  where a rule that refused a second value in the class of such a hole
  stopped 95. Those are nodes whose term is a mention of another hole:
  the rule binds the node's hole to that hole, whose class unification
  grows, so where such a hole leads follows the order, and only its
  binding is the rule's (the search's
  `decided/bound_to_hole_settled_at_head`).
- **A search that decides a hole is an item of a later stage**, run in a
  trial, which may decide the holes of its frame. An attempt of the
  first stage decides no hole made outside it: what it says of one waits
  until the store around entails it, as Lean's depth of metavariables
  keeps a search from assigning the holes around it.
- **A hole is read by its head.** A rule that would ask whether a hole
  is at least a value reads its head with `Final` and compares by the
  language's rule.

### The store of terms that grows

- **Where the terms are written.** The elaborator writes terms into a
  store of the block's world that grows: term nodes kept once by shape
  (`luminus_structures::Interned`), pushed through `&`, as the store of
  values is. A term once written never changes. A hole stands in it as
  `Form::Unknown { unknown, under }`, its `unknown` a cell of the engine.
- **How the checker reads it.** It reads it as it reads a block, through
  a source of its own beside the block in work and the blocks imported.
  There is one `Form` for every source, whose unknown is a cell; a frozen
  block holds none, by type (`Read for Block` has `Unknown = Never`).
- **What is kept beside each hole.** The node of the source it stands
  for, which faults read. The term holds no place.
- **Freezing.** Once the block's work has settled, every hole is bound,
  and the block is frozen: each definition's term is written again into
  a `TermBuilder`, each hole read through by writing its term in place.
  The frozen `Block` has `Unknown = Never` by type, and is what the
  blocks after it read.
  - **Cost:** the size of the terms, and of the terms read through.
  - A hole still open is a stuck group the engine has refused, so
    freezing never meets one.

### Questions and actions

The engine holds five things, each with one role:

| | Is | Behaves |
|---|---|---|
| Question | a function of what it reads | its answer is kept and taken again (tabling) |
| Action | an effect: makes or fills holes, opens attempts | runs once in each space it is posted in; nothing of it is kept as an answer |
| Fact | a value that only grows, by its join (LVars) | told, and read by a threshold |
| Hole | a logic variable | bound once in a layer, equated by the language's rule |
| Attempt | a space of its own (Oz) | its failure is an answer; what it told goes with it |

The core first wrote its effects as questions (`NodeTerm`, `Unify`,
`Prune`, the language's `Equation`), and the memory kept no answer of a
run that made a hole. A node was read twice with holes of its own, a
`Unify` waited on itself, one `Again` was made for each hole and each
read the pair again, and the table of holes outside the engine was not
undone when an attempt failed. Each is a question that acts. So an
action is declared, as a question is, and a question cannot act.

**What a language declares** (`luminus_rules/src/declared.rs`):
- `Question`: as it is, without `stage`.
- `Action` (new): `Owner`, `subject` (the kind its function's pattern
  names, as for a question), `stage`. The first stage propagates; a later
  one is a choice, made where nothing else can move: a default, or a
  candidate tried in a trial. One function for each pattern; no law.
- `Fact`, `Join`; `Union`, a fact read whole, whose join cannot refuse.
- `Equation`: an `Action`. The engine posts it where two values meet at
  a hole, since taking them apart fills holes.

**How it is listed**: `.answer(f)` and `.answer_for::<K>(f)`, a function
that answers a question; `.perform(f)` and
`.perform_for::<K>(f)`, a function that performs an action; `.block`,
`.fact`, `.equation`, `.feature`, `.lifted` as they are. A function
answers `fn(Q, &W)`, and performs `fn(A, Acting, &W)`.

**One attribute**: `#[waits]`, every function that may wait. What a
function is for is what it is listed as. `#[answers]` and its alias
`#[rule]` go, and the engine runs a listed function as a run, so the
checker's bridge (`waited`, `driven`) goes.

**The verbs** (`requests.rs`):

| Verb | Where | Behaves |
|---|---|---|
| `ask(question)` | anywhere | the answer |
| `require(question, answer)` | anywhere | a restriction: another answer is a conflict |
| `post(action)` | anywhere | posts it in the space: it runs once there, a value posted here or in a space around running no more; in place where it can, apart where it waits; a refusal is a conflict |
| `Tells<F>::tell` | anywhere | tells a fact |
| `final_value`, `at_least` | anywhere | the two reads of a block's fact |
| `lead(hole)` | anywhere | the value that leads the hole's class, the first told, as a type a language declares a lead (`Leads`), which gives no form |
| `any_filled(&[Cell])` | anywhere | goes on once one of the holes is filled; which one first follows the order, so it says none |
| `description(cell)` | anywhere | what its maker said the hole is, read off its name |
| `symbol()` | anywhere | a name, one for each question |
| `hole(acting, description)` | with `Acting` | the hole the description names in the block |
| `fill(acting, cell, value)` | with `Acting` | fills a hole |
| `attempt(acting, body)`, `attempt_in(acting, order, body)` | with `Acting` | opens an attempt |

`Acting` is a value only the engine makes, handed to the function of an
action. A question's function has none, so a question that acts does
not compile. The verbs that act hold it, so none is built by hand
through `handed`. A helper that makes a hole takes `acting: Acting` as it
takes `world`.

**Where a posted action runs**: at whichever of its posters posts it
first in the space, in place on that poster's run, or as a task beside
it where it waits; it stands at the place the language gives its value,
under the space's name, whoever posted it (entry 5). A later-stage
action is a choice there, so choices stand in the language's order of
their values, the place in the source first. The machine's equation is
posted by the same rule. The search says the rule holds:
every order ends alike, and two steps meet again, the one order taking
the action's steps at its second poster where the other took them at
its first, so within more steps than a pair of questions takes (up to
13 in the search's programs, `../proof/search/wide.ml`).

**A hole is named by what its maker says it is.** A hole is named by its
block and its description, the value `hole(acting, description)` is given
(`../proof/Machine.v`, the role `Makes`, `described`; `luminus_machine`,
`CellName::Described`). Every maker in the block that says the same of a
hole makes that hole, wherever and in whatever order it runs: equal by its
shape is the same object, as a store of terms keeps one node for each
shape. So a name holds nothing of the order of the steps, and the
description is read off the name: it never changes, is never missing, and
the memory notes no read of it.
- *A description says all that tells two unknowns apart.* Two holes are
  two only where their makers say two things of them. A binder or key a
  call leaves out names the hole its application is written in
  (`Left::Binder { within }`): the table applies an instance at the call's
  node for the binder it fills (`table.rs`), and described by the node
  alone the instance's binders were the call's own, live on one line
  783,393 times over the measure, and four definitions of `traits/` were
  refused.
- *A hole stands in every space that made it* (`made_in`), and each
  decides it in its own layer: a space need not wait for the store around
  to entail what it tells of a hole it made, though a space around made it
  too, and what it told meets the space around where it is kept, as every
  binding does. Kept in the outermost space that made it alone, as a run's
  holes were, a hole an attempt made and decided was its own where the
  attempt was kept before the frame made it, and the frame's where the
  frame made it first, which left the attempt waiting for ever: the
  search's `makers/attempt_makes_hole_frame_waits` and
  `makers/two_attempts_make_hole_alike` parted by the order.
- *A hole made the same way by many runs is one.* The unifier's
  imitation of a told hole `h` tells it its head `H` over new holes, one
  for each part: described by `(h, H, i)`, part `i` is one hole in every
  run that imitates `h`, so the class of `h` grows by one imitation, not
  by one for each run (the search's `imitation/two_runs_tell_imitation`;
  I2, each run's own part, grows it
  by one for each run, as a copy of `every_value` did). The description
  holds nothing of the run: not the pair it unifies, nor where it stands.
- *Two spaces beside each other that make one hole and tell it values
  that do not convert* are the language's fault, as a rule that reads a
  hole as it is and tells what it read is: which of them fails follows the
  order (the search's `makers/two_attempts_make_hole_two_values`,
  `Differs`).
- *Of two holes made in one space, which is bound to the other* is the
  language's order of holes (`Equation::order` of their values), which
  reads what their makers said; the place each was first made at in the
  space decides only where it finds two equal, which only the search's
  holes made where they stand reach (Machine.v `NewCell Hole`, `hole_of`,
  named by their place, which `Asking::NewHoleHere` makes for the corpus).
- *What it costs:* nothing the old naming did not. Over the measure, the
  solutions `order.rs` finds equal fall from 1,861 to 387, and the runs the
  order of runs finds equal from 163,094 to 155,944 (entry 5); the verdicts
  and frozen terms of every definition are the same.

Every requirement is a `require` of a question or a `post` of an
action, so it has a value the memory, the dedup and the log can name.
The engine's scope (`under`, `depth`, `variable_type`, `variable_value`, `in_force`,
`ask_on`, `Uses`) goes with the kernel at 8.5: the checker keeps its
context in its questions, and only the kernel reads the engine's.

**The memory**: every question's answer is kept, but one whose run ran
a round. Its record holds what the run read, asked and told, and the
actions it posted, by value: where the answer is taken again they are
posted again, and the dedup runs each once there, with the holes of that
place. No question makes a hole, opens an attempt or makes a choice, and
a block's question, whose rule is its try, keeps no record. An action
keeps no record, and what it does, its requirements among it, is no part
of its poster's. A run that ran a round stays unkept: `Memory.v` proves
a record takes again only a run with no round (`kept_kind`).

**The log**: a failure names the questions and the actions it was met
under, innermost first.

Each change is made in Machine.v and checked by the search, as every
change of the machine is.

### The elaborator's core

The core is the crate `luminus_elaboration`: the checker's language,
with rules for the questions about holes, the rule for `Unify` and the
language's `Equation` added to it. It reads the syntax and the names of
a module, and writes nothing a rule of the checker writes.

**The world.**
- The elaborator's rules share `Elaborating<'b>`:
  - the checker's `World<'b>`;
  - the statements of the block, the module's `Names`
    (`luminus_elaborator/src/names.rs`) and the run's `Program`, which
    are no rule of typing and move into this crate when the elaborator
    of today goes. What a name stands for reads only the syntax and the
    modules, so each table is complete before the run, and a rule reads
    it by lookups. `Names` holds no cache: how the file writes each
    member grows with its names, so it is `Shareable`;
  - the holes, the scopes and the solutions (below), each in a store
    that only grows.
- The checker's rules take a `&World<'b>`, and a language has one world
  (`luminus_rules/src/listing.rs:264`, `Rules<'w, W>`). So
  `luminus_rules` lists a language over a part of the world: rules over
  `W'` lifted to `W: AsRef<W'>`, each method that is given the world
  given the part. The checker's `language()` (`lib.rs`) becomes public.
  The elaborator lists it lifted, then its own rules: within `Typing`,
  the owner of `UnknownForm` (`questions.rs`); within `Conversion`, the
  owner of `Unify` (`features/conversion.rs:142`); and
  `.equation::<Equate>()` with its rule.
- **The block in work does not fit.** The checker reads it as a frozen
  `Block` (`world.rs:24`; `features/block.rs`, `declare` and
  `body_asked` read `world.block.declaration`). The elaborator's block
  has no term before its rules run. So the block in work becomes a
  table of members and their declarations:
  - the members, their names, kinds and clocks come from the syntax,
    written before the run (`frame.rs`);
  - the imports and the sites grow with the terms: a value written
    again (`rename`) reaches members and levels no name of the
    statement writes (`Sized`'s binder type reaches `Natural`). The
    store that grows numbers each as it is first written (below,
    Levels in the store that grows);
  - the list each definition of a cycle goes down by is found from the
    calls its body makes, a search of 8.4; until then the measure takes
    today's;
  - each declaration's terms are in the growing store;
  - `World::declaration(member)` gives the declaration with its
    source. The kernel's world fills the table from a `Block`.

**Holes.** Each hole is made with its description, `Hole`
(`hole(acting, description)`), read with `description(cell)`:
- **What it stands for.** One of:
  - a node of the source, with the names in scope there;
  - a binder a call leaves out, with the call's node and the binder;
  - the hole it was pruned from;
  - the type of another hole.
- **Its scope**: where it is read, an interned `ReadUnder<()>` (context,
  clock, refinements, depth), so the refinement it was made under stays
  with it (`syntax.md`, Unification).
- **Its type**, a hole made before it, whose description names the
  node it is the type of. The question that checks the hole posts that
  it fits, and `Unify` reads it with `Final` where it writes a function
  or prunes. A type hole has no type: it is compared whole, never
  applied.

In the core every hole is decided by unification. A hole one rule alone
decides comes with tokens and moves (8.4).

**What a hole is told.** Today it is `HoleTerm(Term)` (`holes.rs:44`),
which does not fit twice:
- The rule of `Equation` gets two values and must compare them where
  they are read. A term does not say where. `Equation::hole(cell)`
  (`luminus_rules/src/declared.rs:130`) is given no world, so the value
  of a hole cannot be looked up either.
- The engine binds a hole to a hole it is told (`Shape::Refers`)
  whatever their scopes. Case: `?a` made before a `match`, `?b` made in
  a branch with no fields, at one depth. `?b := ?a`, then `?b := t`
  with `t` true only under the branch's refinement: `?a` is `t`
  outside the branch.

So the value told is a `Solution`: `Hole(cell)`, or `Scoped(term,
scope)`, interned.
- `Unify` tells `Hole(b)` where the solution is `?b` at the solved
  hole's scope, and only there.
- `shape` reads `Hole(b)` as `Refers(b)`. It reads a `Scoped` as a head
  (the node's word) with its parts at the same scope; a mention
  `Unknown { b, .. }` in it has one part, `Hole(b)`. So two holes are
  one only where their scopes are one, and the engine's occurrence
  checks still see every hole a term names.
- Two values of one hole then have one scope, the hole's.

**What a definition asks.** The elaborator's block question
`ElaborateBlock` (a `BLOCK` question). Its rule:
- asks, in the order of the text, each member's signature in an attempt
  of its own, then each body in another, once every signature has
  ended. Each attempt makes the holes it decides: a hole is decided in
  the attempt that makes it.
- **Members read each other through facts of the block.** Once a
  member's signature attempt is kept, every hole it made is bound. The
  block's try writes the signature into the store that grows with those
  holes read through, a term with no hole, as freezing does
  (`GrowingTerms::write_into` writes the same walk into a `TermBuilder`;
  one walk serves both), and tells it as a fact of the block,
  `Signature(member)`, once. A body the same way, `Body(member)`: its
  definition, or only its declared type where the body failed.
  - **A reader waits on the fact.** Every read of a declaration of the
    block in work goes through `World::declaration`, and that read waits:
    a `Wanted` where a computation reads it, `Final` where a rule does.
    About twenty functions that read it are no waiting functions
    (`mention`, `former_of`, `constructor_of`, `shape_at_head`, `whole`,
    `is_constructor`, ...), and about fifteen read the table past
    `Reader::declaration` and its clock (`copies.rs`, `layout.rs`,
    `computation.rs`, `evaluate.rs`, `equality.rs`, `held.rs`,
    `properties/`). Each becomes a waiting read through the one read of
    a declaration. The kernel's world, made from a frozen block, answers
    it at once.
  - **Which fact a reader waits on** is fixed before it runs: a body
    unfolds the body of another member of its block only once that
    member's cycle has closed before the body's position
    (`Reader::unfolds`, `evaluate.rs`; `call_opened`, `computation.rs`),
    where it waits on `Body`; anywhere else it reads the signature. A
    cycle closes after its bodies are written, so no two bodies wait on
    each other; one that did would be a group the engine refuses as
    stuck.
  - So no order of the members is kept by any rule: the engine makes
    every reader wait for what it reads, and nothing runs twice. Each
    member is a task of the try's own, its signature then its body, all
    at once: a signature may unfold an earlier member's body (`a: Type =
    (); b: a = ()`), so a try that ran every signature first would wait
    for ever.
  - A reader of the member it checks never reads that member's facts:
    waiting on its own `Body` would wait for ever. The clock says it
    (Found writing the entries of a call, below). What it needs is a
    property of where it is asked, carried by the question. Whether a
    function is its member's whole body (`check_function`): the
    question holds the term that is its member's whole body
    (`Asked::body`), which the body rule gives; every part keeps it,
    and no part is its whole, so it says "whole" only of the body. The
    question asked of the term written for a hole moves it to that term
    where the hole was the body (`Asked::of_term`).
  - Three reads never wait: the rules of computation read as the world
    is made (imported lemmas only), the words of a fault, and one test
    helper (`declaration_at_once`).
  - Measured (`explore/core-member-facts`): readers that wait cost the
    checker 2.6% on the programs net (242.3G to 248.7G).
- **What a body sees of a member whose signature failed**: the
  question's refusal. The member binds its name to nothing
  (`language/errors.md`, What a run reports), and a body that mentions
  it is not checked, naming it, with no error of its own. A member whose
  body failed keeps its declared type: the question answers its
  signature alone, so its body's failure is not seen.
- runs a member that fails again with `attempt_in(Order::Source, ..)`,
  whose first fault is the member's;
- answers, for each member, that it stands or its fault.

The part of `admit_block` after the members (`block.rs`, from the
instance binders to the levels) becomes a question, `BlockEnds`, which
both block rules ask, over the members that stood.
- A member that failed keeps its declared type (`errors.md`, What a run
  reports), and nothing reads its body.
- **A definition with no written type does not fit `body_asked`.**
  `body_asked` reads the class of the declared type before the body is
  checked (`block.rs:262`). Where the type is found from the body, that
  read waits for the body, and the body waits for it. So where nothing
  writes the type, the signature's attempt makes the body hole, asks
  `Infer` of it and requires the type hole to be what it finds, then
  asks `Declare`. `Infer` is asked where nothing runs (`Standing::Erased`):
  the standing of a body is read off its type, which is not found yet,
  and erased is where the fewest things are refused; `Define` checks the
  body again at its own standing.
  - **`Define` follows in the same attempt.** The node is read once by
    its `Elaborate` (Questions and actions), so a second question of the
    body hole (`Define` checks it, `Infer` inferred it) reads the hole's
    type and posts that it fits; it reads no node again and makes no
    hole.
  - **The value is read with no type expected** (`Reading::Inferred`):
    its form sees none, whatever type it is checked against, so a
    binding of a block, whose sequence asks only `Check` of the value,
    reads it as the definition's body is read.
  - **The type hole is of the sort written at the definition's own
    place** (`Stands::Unwritten`): `Declare` and a sequence's binding
    infer the type of the type. The place is the statement's, not the
    value's, where a sort or a mention of the value stands: `x = Type`
    at the value's place would make the type a level of itself.
- A type written, or the signature of a function written with its body,
  under a `ghost` or `tracked` mark or none, is the type hole's node.
- **A body is defined against its signature as told**, the term read
  through, not the type hole: `Define` infers the declared type again
  at the clock of the definition, and asking of the type hole there
  reads the signature's node again in the body's attempt, with a kind
  hole of its own.

**A hole that stands for a node** has an action of its own,
`Elaborate(hole)`, posted by the function that makes the hole (`made`),
so the node is read once. Its function is chosen by the form of the node
(`.perform_for`), each in the feature of its form, as the checker's
rules are:
- it reads the hole's description, and waits on the head of the type
  expected (the type hole, with `Final`) only where its form needs it:
  the head for a constructor, the kind for a lambda, the callee's type
  for a call's entries;
- it writes one layer: the form, and a hole for each part, with the
  names in scope there, each made with `made`, which posts its
  `Elaborate`;
- it fills its hole with that term.

The checker's question of the term is asked by the question of the
hole, not by `Elaborate`: where the term stands (what is counted in it),
whether it is its member's whole body, and what it uses are properties of
where it is asked, which the question carries and the hole does not.
Asked at the hole's scope, the term lost them: the core missed the
`Recursion` of two members that mention each other, which only a body
read where it runs counts.

It computes no type. A `match` takes its motive as a hole made outside
it, mentioned under the scrutinee's binder: unification with the type
expected, or a branch, decides it (`syntax.md`, The motive). A form that
needs the type expected waits for it; where nothing ever tells it, the
group is stuck, which is LUS2002 at the node, as Lean reports a dotted
name whose type is not known; a form that has a default takes it in an
action of a later stage.

The checker's questions about a hole (`Check` and `Infer` of an
`UnknownForm`) make nothing and read no node. Each reads the hole's
description, and first says what it knows: where a type is asked, the
hole's type must fit it (a `Converts` that meets the type hole and posts
`Unify { Fits, .. }`). For a hole that stands for a node it then waits
until the node's `Elaborate` fills the hole, and asks the checker's
question of the term written there, as it was asked; a refusal is placed
at the node. Any other hole answers its type, below.

**A hole no node gives** (a binder left out, a type, a pruned hole):
- `Check { ?x, context, T }` requires the type hole to be `T` and
  answers `T`, with no use. A binder that runs is never left out, so it
  stands where nothing runs.
- `Infer` of it answers its type hole, with no use, as `Check` does: it
  does not wait on its value, which unification may need the type to
  find.

**How a term the elaborator wrote is checked.** By the checker's
questions of it, and by nothing else. A solution `Unify` writes is no
question's subject: both sides it came from are well typed, as in the
elaboration-zoo. Under the measure the frozen block is admitted by the
checker as any block is, so an ill-typed solution shows as a difference.

**`Unify`** is an action of `Conversion`, performed by the elaborator:
`Unify { comparison, pair, member }`, the comparison (`same` or `fits`)
the conversion met a hole in, the pair as it met it, each side as it
stands, with the clock it read under, which says what unfolds. Its
function is a loop: it reads each side at its weak head, with the holes
filled read through, and does one of: the two are one; it fills the
flexible hole; it prunes a hole and reads again; it posts a `Unify` for
each pair of parts; it waits (`any_filled`) on the holes that may
unblock it, and reads again; it refuses.
Each time it reads again a hole it waited on was filled, which is what
ends the loop. A side whose head is `Head::Hole { cell, scope }` with a
spine is flexible.
- **Pattern.** The values of the scope and the spine are distinct
  variables. `invert` maps each to its place: O(n log n).
- **`rename`.** The other side, as it stands, is written into the
  growing store under the hole's scope, with one binder for each spine
  argument, by that map.
  - It writes the folded form: a mention's neutral as the mention. A
    side opened at its weak head would have lost the mention already
    (`g: Natural = .Successor(two)` would write `two` unfolded).
  - A variable the map lacks is a conflict where it stands rigid.
  - A hole `?c` met is written as its mention, with each variable of
    `?c`'s scope sent through the map. A mention carries a variable for
    each variable of the hole's scope, a renaming, as the terms' proofs
    have it (`scratchpad/proof/terms/`, a mention with a term for each
    variable of the scope); `Unknown { unknown, under }`, which reads
    the scope as a prefix of where it stands, becomes that.
  - The solved hole met again is a conflict, once the neutral around it
    is unfolded.
  - The functions for the spine take their binders' types from the
    context, and their kind from the solved hole's type, read with
    `Final`.
  - Cost: O(the nodes written).
- **Prune** keeps the refinements of `?c`'s scope on the variables it
  keeps, renamed over them, where the value of each names only those
  (`pruned_scope`, a function of the checker). It makes a hole, so it
  is part of performing `Unify`, with its `Acting`: `rename` hands the
  prune back (`Unification::Prune`), the function makes the hole, fills
  `?c` with it, and reads the pair again with `?c` filled, which `rename`
  reads through wherever it meets it.
- Where the map lacks variables of `?c`'s scope, a hole `?d`
  is made over the ones it keeps (its type the rename of `?c`'s), and
  `?c` is told `?d` mentioned by that renaming. Pruning renamings is the
  zoo's rule, whole.
- **Flex-flex.** The hole made deeper is solved; where its spine is no
  pattern, the other is. One hole with two spines prunes the places
  where they differ.
- **An unbound hole met by `fits`** is filled with the other side, each
  level where `fits` allows more than `same` made new at the hole's
  place, and that term is required to fit (task 14).
  - **Question: the class of a sort at a hole.** `fits` reads a sort by
    its level alone, so a sort of any class fits, and the solution keeps
    the class of the side met. Which side comes first follows the order:
    `?X`, the type of `Option(tracked Token)`'s argument, meets
    `tracked Type` from the argument and `Type` from `Option`'s binder,
    each `Unify` fills it at `?X`'s one site, and the equation compares
    the two with `same`, a conflict (`usage/marks_inside.lus`, `token`,
    `sorted`; the only two of the measure where the class alone parts).
    The class has to be left open as the level is, and decided by a
    comparison `same`, or else by a default of the last stage, the class
    met, which the frozen block then holds. A term holds a class and
    leaves none open, and `Form::Sort` is read by the kernel of today.
    - **A hole for the whole sort does not serve.** Measured: the
      solution written with a hole of its own for the sort, at no
      variable, `same` writing it at its site of the class met, `fits`
      comparing it by that level with no wait, and its default a
      `DefaultTerm`, took the definitions today stands and the core
      refuses from 213 to 311, the stuck ones from 23 to 126. A reader
      of a type hole's head (a form that reads the type expected,
      `played_at`) waits on the sort's hole until the last stage, though
      its head is known: a sort.
    - **What it needs: an open class in the checker's values**, as a kind
      waits in `Head::KindHole`: a sort whose class waits on a hole of
      the class, so that its head is read at once and only a read of the
      class waits; `same` meeting it requires `Unify`, which tells the
      class (a case of `Solution`, as a kind is), and the default tells
      the class met. The term written for it is still a hole, told a sort
      of that class at the solved hole's site, which freezing writes.
- **Tell.** `fill(acting, ?a, solution)`, by this function alone.
- **What waits.** Anything else waits on every hole that may unblock it:
  the flexible hole, which another action may fill, the hole at the head
  of each scope value or spine argument that is no variable, and a hole
  met in the other side whose scope holds one. For each such hole the
  action is posted again with that hole among the holes it knows filled
  (`Unify` carries them, in the order of their names), and that action
  reads the hole with `Final` before it reads the pair. A wait on any of
  them with `any_filled`, then a reading with "every hole filled read
  through", needs a read of which holes are filled now, which follows the
  order of the steps; reading each with `Final` instead waits for good on
  the one never filled. So each hole is waited on by an action of its
  own: one deterministic run each, and posted by value, the action that
  knows a set of holes filled is one, whichever order reached it.
- Inversion of a function defined by `match` and the last try of two
  calls of one function are items of the stages (8.4).

`Equate(Solution, Solution)` is an `Equation<Elaborating>`, an action
owned by no feature. Its function reads the two terms at their one scope
and requires that they are the same (`Converts`). A refusal there is
placed at the hole's node by its function, while the hole lives, and
the engine's `Failure::Unequal` carries it with the hole.

**Faults.** A member's fault is read off its own work, and no rule has
a field to fill for it. A member that fails is run again in an attempt
in the order of the source (`attempt_in`); the engine refuses that
attempt with what it met first, which its world says as a fault, given
the questions and actions it was met under, innermost first
(`Runs::failed`, `luminus_elaboration/src/faults.rs`). Its steps go in
one order, so what it met first is the first in the source in every
order the engine runs in. The member's verdict is that refusal, and
nothing reads the log.
- **Its member** is the `ElaborateMember` it was met under, whatever a
  rule wrote: a fault of a member's work never lacks one.
- **Its place** is set while the hole lives (`FaultAt::Node`): a fault of
  a form at its node, by the form's function; a refusal of the
  checker's question of a node's term at the node, by the question of
  the hole; a conflict of `Unify` at the node of the hole at the head of
  its pair as its comparison met it, the first in the source, which is
  the action's value and so the same in every order; a conflict of the
  equation at its hole's node. Else it is the node of the innermost
  `Elaborate` it was met under, which carries its hole, its node's place
  and its member.
- A group stuck on holes is LUS2002 for the hole its tasks waited on
  that stands first in the source (`syntax.md`, What is left out), at
  the node it stands for or was made at; so is a hole whose only
  solution would hold itself. A binder a call leaves
  out that nothing decides is counted apart, as the stages after
  unification are not written.
- A prune that cannot be made (`pruned_scope` finds a kept type naming a
  variable dropped) waits on the pruned hole and the flexible one, as
  any pair no rule fits: refused at once, it would refuse where another
  equation told one of them first in one order and not in another.
- **The block's ends** are asked in an action of their own (`EndBlock`),
  run again in the order of the source where they fail, so a conflict
  there is a refusal too. One that names a member is the one error of
  its statement; one that names none, or a refusal of the block's
  levels, is each member's that stood. Where in the source a fault of the
  ends is placed is not built: they read terms written through, which
  say no node.

**The forms first.** These programs are elaborated end to end, the
library taken from the elaborator of today:
- `tests/elaboration/naturals.lus`:
  - a `type` with constructors and `Self`, and one with a parameter;
  - a binding with a written type;
  - a function with its signature, its kind found;
  - mentions of members and of locals;
  - calls whose entries are all written, by place and by name;
  - `self`;
  - `.Name` and `.Name(..)` by the type expected;
  - `match` on a variable, with patterns that bind fields.
- `tests/elaboration/unify_pattern.lus`: a binder left out (`= _`), a
  function type as a binder's type, and `Unify` with a spine.
- `tests/modules/prelude/`:
  - `proposition type`, and a constructor with an index
    (`Self(left, left)`);
  - `.()` and `.(bits = one)`;
  - `#[role]`;
  - modules reached by name, and a module taken apart by a pattern;
  - the LUS1004 of `Names`.

  `of_a_call` needs a hypothesis (8.4), and stays a difference.

**The first tasks.**
1. **A question names its source.** `Asked` gains a `source`
   (`world.rs:446`). Each `world.block.form(asked.term)` (as at
   `features/functions.rs:440`) reads `world.source(asked.source)`. A
   part has its whole's source (`Here::part`), and `World::declaration`
   gives a member's.
2. **A mention carries a renaming**, and **a writer refuses past its
   binders.** `Form::Unknown` holds a variable for each variable of
   the hole's scope. The writes of `GrowingTerms`
   take the depth they write at and refuse a variable or a hole's
   mention past it, as `free_range` (`growing.rs:140`) already measures.
   `NodeTerm` reports it at its node.
3. **`rename`**, above. It is the checker's first quote, so it lives in
   the checker (`rename.rs`), where the nodes of values are read.
4. **`holds_a_hole` sees written terms.** It moves from `Value`
   (`luminus_rules/src/values.rs:46`), which has no world, to the fact's
   `Join<W>`, which is given one. The checker's facts answer it with
   `World::mentions_hole`.
5. **A written term has no order.** `Term` drops `PartialOrd, Ord`
   (`luminus_terms/src/form.rs:13`). The compiler lists each place that
   ordered by one, and each orders by what the text gives (a site, a
   member) or keys a hashed map.
6. **A kind may wait on a hole.** `known_kind` refuses
   `Kinded::Waits` (`evaluate.rs:1139`). A function type's value holds
   such a kind as its hole, a reader reads it with `Final`, and
   conversion that meets it requires `Unify`. A kind hole is told a
   kind, a third case of `Solution`. The language finds a kind where no
   mark is written (`theory.md`, before Rules). The kind is part of the
   term, which the program did not write, and in a cycle it is the least
   of several that agree with the classes: a choice, so the elaborator's.
   It writes it in an action of its own (`FindKind`,
   `forms/functions.rs`), from the classes the checker reads
   (`kind_read`), and the checker checks the function type as of the
   kind told. The hole is decided by that rule alone, so unification
   waits on it, as on a node's hole. A signature's function type that
   writes no mark names a site of its block instead, no hole: its kind
   reads the classes of the block whole, which a `type` whose field it
   is reads again, so it is a question (`KindAt`) that settles in
   rounds. Its value is a function type of that site
   (`FunctionKind::Site`). Nothing that opens a value reads the kind; a
   reader that needs it asks once the signature's holes are told, and a
   comparison needs it of the block's end, which checks it as it reads
   the facts about levels (`Need::KindIs`).

   **Open: where a false need stands.** A need, a kind's or a level's,
   names only the member whose question recorded it, so the fault of one
   that is false at the block's end stands at the member, where today's
   stands at the node of the comparison. Three ways were tried and fail:
   - *A tell placed where it is told*: the engine hands the world the
     questions and actions the teller is under, and the world places the
     need at the innermost node, as it places a fault. The value of a
     tell then depends on where the teller stands, which changes
     Machine.v's `Tell`, and `DMemory.v`'s theorem that a question asked
     again gives the same tells becomes "the same tells, each placed
     where told", and the search with it: too much for where a fault
     stands.
   - *The need carries the term it was asked of*, placed at the end at
     the node the term was written for: a leaf term (a mention of a
     member) is written for many nodes, the store of values cannot be
     walked while shared, and a map from term to its least node, kept
     the same in every order, is a fact told for each node, which every
     block pays for a fault few have.
   - *The node in the question* (`Asked`): a place inside the structure
     of a question, which splits its memo; or each need handed back up
     to the node that asked it, which every rule of the checker would
     have to carry.

   A hypothesis for a later session: the end knows which needs are
   false, the same in every order. A run again in the order of the
   source, with that set known, turns the recording of a false need
   into a conflict where it is recorded: the join of what was told
   refuses it (`Met::Clash`), and the fault mechanism (### Faults)
   places it at the innermost node; only a failing block pays. What
   stands in its way:
   - Levels fail together, around a cycle: no one need is false. The
     run again would have to add the needs in its order to a system
     kept as it goes and refuse the first that leaves it with no ranks,
     an incremental search in the failing run only.
   - The need recorded again must be known as the same one. A kind's
     site is a name made by its run, and a level's site a site of the
     store that grows, both new in the run again: a false need would be
     named by what the source fixes (the place of the site's function
     type, the path of the level) rather than by the cells of a run.
   - A clash of the levels' join is today a fault of the elaborator at
     the innermost node (`faults.rs`); it would be read as the need's
     fault (`KindDiffers`, `Level`) where the fact clashed is the
     block's levels.
   - Some needs are recorded by the block's ends, outside every member
     (the fields of a `type`, `features/levels.rs`): no node is around
     them, and they stay at the member.

   **Open: three reads of a site's kind inside a member.** A comparison
   that keeps no needs (`Levels::Aside`), the unification of a kind hole
   with a function type of a site (`rename.rs`), and a cast between two
   function types (`equality.rs`) read the site's kind (`KindAt`), where
   a comparison inside a member records a need. Each is the read that
   hung before the needs; no program of the measure meets one now, but
   nothing keeps one from waiting on its own member. Either each records
   a need, or it is shown that the kind is answered wherever it is read.
7. **Whether a value mentions a hole is a bit.** A term of the growing
   store gets its bit when it is written: set for `Unknown`, else the
   bits of its parts. A value gets its bit when the store keeps it, from
   its parts and from the terms of its closures. Each bit sits beside
   the node, by its handle. `World::mentions_hole` reads it, and
   `holes::Mentions` goes.

The section adds four:
8. A language over a part of the world (`luminus_rules`).
9. The block in work as a table of members and declarations, and
   `BlockEnds`.
10. `Solution`, its `shape`, and the hole in `Failure::Unequal`.
11. A definition with no written type: its body is inferred first.
12. Found building the first tasks (`explore/core-checker`):
    - `rename` hands a prune back to its caller, which renames again,
      since a reader cannot make a hole. It makes the pruned hole where
      it stands and goes on.
    - The arguments of a hole's spine are pruned as the values of its
      scope are, where today they are read as rigid.
    - What a hole is told is the `Solution` (task 10), with a third case
      for a kind, where today `Wanted::Hole` reads a raw `u64` and the
      reader decides.
    - A fault of the levels names the term of the first question, in
      the order of the source, that told the fact; today it names only
      the member, since terms have no order.
    - Steps 8.2 and 8.3 cost the checker about 7% on programs that make
      no hole (226.1G before them, 241.7G after `explore/core-checker`,
      measured in separate builds). Where it goes is not known; it is
      for when speed is worked on.
13. A language has one equation: declaring one over a lifted listing
    whose part declares one is refused when the language is compiled
    (`Language`, `luminus_rules`).
14. Found by the first measure (`explore/core-first-program`), each a
    defect of the core that every form written on it would meet, so
    each comes before the forms of 8.4. Built (`explore/core-task-14`):
    - **A block's fact read whole told inside an attempt** is held in the
      attempt's layer (below, A block's fact told inside an attempt).
    - **A conflict is placed at the node that asked it.** A conflict a
      checker's rule meets on the term `NodeTerm` wrote for a node names
      that term, and a term does not say its node: it is interned by
      shape, so one term serves every node of that shape (every mention
      of `two`). The log of a conflict keeps the questions the task that
      met it was asked under, innermost first, out to its block's
      (`Machine::failed_under`); a task of an equation is asked under its
      own question, then under the tell that made it. The elaborator
      places the fault at the innermost question of a hole that stands
      for a node (Faults). The questions stay shared by shape; where a
      question was asked is the run's, kept beside it, as Lean keeps the
      syntax it elaborates beside its terms (`withRef`). In the order of
      the source the first asker of a shared question is the earliest
      node that asks it, so the fault is the first in the text. Carrying
      the hole in the question would share no question between two nodes
      of one shape; asking each node's question in an attempt of its own
      decides a hole made outside it, and waits for ever.
    - **Positivity runs at the block's end.** `names_declared` reads the
      block's definitions through their bodies, and a constructor's
      `Declare` sees only their `Signature`; reading `Body` there would
      make a signature wait on a body of its own cycle. So it is asked in
      `BlockEnds` of each member that stood (`Positive`), once every
      `Body` is told; `Declare` asks of a constructor only the class its
      `type` states (`Constructed`). LUS5004 names the field by its place
      among the constructor's fields, and the measure places it at the
      field's node. A fault of the ends that names a member is the one
      error of its statement: the core's block asks the ends again over
      the members of the other statements.
    - **The first conflict in the order of the source.** While the
      earliest task of an attempt in that order waits on facts made
      outside the attempt (a member's `Signature`), work outside steps
      before any later task of it: no task of the attempt tells such a
      fact before the attempt is kept, so the wait ends by work outside,
      or the group is stuck as a whole and that is its fault. A later
      task steps only where nothing outside can. A wait on a fact made
      inside the attempt lets the next task step, since a later task may
      be its teller.
    - **Every task works for the block of its space.** A stuck task is
      logged under that block (Machine.v `waited`, `block_around`).

    Found while building it, and left:
    - **A comparison that fits meets a hole and loses cumulativity.**
      `fits` that meets a hole requires `Unify`, which compares as
      `same` once the hole reads through. `Alias: Type = Kinds`, with
      `Kinds = type { Make(value: Type) }`, is refused so: the body's
      type is the mention of the member's type hole, so checking `Kinds`
      against it unifies the hole with the sort of `Kinds`, one above
      the site `Type` is written at, and the equation with `Type` fails.
      The `Mismatch` of `levels/basics.lus` and `levels/variance.lus`
      look like the same. Decided: `Unify` carries the mode it was
      required in. A side that reads through to a bound hole is compared
      in that mode, so a written type stays as written. An unbound hole
      met by `fits` is told the other side with each level where `fits`
      allows more than `same` made new, at the hole's place, and that
      term is required to fit. This is the most general solution, so the
      order the hole's equations come in does not show: told the met term
      as it stands, as Lean does with no cumulativity, the hole would
      then refuse a written type that comes after it, and accept it where
      it came first. Rocq does the same: an evar solved in a problem of
      cumulativity is given fresh universes (`Evarsolve`,
      `refresh_universes`).
    - **`Constructed` reads the class of each field where the block is
      whole** (`whole_clock`), as positivity did: for a `proposition` or
      `free` `type` whose field reads a definition of its own cycle, a
      signature would wait on a body. Not met by the programs net.
    - **Stuck on holes**: `inductive/indices.lus` (`two`) and
      `levels/structures.lus` are refused as stuck on holes of the core,
      with no fault.
    - **A signature waits on itself through the kind of a function
      type** (`termination/fuel.lus`, `Tree` and `Fuel`; in
      `usage/kinds.lus`, `Holder`, `Other`, `Alone`, `Pictured`). A
      constructor's field `function (index: Natural) -> Self` writes no
      kind. The elaborator finds it (`FindKind`) from the class of the
      result, read where the block is whole; the class of `Tree` reads
      the signature of each of its constructors, `Branch`'s among them,
      whose `Signature` the try tells only once the attempt that asks has
      ended. The class and the kind are a cycle: the field is `ghost`
      where the function is erased, and the function is erased where
      `Tree` is `ghost`. The group is stuck, LUS2002 at the function type.
      The kernel of today finds such kinds as the least that agree with
      the classes: one found while the `type` lacks constructors stands
      at the least so far, and once the type is whole all are found
      together, up until none rises (`kinds_owed`,
      `luminus_kernel/src/rules/count.rs`). What the core lacks, found by
      the programs of `usage/kinds.lus`:
      - **The least first, checked at the block's end, refuses a
        program.** `Holder = type { First(run: function (word: Word) ->
        Self), Second(resource: Resource) }`: taken least, `run` is
        erased; `Second` makes `Holder` used once, so the language's
        kind is `Runs`, and a check at the end would refuse what the
        language accepts. A kind taken while the type lacks a
        constructor is no verdict.
      - **The kind must be found after the signatures it reads are
        told.** The least that agree is found once every constructor's
        signature is there, its own among them. So a signature's
        `Signature` must be told before its kinds are decided: a member's
        facts may name a kind hole, and freezing reads it through at the
        end. Today a hole made in an attempt is decided there, and a task
        that waits on a fact made outside the attempt keeps it active
        (`luminus_machine`, `Space::active`), so no attempt can hand a
        kind to the try.
      - **The cycle between the kind and the class is a cycle of
        questions.** Once the signatures are told, the class of `Holder`
        reads `run`'s kind, which reads the class of `Holder`. Read
        through the hole with `Final`, it waits on itself. Read as a
        question with an assumption, as the class is
        (`Question::assumption`), the engine's rounds give the least that
        agrees, as `kinds_owed` does: the class rule, meeting a kind hole
        of a function type, asks the kind as a question the elaborator
        answers (as `UnknownForm` is), and `FindKind` tells the hole that
        answer.
      - **A signature whose own check reads the kind waits for the
        block.** `Pictured`'s `image: Image(Self, run)` compares `run`'s
        type with `Image`'s binder, which reads `run`'s kind, inside the
        signature's attempt, before the kind can be found. That
        comparison is a check that needs the block whole, and goes at the
        block's end, as positivity does.
      Each is a change of where a fact may stand or where a check runs,
      and the first needs the engine's attempts to hand a hole to the
      try. To decide with the engine's session.

**Levels in the store that grows.** A level of a block is a site
(`luminus_terms/src/levels.rs`).
- **Where a site is made.** The store that grows makes a site where a
  rule writes a sort, or a mention of a member whose block has levels,
  keyed by the node of the source it is written at (`SourcePlace`). So
  what a rule writes is a function of what it reads, as its answer must
  be, and a node written again stands at the same levels: a constructor
  writes the parameters of its former again, and the two fit with no
  fact told. A site made anew at each write fails both: two answers of
  one `NodeTerm` differ, and each constructor of a `type` with a
  parameter tells a fact of levels where it is checked (below).
- **What `rename` writes.** A sort, and a mention of another block,
  read under an instance is written at the site of its path from the
  block in work, which the store names with the member mentioned at
  each step (`World::path_written`). A level at a `max` or some steps
  above a site is no term the store writes yet: `rename` refuses it by
  name, as every form it does not write, and the rule for `Unify`
  counts it apart (`Unification::Unwritten`), never as a conflict.
- **How the checker reads them.** While the elaborator writes the
  block, the block in work's sites and imports are the store's
  (`World::work`): its rules read the paths, and tell their facts on
  these sites as on a frozen block's, and `levels_settled` finds the
  table.
- **Freezing** writes each site of the store as a site of the builder,
  numbered as first met, with the import mentioned there
  (`WrittenSites`). The checker that admits the frozen block finds its
  own table, so the core's is not written into it.
- **The store numbers its imports and sites by place** (`Interned::
  by_place`, `Arena::by_place`): the number of each is its handle's, in
  O(1).

**A block's fact told inside an attempt.** The core runs each member's
signature and body in an attempt of its own inside the block's try
(What a definition asks), and the checker's rules tell the block's
levels (`LevelsTold`, `table.rs`) wherever they run. Were the tell in an
attempt an ask, as for a fact the try alone tells (Machine.v C1), it
would wait for a teller that never comes, and the attempt would be stuck
with no fault: `Alias: Type = Kinds`, with `Kinds = type { Make(value:
Type) }`, whose mention's sort must fit `Type`, a fact no term shows.

A block's fact read whole is taken in the frame of a group inside the
block's try (Machine.v `takes_tell`). An attempt's tell is judged against
its view and joined into its layer. Kept, the layer is joined into the
group around fact by fact (Oz's merge, Schulte 2002: a space's store is
told to its parent when it is merged). Failed, it is dropped, and what a
member that failed told of the levels goes with it.
- **Why the tell is no ask.** An attempt asks a hole made around it
  (its script) because binding it is a choice that belongs to the frame,
  which must not be made by whichever attempt runs first (Lean's depth of
  metavariables). A fact of the block is no choice: it is what a rule
  found while checking the member, as a level its term needs. If the
  member stands, the block needs it; if not, it goes with the member.
  Nothing but the member's own rules could tell it, so an ask waits for
  ever.
- **Why only a fact read whole.** Held in an attempt, a fact shows the
  order of the run in two ways, and a fact read whole has neither. A read
  in the try that saw it before the attempt is kept would see less in one
  order than in another; every read of a fact read whole waits for the
  try to freeze it, once every attempt in it has ended. A join that
  refuses gives the conflict to whoever meets the two values first: the
  attempt, where the try held its value first, so the attempt is given up
  and the member goes another way; the try, where the attempt was kept
  first, so the block is refused. The catalogue's `greedy_is_unwritable`
  and `waking_order_alike` (`../proof/catalogue/Orders.v`), whose facts
  are told once, end apart in the two orders when every block's fact is
  held so. The join of a fact read whole never refuses: it is a set that
  many rules add to (`LevelsTold`, the union). So any other block's fact
  told in an attempt stays an ask.
- **A reader inside the attempt.** An attempt that reads whole a fact it
  told reads what the try froze, without its own part, and its keep then
  moves the frozen fact: the fault of the rules, in every order
  (`wide.ml`, "a total told in an attempt and read whole in it").
- **What changes in the machine.** The tell of a block's fact steps where
  `takes_tell` holds (`made_here`, or a fact read whole and the frame
  inside the block's try); freezing still reads `made_here`, the try
  alone. The theorems that read C1 (`ends_alike`, freezing,
  `DiamondRounds.v`, `blocks_keep_to_themselves`) are to be proved again
  with it (`../proof/rules/README.md`, What is left); the search checks
  the machine meanwhile, with `layers_home` and `layers_on_way` restated.
- A trial and a round already hold their tells of a block's fact
  provisionally. That stays as it is.

The other way, an attempt whose answer carries what its rules told for
the member's task to tell in the try, needs every rule of the checker
that tells a fact to carry it in its answer. That is a copy of the
engine's layers in every answer.

**Found writing the forms of a function and a block**
(`explore/core-functions`).
- **A hole made in an attempt's body is named as one its waiter makes.**
  A frame's attempt runs its body at the next place itself, not under
  it, and its waiter goes on at the place after (`open`, `task.rs`;
  Machine.v `attempted`, `at_ := n` but for a trial). So a body's second
  step and the waiter's first are one place, and a hole each makes there
  is one cell. A member whose attempt failed and ran again in the order
  of the source made a third hole where the first run had made its
  second: the entries of the holes (`Filled`) were filled twice. The
  core now makes at most two holes in a member's attempt (`run_of`).
  The engine's fix is one line, the body at `0 :: n` for every attempt
  but a try, as for a trial; Machine.v and the corpus change with it,
  and the core's bound of two holes goes.
- **A side met with a hole is not opened.** A comparison that requires
  opened both sides at their weak heads before it looked for a hole,
  and the rule for `Unify` opened both again; `rename`, meeting a hole in
  a side, opened the side at its head. Each unfolds a call, and a
  recursive definition on a variable unfolds without end
  (`tests/termination/fuel.lus`, `kept`: `Is(spend(n, fuel))` written
  twice, each with holes). Now (`convert.rs`, `rename.rs`):
  - a side at a hole as it stands goes to `Unify` with the other as it
    stands; two calls of one definition are compared as written before
    either is opened; then each side is opened, and a hole met behind
    one goes to `Unify` with that side opened to it;
  - the rule for `Unify` reads the told holes at each head and opens
    nothing else: two rigid sides go to the stages of the comparison,
    as written first;
  - two calls of one definition are compared as written where they
    mention holes, by a test that reads each hole it meets once told.
    A value written with holes waits on them wherever it is read, told
    or not, so a shortcut that refused them refused every call the
    elaborator writes;
  - `rename` reads the told holes at the head of a side before it opens
    the side, so a call a hole stands for is written as the call;
  - a hole met with two spines is pruned, and the pair waits on it, to
    be read again with it read through: read again at once, it met the
    same hole and pruned it again, without end.
- **A hole under a binding.** The checker binds a variable of a
  sequence with its value, so the values of the scope of a hole written
  after `a = n` are `[n, n]` where it is mentioned: no pattern. The
  inversion leaves out a place of the scope whose value is the
  binding's, and the solution names the variables the value names,
  which is what the binding is (elaboration-zoo applies a fresh meta to
  the bound variables of its context, never the defined ones). So the
  hole's scope says which places a binding gives a value, and binds each
  to it exactly where the checker does, for `Equate` compares a hole's
  two values at the hole's scope: the form's term for `{ a = n; a }`'s
  result is `a`, the inversion's `n`.
  - **What a binding gives is a hole the elaborator fills.** The checker
    does not always give the name its value: a binding whose value runs
    a call that is no term gives a new value (`syntax.md`, Blocks). That
    is the rule `binding_gives` (`sequences.rs`), a function of the
    value's answer. The block's form makes, for each binding, a hole of
    what it gives (`Stands::Binding`), at the scope that binds the name
    with no value, before the value's hole, which names it; the scopes
    after the binding bind the name to that hole. The question of the
    value's hole, which the checker asks where it checks the binding,
    posts `Give` with what the rule says of its answer, and `Give` fills
    the hole: the value's hole, or the variable itself. A hole made
    after the binding is made at once; what reads the name, the
    inversion among them (`rename.rs`, `left_out`), waits on the hole.
    Unification waits on it too, as on any hole one rule decides.
  - **Two standings give one answer.** A definition with no type is
    inferred where nothing runs, then defined at its own standing, so
    the value's hole is asked twice. The rule reads only whether the
    value runs a call that is no term, which rule 6 finds with no read of
    the standing (`actions.rs`, `called`), so the two agree; two that
    differed would fill the hole twice, a conflict at the binding. No
    binding of the measure is asked at two standings.
  - A prune that kept every place made `nested` grow without end: one
    hole met with two spines, one at every place once the holes told
    were read through, was pruned to all its places, a hole equal to the
    one pruned, met again as it was. A pruning now drops a place or is
    none (`Pruning::dropping`), and two spines one at every place are the
    same.
- **A call on a piece of a variable does not unfold** (`syntax.md`, When
  a definition unfolds): where the argument at a parameter of the list a
  cycle goes down by is a projection or an application of a variable,
  the call would go down without taking a constructor apart, and so would
  the call its body makes. The kernel of today reads it (`piece_of`); the
  checker reads it where a call is opened (`computation.rs`,
  `goes_down_on_a_piece`), so `spend(n, fuel)` compared with `.Zero` ends
  (`tests/termination/fuel.lus`, `stuck`).
- **`self` in a function inside a body** names that function, which
  needs a binding that calls itself (a join point): such a function is
  counted apart, as one with a label or with no result.

**Found writing the entries of a call** (`explore/core-entries`, the
first mechanism of 8.4, `forms/entries.rs`).
- **Its boundary.** It places the entries of a call or a constructor on
  the binders of the callee's type, which the form asks of the checker
  where nothing runs, and gives every binder a hole; a default `= e` is
  an action of the last stage. It writes binders declared with `= _` and
  `= e`. Not in it: a call of the function of an operation on two
  operands, a form chosen by the role (mechanism 2), counted apart; an
  argument that gives a new value, which today binds in front of its
  statement (mechanism 6), refused by the checker as `NewValueInside`; the
  stages between unification and the default, whose binders the measure
  counts apart where a member is stuck first on one.
- **Unify filled a kind hole and returned**, so two function types whose
  kinds met at a hole compared no binder and no result; the pair is read
  again.
- **An attempt was kept with a hole it made open** where nothing inside
  waited on it, and the member read it after, so the block hung. Each
  member's attempt reads its terms through before it ends.
- **A rule read its own member's `Signature`** to learn whether the
  function type was a constructor's (`defaults_stand`); the property now
  travels in the question, `Asked::whole`, as the whole body did.
- **No rule of a member reads its own member's facts.** Every read of
  the block in work goes through the reader's `Clock`, whose fields are
  private: a declared type's clock does not declare its member, nor does
  the clock of a value read to find its type where none is written
  (`MemberPart::Found`), and no body unfolds a definition of its own
  cycle, so none reaches the member's own `Signature` or `Body`. A read past what the clock shows of
  a definition (a former's constructors) takes the clock too, and a
  member the clock does not declare is not read. The clock where the
  block is whole is made only from `Ends`, which the block's try and its
  end hold (`features/block.rs`); the questions only the end asks
  (`Positive`, `StatedKnown`, `Copied`) are made from it. Three checks
  that needed the block whole moved to the end:
  - what a check owes of a class in a declaration of a `type` that lacks
    constructors at its clock (`World::declaring`: `Fits`, the defaults
    of a function type, `Stated`, `Constructed`, a key's type): it is not
    judged there, and the end asks the declaration again at the whole
    clock, as the kernel of today judges such obligations once the
    `type`s are whole (`count.rs`, `oblige`);
  - what the checker computes (`Computed`, a call of a function the
    checker runs, a `constant` binding), which reads the bodies of the
    member's own cycle: the reading of each copy at the end, the
    definition's own among them;
  - the value of a definition that is no function (`formed`).
  The one read past a member's clock left is the classes the kind of a
  function type reads (`Clock::kind_found`, `kind_read`), the open
  question above.
- **A callee's type that is a function type only through a rule of
  computation** is not read as one by the checker in the core
  (`computation/polymorphic.lus`, `called`): it was `Malformed` before,
  and is the form's LUS2010 now.

**Found writing a form chosen by the role of the head of a type**
(`explore/core-roles`, the second mechanism of 8.4, `forms/roles.rs`).
- **Its boundary.** A number at the `Natural`, an integer type of a
  closed sign and width that holds it, or the `Integer`; a comparison
  `==`, `!=` where a sort is expected, `Equal`, `Same` at floats, `Not`; a
  lambda over the binders of the function type expected; `.Name`, as
  before. A number and a comparison with nothing that tells the type take
  their default in the last stage (`DefaultTerm`). Counted apart, each
  needing a later search: a number whose fit is decided, at a part or a
  rational, at a float; an order, whose `Order` the table gives; a
  comparison that decides, by the table; two numbers of two systems,
  which meet through a view; two addresses; a lambda's parameter that is
  a pattern; `.()`, a tuple, a list.
- **A value has identity and no equality** (`luminus_structures`,
  `Identity`): comparing two values with `==` does not compile; whether a
  value is a variable is read off its weak head (`Reader::is_variable`).
- **A hole that stands for a node is decided by its form alone.** Unify
  solved it where it met it first, and two holes told as one were one
  class: a number's hole took the other side of an equation, and freezing
  wrote whichever came first. Unify now waits on it (`unify.rs`).
- **A solution is no question's subject.** A number stated the type its
  type hole was told, which held a mention of another node's hole renamed
  deeper, and the checker asked a question of it out of place. It states
  its type as the mention of its own type hole, which the member's attempt
  reads through where it freezes (`settled_through`).
- **A hole told two values that convert keeps the first, and freezing
  writes it** (35 of the measure's 43 differences between orders, each a
  definition in one drawn order). `.Reflexivity` against
  `Equal(next(3), 4)` compares `Equal(?T, ?x, ?x)` with it, rigid against
  rigid, and `needed` (`features/conversion.rs`) posts a `Unify` for each
  part met at a hole: `?x` against `next(3)` and `?x` against `4`. Each
  waits once between reading `?x` unbound and filling it, so both solve
  it; the engine binds it to the first filled and posts the equation of
  the second, which passes, as the two convert. Machine.v reads a layer's
  equations as a multiset whose meaning is their unifier
  (`rules/Independence.v`, `layer_alike`), and the search's `equate`
  (`search/lang.ml`) passes two values only where they come to be one
  term, so that unifier is one term in every order; the language's
  `Equate` passes two terms that are not one, and which the hole is bound
  to, and every term written by reading it through, follows the order.
  `rename` copies a told hole's value into the solutions it writes
  (`hole_met`, and the reading through at a head in `renamed`), so the
  first value reaches other holes too. A member's attempt now writes its
  terms with each hole at the value it settles at (`settled_value`,
  Machine.v `Settled`, `block.rs` `settled_through`): once nothing in the
  attempt that made it can move, the least by `Equate::before`, an order
  of solutions by what they hold (`unify.rs`, `content_order`), of the
  values the equations on its line hold equal to the one it leads to,
  each read where it leads. A body that waits only on such a read, or on
  a fact read whole, gives nothing more before it, so its space chooses
  its later items first and then freezes. A number's form, which writes
  its type mid-run, still reads it as told.
- **The place of a member's fault follows the order** (the other 8). A
  member that fails runs again in an attempt in the order of the source,
  and two things reach into that run from the order drawn:
  - **The memory.** A record is kept for the whole run, so the rerun
    takes the records the failed attempt made, which follow the order
    that attempt ran in; taking one is one step, and posts its actions
    again as tasks of their own, so the rerun's steps, the names of its
    holes and the conflict it meets first move with it. With the memory
    off (`Machine::remembers(false)`) 6 of the 8 agree in every order.
  - **Tasks at one place.** The pick in that order (`earliest_in_order`)
    takes the earliest place, and of two that are at one place the first
    on the queue, whose order is drawn. A measure of `memory/contents.lus`'s
    `held` alone, with the memory off, meets about 45 000 such ties in the
    attempts in the order of the source of its run, the library's members
    among them, most of them between two posted actions set apart; `held`
    still places its fault at two nodes in two orders. Machine.v runs a question's rule at the place under its asker
    (`enter_rule`, `0 :: place`), so no two tasks share one there.
  Both are the engine's, and both hold now: an attempt in the order of
  the source takes no record made outside it (`memory.rs`), and every
  task stands at a place of its own, an equation under the tell that
  made it, which the audit checks; the queue names live tasks only. With
  both, the reruns took the same steps in every order and still placed
  their faults apart: `Unify` placed a conflict at the first of the holes
  it knows filled, kept in the order cells were numbered. It is placed
  at the one whose node comes first in the source.

**The second mechanism whole** (`explore/forms-roles`). At f296585e the
measure counts apart about 290 definitions under reasons of this
mechanism. Read against the code, by what each needs first:
- **A list at the `List`** (`List`, 79): `[a, b]` read at a `List(T)`,
  most of them the lists of cells `Valid` and `Kept` read
  (`tests/memory/valid.lus`). A list at an `Array` is the smaller part.
- **`[e; n]`** (`Array`, 18): the call `replicate(count = n, item = e)`
  at the `List`, the array of one item repeated at an `Array`.
- **An operator at a word or a float** (62): the member is the role of
  the operation at the system of the head (`fixed_integer_sum`,
  `float_sum`), whose result is a tuple, the value and its equation.
  Where code runs the call is bound in front of its statement, which is
  the sixth mechanism; where nothing runs it stands in place, its first
  field.
- **A number at a `Part` or a `Rational`** (40): `part_fraction` or
  `rational_fraction` at the number and `1`, LUS2039 for a part not
  above zero.
- **Two numbers of two systems** (33): a proposition over numbers whose
  operands meet by a view (`language/values.md`, Propositions over
  numbers): a word read by `natural` or `integer`, a `Natural` beside an
  `Integer` by `.NonNegative`. Every one is a comparison where a sort is
  expected (`i < n` of a `u64` and a `Natural`).
- **A number whose fit is decided** (22): at a word of an open sign or
  width, or one it does not fit, `convert(x = n).to` with the fit two
  holes left out, decided as any decided hole, LUS2015 where one fails.
- **A float** (`Float` 17, a number at a float 2): `from_bits(bits).x`
  at the precision unification reads off the type expected, and
  `float_literal` at a precision that is a key.
- **Not of this mechanism**: `Type` (15) is a `type { .. }` written
  inside an expression (`tests/inductive/unbound.lus`), a declaration
  nothing binds; a string (5) and `[a, b]` at an `Array` where nothing
  runs are written by where they stand, which only the count of uses
  reads today, as the sixth mechanism's move does.

The mechanism, one for every form above:
- **One read of the head.** The form makes the holes of its parts first,
  each with a type hole of its own, so that what it knows is posted
  before it waits. Then it reads the type hole's value at its weak head
  through the checker, one question that says what the head plays
  (`played_at`): a number of a system (the `Natural`, the `Integer`, a
  word of a closed or an open sign and width, a `Part`, a `Rational`, a
  float), the `List`, the `Array`, an address, a sort, or nothing. It
  waits while the head is a hole, and reads nothing as it stands. The
  readers each form had (`number_type_at`, `compared_at`, `is_sort_at`)
  are this one read.
- **The member by role.** Each form maps what the head plays to a role
  (`language/library.md`, Roles) and writes the member that plays it in
  the run (`role_written`), applied to its parts by the one loop that
  writes a call's entries (`entries.rs`). A binder the role's member
  declares `= _` (the item type of `replicate`, the sign and width of
  `convert`, the precision of `from_bits`) is left out and found as any
  binder left out: unification reads it off the type expected, so the
  form writes no type it read. An operation at a number of the checker
  is the field of the instance the table gives (`table.rs`).
- **What it writes for the checker.** A term the checker already reads:
  a number node, a `List` node of the type hole's mention over the item
  holes, a call, a projection of a call. The checker checks it as it
  checks any such term; the form decides nothing the checker decides.
  Where the head plays nothing the form reads, it writes the term of the
  form as written and the checker refuses it, so a fault is the
  checker's (a list at a `Natural` is LUS2001 there).
- **Found bringing it in.**
  - A list's value is made of `Prepend` read at the instance of the
    mention of its former `List`. The checker wrote a mention back only
    at a site that names the same member, so a solution holding such a
    list was counted apart ("a mention under a mention that writes no
    site", 46 definitions). A block's members share its levels and the
    evaluation of a mention at a site reads only the site, so the fix
    writes any member of the block there
    (`explore/forms-roles-sites`). It does not land yet: it lets three
    definitions of the library (`decide_integer_equal`,
    `decide_order_of_natural`, `decide_less_or_equal` of
    `rationals.lus`) reach a hole settled at one of two values that
    convert, which differs between orders. The class a hole settles in
    holds only the equations posted, and `Unify` that reads through a
    hole already told compares its value and posts no equation of the
    hole: the class holds one value in one order and the other in
    another.
  - A `T` where a `Content(T)` is expected is its `.Initialized`, and a
    `List(T)` where a `List(Content(T))` is, `contents(items)`
    (`language/memory.md`): a reading by the role of the head of the type
    expected too, but at the fit of any node, a name or a call as much
    as a literal, so no form writes it. Definitions a form lets through
    now stop there with `Mismatch` (`Access(at, v)`, `Access(at, [1, 2,
    3])`). So does a word where a `Natural` or an `Integer` is expected
    (`length = function (count: u64) -> Natural { count }`): its view at
    the fit. 21 definitions of the measure at fcf447ed stop at
    `.Initialized` alone. The mechanism they need, not written yet: a
    node of a type of its own (a name, a call) read where a value goes
    is filled by a rule that makes a hole for the node, infers its type,
    and reads the head of the type expected with `Final`. Where that head
    plays `Content` and the node's own type does not, it writes
    `.Initialized` of the node; where it plays the `Natural` or the
    `Integer` and the node is a word, its view; anywhere else the node.
    The node's own type may be what tells the head expected, so the rule
    also posts an item of the last stage that requires the type expected
    to be the node's own: at a barrier where nothing else told the head,
    no coercion. It costs a hole for each such node, and nothing reads
    absence.
  - The engine names a hole by its description under its maker, and a
    binder a call leaves out is described by the node and the binder's
    number. Two calls a form writes for one node, each leaving a binder
    out at one number, then leave out one hole: `a < b` of a `u8` and a
    `u16` read as `natural(a) < natural(b)` told the one `width` both
    `.Bits8` and `.Bits16`. A view is written where its operand stands,
    at the operand's node. A form that writes two calls for one node
    would meet it again: the description of a binder left out does not
    name its call.
  - `convert(x = n).to` waits forever on the sign it converts to. A call
    inferred with a proposition left out whose type mentions a key only
    its result fixes gives no type until the key is told, and only the
    projection's type, read after, tells it. The smallest program:
    `makep = function (sign: constant Sign = _, width: constant Width =
    _, n: u64, ok: range_low(sign, width) <= n) -> (value:
    Option(FixedInteger(sign, width)), n: u64) { .. }` and `r:
    Option(u8) = makep(n = w).value`. The number whose fit is decided is
    written as today writes it and stops there, as "a binder left out
    that unification leaves open".
  - A float's bits are a number at the unsigned word of its precision,
    `FixedInteger(.Unsigned, .Bits64)`. Today states them at the binder's
    type, `FixedInteger(.Unsigned, width_of(.Double))`, which needs the
    precision left out written back: the terms part there.
- **Where nothing tells the type**, a form whose language gives a default
  (a number, an operator of arithmetic, a comparison) posts it as an
  item of the last stage (`DefaultTerm`), decided at a barrier. A list
  and a float have none: their hole stays open, LUS2002.

**Found writing a path** (`explore/core-paths`, the third mechanism of 8.4,
`forms/calls.rs`).
- **What the postfixes are.** Logged over the programs the core reached:
  a constructor written with its type (`Natural.Successor(n)`,
  `Option.Some(value = x)`, `Is(x).Shown`, `Point.(x = a, y = b)`, about
  half), a field of a value (`p.second.y`, `apply(step, word).value`), a
  call through a field (`law.join(a, b)`, `i2.base.base.operation(..)`), a
  call on a call (`G(n)(n)`); one `.pointer`, one module path, no index
  and no `.dereference`: what reads memory is stopped earlier by the
  forms around it.
- **Its boundary.** An operand is its primary, then each postfix taking
  what stands before it, in one loop, as rustc's MIR place is a local and
  a list of projections: a call applies it (`entries.rs`); a field of a
  value is its projection, by the name of a field the checker reads it
  has; a field or `.(...)` after what stands for a type is a constructor
  of that type, with the call after it as its entries. Not in it: what
  reads memory, a field through an address, an index, `.dereference` and
  `.pointer`, which need the accesses the search for tokens finds and the
  cells of locals (the moves, mechanism 6), counted apart each by its
  name; a module path, which is the resolution of names, counted apart as
  "a module".
- **One layer each, a loop for an operand.** A postfix is no node a hole
  stands for: it is decided by its form and what stands before it alone,
  so the steps of an operand are written by its one `Elaborate`, each
  asking the checker's `Infer` of what stands before it where nothing
  runs. A hole for each step would be a nesting as deep as the postfixes.
- **Which fields a value has is the checker's.** `fielded`
  (`luminus_checker`, `tuples.rs`) is the one reading the projection's
  rule and the field step share: the fields of a tuple type, of the
  constructor a branch knows the value is, of a record; an address; or
  none. The step finds the name among them, and goes through a some-type,
  whose last field is `self`, where it does not leave the name out. Two
  rules the checker lacked are written there: a quotient has no field
  (`language/memory.md`, Records; `equality/quotients_errors.lus`), and the
  row of two propositions names its fields `to` and `back`
  (`language/theory.md`, Equality; `equality.rs`, `written`).
- **A constructor with its type.** What stands before the dot is a type
  where its type is a sort; a former not applied is applied with every
  parameter left out. The constructor's type is required to fit the type
  written, as a constructor's type fits the type expected where `.Name`
  is read, which decides the parameters it leaves out. Required `same`,
  every record of fields of an imported type (`u64`) was refused at the
  type written, where a record of fields of its own block stood; why is
  not found.
- **Left open, found by it.**
  - A lambda given as an entry whose binder's type is a binder the call
    leaves out is LUS2002 at the lambda, whichever order the entries
    stand in (`apply(f = function (n) { n }, x = zero)`, and the same with
    `x` first); with the binder's type written it stands. The postfixes
    let 39 more definitions reach it (`Undecided`).
  - A constructor with its type as the value of a definition that writes
    no type, where that type stands at levels (`Option`, a record of
    `u64`), is a `Mismatch` at the operand, without the requirement too;
    with the definition's type written it stands (`modules/unknowns.lus`,
    `some`).
  - The row of a record's equality names no field, so `same.second` is
    LUS2011 (`equality/rows.lus`): its names are the record's, and the row
    is one shape for every record of that many fields.
  - The parameters of a constructor with its type are told by the type
    written and by the type expected, two terms that convert; the core
    keeps the one written, today the one expected (34 of the terms that
    part).

**Found writing the table of instances** (`explore/core-instances`, the
fourth stage, `table.rs`, `forms/operators.rs`).
- **Its boundary.** The table is one lookup by slot over the names
  (`Names::instance_at`, shared with the elaborator of today). An
  operator and a comparison read the head of their operands' type, and
  write the member the field of the instance there holds
  (`luminus_checker::field_held`), applied by the one loop that writes a
  call's arguments. A binder left out at a slot takes its instance in an
  action of stage 4 (`FromTable`), which requires it: the trait is read
  in the callee's signature, with no wait, and only the head of the type
  it is at is waited on. Waiting on the head of every binder's type, a
  type parameter among them, made a frozen term follow the order once the
  trials of the last stage stood beside it (`logical.lus`,
  `pick_join_is_associative`, merging `explore/one-store`). Counted apart: an
  operator of the machine or of floats, whose tuple is bound in front of
  its statement (the moves); arithmetic at a type that is no number;
  two numbers of two systems; two addresses; an instance of the block in
  work.
- **A former is a `type` or an `external` that gives a sort.** The
  checker's `type_former` read only a `type`, so `u8`, an application of
  the declared former `FixedInteger`, had no slot.
- **A form reads an operand's type off the term written for it**, not by
  the question of its hole: that question requires the type found to fit
  the hole's own type, a flex-flex `Unify` under every binding still
  open, and `Unify` posts an action for each set of holes it knows
  filled (`unify.rs`, What waits). `x1 = x0 + a; x2 = x1 + a; ...` took
  2712, 5307, 13742, 42165 steps for 4 to 7 statements; now 1798, 3006,
  4342 for 4, 8, 12.
- **Left: the waits of `Unify` grow as the subsets of the holes it waits
  on.** With no operator, four bindings and a `congruence` of a lambda
  take 19505 steps; `rational_product_is_associative` reaches the bound.
  A hole whose rule tells it in a known order (what a binding gives, in
  the order of the statements) could be waited on first alone; the
  general case needs a wait that stays deterministic without a set for
  each subset.
- **Left: a form that waits on a type a later statement fixes is stuck**:
  the checker checks a sequence's statements in order, so `c: Type = y <
  3; z: u8 = y;` waits on the second from inside the first
  (`operators/orders_waiting.lus`).
- **Left: a premise that asks for itself** is no LUS2001 yet: the chain
  of premises is no question; `traits/instance_errors.lus`, `asks`, ends
  with its binder left open.

**The measure.** The net `measure` (`luminus_cli/tests/measure/`) hands
the check a `Measure`, the file its lines go to, and `check_file`
(`luminus_cli/src/check.rs`) runs the core: the core uses the `Names` of
the elaborator of today, so the switch cannot sit in that crate. The
library is measured once, as the base every program is checked over,
and a program's run measures only what it checks.
- After `elaborate` of each block, the core elaborates the same
  statements, with the same names and imported blocks.
- It writes a line for each definition: today's verdict, the core's
  (the code and the place; that it stands, which it does only where the
  checker admits the block the core froze; or, with no error on it, why
  its block is not admitted), and whether the checker admits that block.
- Where today froze a block and the core froze one with no error on the
  definition, it compares the terms the two froze, and a difference
  names the first node where they part. The language decides
  which is right; the line only finds the place.
- A definition with a node no rule reads yet is counted apart.

Each branch below was measured before the two were merged; the merge
is measured once the programs that grow without bound are fixed.

The programs net (`net=programs`), run with the variable set, gives the
table, each definition counted once (its first line). Of 5449
definitions, at `explore/core-task-14` (at `explore/one-store`,
6239b6c7, in brackets):

| | |
|---|---|
| the same | 410 (387) |
| counted apart | 4836 (4780) |
| refused by the core where today stands | 167 (164) |
| refused with no fault | 8 (96) |
| both stand, the terms part | 2 (2) |
| frozen blocks the checker does not admit | 5 (0) |

Of those the core refuses where today stands, 147 are `Malformed`
(mostly a call that leaves out a binder with a default), 9 `Mismatch`,
each at a node, and 7 `ConstructorResult`. The 88 no longer refused with
no fault waited on the levels a member's attempt told. The 5 frozen
blocks not admitted are the `type`s of `inductive/positivity_errors.lus`
the core now reaches and refuses with LUS5004 at today's place; the
block it froze holds them. Counted apart the most: a function read as
its signature (2778), a definition with no written type (1575).

The programs net, run with the variable set, gives the table, each
definition counted once (its first line). At `explore/core-functions`,
with `elaboration/bindings`, `elaboration/sequence_errors` and
`termination/fuel` left out (they grow without bound, above), beside
`explore/one-store` (6239b6c7) counted the same way, every program in:

| | core-functions | one-store |
|---|---|---|
| definitions | 5409 | 5449 |
| the same | 493 | 387 |
| counted apart | 3738 | 4780 |
| refused by the core where today stands, with a fault | 439 | 164 |
| refused with no fault | 619 | 96 |
| both stand, the terms part | 2 | 2 |
| frozen blocks the checker does not admit | 0 | 0 |

Of those refused with a fault, 397 are `Malformed` at a call that leaves
out a binder with a default. Of those with no fault, 548 are a group
stuck on a block's fact told inside an attempt (A block's fact told
inside an attempt), and 68 on holes, most under a binding (above).
Counted apart the most: an external (715), a mark on a `type` or a
type (521), a binder with a default (460), a comparison (404), `match`
(332), an entry by name (173), a number (150), names from a module
(135).

**Found writing one decision tree for patterns** (`explore/core-patterns`,
the fifth mechanism of 8.4, `forms/matches.rs`).
- **Its boundary.** A `match`, a binding by a pattern with or without
  `else`, and a lambda's parameter that is a pattern: on a `type`'s
  constructors, named or not, nested, with names, `_`, `as`, a default
  branch, and the hypotheses of a branch. Counted apart, each needing
  what is not written: a body two leaves that are code take, and an
  or-pattern (a join point, the fourth mechanism); a tuple pattern, which
  opens a tuple (`Open`, whose context follows what the sequence around
  it fixed); a name of the value taken apart, which binds it in front of
  its body by the rule of a binding; a quotient. The default branch
  states no hypothesis yet, which the checker allows and the terms of
  today's elaborator hold.
- **A binding by a pattern, `else` and a lambda's parameter that is a
  pattern** (`explore/pattern-bindings`) are the same tree, walked along
  the binding's row: each split a statement that takes the place apart
  (`Take`), the trees of the rows after `else` its other branches. What
  such a form takes apart is a part of it, a hole read as the rest of
  the block from the binding or as the lambda's body (`Reading::Rest`,
  `Reading::Patterned`): written inside the form, a split waited on what
  only the checked form tells (what a binding before it gives its name;
  a lambda's binder types), and the form never ended. For the same
  reason the checker's rule of a function requires each binder's type to
  be the type expected's before it reads the binder's type.
- **A call of a function with no binder** was written as its callee, as a
  constructor with no field is: `way = pick()` bound `way` to the
  function. Where the callee's type is a function type, the call is an
  application, of no argument too.
- **The branches of a `match` in a walk.** A walk that writes a term again
  closed a branch's names only with the term around it, so every branch
  after the first was read under the names of the ones before.
- **A part that is a hole is read as its term.** Termination read whether
  a call's function is a mention, and how many binders a body is written
  with, off the form as written, which a hole hides: every recursive
  call was refused. `Reader::form_through` reads the form of a hole as
  the term it was told, waiting for it.
- **The motive.** A branch met the motive unknown and told it its own
  type, which holds only under the branch's refinement (`transitivity`:
  `a == b` where `a == c` is asked and the branch has `c` as `b`). Two
  things say what the language says: a `match` checked where a type is
  asked requires its motive to fit it before any branch is checked
  (`check_match`), and a pair compared under a refinement the scope of
  its flexible hole lacks decides that hole only in the last stage
  (`Taught`), where nothing else did, as a default does.
- **A hypothesis is required, not tested.** What a branch states was
  tested, and a test waits at a hole, so the elaborator could write no
  hypothesis whose parts unification decides. It is required, levels
  aside; `Converts` and `Unify` carry the levels of their comparison.
- **Two prunes made one cell.** In a drawn order, `set_nth` (`prelude`)
  is `Malformed`: two values at two scopes told to one hole. The hole is
  a pruned hole's type hole, and two prunes of two holes made the same
  new cell: the open question of where an equation's task makes names
  (Questions and actions), met by the measure now that `match` is
  written.
- **A verdict that follows the order, not explained.**
  `fit_to_own_length_is_itself` (`bytes`) is counted apart in the engine's
  order (a binder `self()` leaves out, left open) and stands in the drawn
  ones; its recursive call is decided by inverting `fit`, a function
  defined by `match`, which is a later stage.

**Found writing tuple types, tuples and `_`** (`explore/core-tuples`,
`forms/tuples.rs`).
- **Its boundary.** A tuple type over its binders, as a function type's;
  a tuple placed on the binders of the tuple type it is of, as a call's
  entries are (the checker's `CalleeBinders` are a function type's or a
  tuple type's); a tuple with no type to take; `_` where a value goes.
  Counted apart: a tuple of the record a proof of an equality stands for,
  a field `name` given back in a result (`Given`), a mark on a `_`.
- **A `_` is what the source leaves out**, as a binder a call leaves out
  is (`Stands::LeftOut`, `Left::Hole`): no form writes it, and where
  unification leaves it open it is counted apart, as the stages after it
  are not written. Most `_` of the measure are proofs a decider gives.
  - **Refused by how its value is held, not by the standing alone.** A
    definition of a judgment `= _` is asked where it runs and holds its
    value `ghost` by its class: the checker's `held_where_asked` says so,
    for a binder left out too.
  - **What a binding gives its name was posted only for a node's hole**,
    so a binding whose value is `_` gave nothing and its block was stuck.
- **The type a tuple makes of its fields reads only the source and the
  scope.** Each field is the type hole of its entry's hole; a local an
  earlier field holds bare is renamed to that field in the mention, so
  what the field's value turns out to mention is read so; a field is
  `ghost` where its local's binder is, which a scope now keeps
  (`scope_mark`). Read with no type expected, the tuple requires it at
  once; read where a type is expected, it is its default.
  - **The checker infers no tuple**, and the term read through has no
    hole to carry the type. What stands before a postfix, and what a
    `match` or a pattern takes apart, are read as subjects
    (`Reading::Subject`): a tuple there is bound to the type it makes,
    `{ t: T = (..); t }`, which is today's term too.
  - **An entry's type hole is of the sort written at the entry**, which
    the checker infers where the type a tuple makes names it.
  - **Reading the class of what a constructor or tuple builds always**
    waited on the class of fields its own check tells: it is read only
    where an entry by place is not its binder's bare name.
- **Left open, found by it.**
  - **A default whose hole the body's own check waits on is never
    chosen.** A frame chooses its items once its body has answered, or
    waits only on a read of a total (`Machine.v`, `group_step`); a body
    waiting on anything else, with items left, is refused as stuck. So a
    number in `{ j = 3; k }` is LUS2002 where today stands, and so is a
    tuple whose type only its default gives where the body waits on it
    (`Equal((left = a, right = c), ..)`, `keep(value = (..))`). The rule
    of the machine is the cause; changing it is a change of Machine.v and
    the search.
  - **A hole told the mention of a hole its form decides** can close a
    cycle where the form writes the first back: `Option(free _)` did in
    the engine's order and not in the drawn ones. Waiting on the form's
    hole in place of telling its mention removed the cycle, but the hole
    a constructor leaves out, told the `_` as one class, was then read
    unbound by a later pair. A mark on a `_` is counted apart until the
    class of a sort at a hole is open (above).
  - A `match` of a default branch alone keeps its subject's binding,
    where today writes the branch's body.

**Found writing join points** (`explore/core-join-points`, the fourth
mechanism of 8.4, `forms/joins.rs`).
- **Its boundary.** A function bound by a statement and called at each
  end, written once: its binders are the type holes the source's binders
  made, mentioned again under a renaming, so a node is read once; its name
  is a variable of the scopes inside it (`Local::Join`), which a name,
  `self` or a label finds, and a call reads the type of off the scope,
  since the checker gives a join point's name no type where it is no
  callee. It serves:
  - **a function inside a body**: a function of its signature, checked and
    never inferred (its hole's type is required to be the signature, as a
    tuple's own type is); its kind is the type expected's, or the
    language's rule's where none is expected (`language/theory.md`, Three
    kinds of function). One whose body calls it, by `self` outside a
    function inside it or by its label, is a function over a join point of
    its binders, of the function's kind, called with them;
  - **a row reached on two paths and an or-pattern** in a `match`
    (`forms/matches.rs`): an or-pattern is a row for each side; where a
    body is taken at two leaves that are code, the tree is walked again
    under the join points of such bodies, bound around the `match`, each a
    function of its row's names and of the values used once its body names,
    to the type of the `match`'s hole; each such leaf calls it.

  Counted apart, each for what it needs: the hypothesis that the subject is
  none of the earlier rows made only of constructors, a binder a decider
  finds (`the hypothesis of a row reached on two paths`); an or-pattern in
  a binding, and a body several branches after `else` take, where the rest
  of the block is a label (`an or-pattern in a binding`); a join point
  whose list a measure's fuel gives (`a join point that goes down by a
  measure`); a `loop`.
- **Which of the counted apart are this mechanism's.** `a function inside
  a body` (62 at `one-store`) is: about 50 are functions that never call
  themselves, and the rest join points. `Loop` (63) is, with what a loop
  writes (`a write`, 14, a loop's written variables, beside a part that
  writes a local outside it, which the moves in front of a statement
  bind); most loops go down by an inferred measure, which the search of
  termination finds. `an or-pattern` (19) and `a row reached on two paths`
  (6) are. `a function with no value` (61) and `a block with no value` (34)
  are not: a function with no `->` gives `Unit`, and a block with no value
  where a type is expected is the value of that type with every entry
  left out (`language/syntax.md`, Blocks), the entries of a call
  (mechanism 1).
- **The list a join point goes down by** is found from the calls its body
  makes, by the search of the recursion's lists, which the core does not
  run, as for a member. The frame holds the lists of the join points of
  each statement that call themselves, in the order of the source
  (`Frame::join_list`), and the measure gives today's, read off today's
  block by a walk of its terms. A join point whose list names a binder it
  lacks goes down by a measure's fuel, and is counted apart.
- **A row's join point is bound around the `match`, and the tree is walked
  again under it.** Which bodies two leaves that are code take is known
  only once the tree is walked, the checker saying which constructors fit;
  the leaves that call a join point stand under its name. So the first
  walk decides, and where a body is shared the tree is walked again at
  scopes one variable deeper for each join point; the scrutinee's hole,
  made before, is mentioned under them (`holes.rs`, `Placed::Under`: a
  node's term is read in its hole's scope, which the context extends).
  Cost: the questions of the walk asked twice, only for a `match` with a
  shared body.
- **What a join point's statement reads is decided before it.** The
  sequence checks the join point's statement before the `match` it
  stands around, and reading the join point's type reads its kind and the
  class of each binder. So its result is the type of the `match`'s hole,
  which the type expected tells before the term is read (not the motive,
  which only the `match` decides), and each binder's type is what the
  first leaf that is code gives it, a fit the form requires before the
  statement is read, as the call will (`arguments_fit`).
- **A join point's kind.** A row's join point runs: it is code of the
  function around it, and where nothing runs the checker reads its body
  erased, as any function's. The join point of a function inside a body
  has the function's kind. A kind found from where the join point stands
  would be a hole told once, and a definition the core defines is checked
  at two standings (below).
- **No solution names a join point.** Inside a join point's function the
  checker binds its name to the join point, and a hole's scope binds it as
  a variable, so the inversion met a value that is no variable and waited
  for ever. A join point's name is no value, so the inversion leaves its
  place out (`rename.rs`, `invert`).
- **A key left out is held at no class** (`Left::Key`): the checker computes
  a key's argument where code runs, and the elaborator's rule of what is
  left out refused it as a binder that runs.

- **A `loop`.** A loop that is its block's value, whose written variables
  nothing after it reads, is a join point bound where it stands, entered
  with the current value of each written variable, and is the value its
  result holds (`language/values.md`, The translation). A written variable
  is a variable of the scope a write in the body names, the innermost of
  its name; a scope's value keeps the hole of its type (`Local::Value`),
  so each binder's type is that hole read over the written variables
  before it, a telescope, and a write `mutable x = e` is a binding of `x`
  at the type of the variable it hides, read over the current value of
  each other variable the statement writes. The body is read with its ends
  as ends (`Reading::End`): a block's last expression and each branch of a
  `match` are ends; a call of the loop is the call of its join point with
  the current written variables, and `name.break(e)` and any other value
  the tuple of them and the value, whose type is the loop's hole's, as a
  row's join point's result is. A join point's name stands only as a
  callee, which the checker reads where it stands, so the operand form
  writes it there itself and no hole stands for it. A node's hole stands
  only where it is mentioned in place, so a variable's type is mentioned
  again under a renaming through a hole of its own, told its mention
  where it stands (`renamable`), made only where a renaming needs it.
  - **Where a definition holds what may not end** is stated with its list,
    found by the same search: the frame takes today's, as it takes the
    lists, so an `unbounded` loop stands where today does.
  - **Not built, each counted apart by its name**: a loop whose written
    variables are read after it, whose result is opened and whose names
    must stand in the elaborator's scopes as the checker binds them (new
    values where the call is no term, else the projections of the call,
    which only the checker's answer says: as a binding's value posts what
    it gives, `Give`, the question of the opened value would post what
    each name is); a loop that is a statement, which gives no value, as a
    block with no value; invariants, binders a decider or the search for
    tokens finds; a value used once a loop carries; a call of a loop that
    is no end of its body, or comes back where nothing runs; a jump of a
    loop around another; a binding by a pattern or a shared row at an end;
    and most loops go down by a measure.
- **A label** (`Ends::Rest`), not built: the rest of a block after a part
  whose ends jump, or after a binding whose or-pattern's sides meet, is a
  join point whose body is the rest of the sequence, its entry the part.
  The same scopes serve: the rest is read under the label's name and
  parameters.

  Found by it, and left:
  - **A definition's body is checked where nothing runs first.** The
    checker decides that the value of a definition of a `free` type that is
    no function is computed, nothing counted in it, by the form of the
    body as written (`block.rs`, `body_asked`), and the core writes a body
    as a hole: every function the core defines is checked first where
    nothing runs, then again where it runs at the block's end. Reading the
    form through the hole is the fix. It is not in: with it, bodies are
    checked where code runs, and three definitions that stood are stuck.
    On the engine of `one-store` (18963dd3) the member's attempt is stable
    when it is refused, and the barrier chooses in it: the stage-4 choices
    of the table and the stage-7 default each run, and the default's trial
    is kept. What stays stuck is a cycle inside the checker's rule of a
    call (`functions.rs`, `infer_application`): where code runs it reads,
    for each argument in order, how its binder holds the value (the class
    of the binder's type) and computes a key's argument, before it checks
    the later arguments; and the binder's type is a binder the call leaves
    out, which only a later argument's check tells.
    - `tests/elaboration/order.lus`, `made`: `keep(value = (word = word, n
      = zero))`, `keep = function (T: Type = _, value: T) -> T`. The rule
      waits on the class of `T` to hold `value`; `T` is told only when the
      tuple is checked against it, whose own type the stage-7 default gave.
      Then `pair`'s type hole and what its binding gives wait on the call.
    - `tests/traits/instances.lus`, `shows`: `display(item = f)`, whose key
      binder `show: constant Show(T) = _` stands before `item`. The rule
      computes the key's argument where code runs (`constants.rs`,
      `computed`), which waits on the instance the table gives; the table
      reads the head of `T`, which only `item`'s check tells.

    The rule cannot say an argument's fit first as the checker is built.
    Where an argument stands (erased where its binder holds it `ghost`,
    by its mark or by the class of its type: `language/theory.md`,
    Counting) is part of the question that checks it (`Asked::standing`),
    and the binder's type is told by that check: not by the argument's
    top type alone, but by its parts (`made`: `T` is the tuple's type,
    whose class waits on the types of its fields, told only where each
    field is checked). Requiring the fit of each hole argument as a
    check where nothing is counted, before the loop, let `made` and
    `shows` stand and showed why it is not the fix: the core's rules read
    the standing too (a `_` held where code runs is refused there, what
    a binding gives follows its answer), so a hole checked at two
    standings wrote terms that follow which came first (11 differences
    between orders, in `division_of_natural` and the like), each
    argument of a call where code runs was checked twice, and
    `tests/memory/layouts.lus` went past 4 GB.
    The same cycle stops reading a body through its hole: `body_asked`
    reads where the body stands off its form before anything asks the
    body at its type, and a body `_` is decided only where it is asked
    at its type (`tests/judgments/objective.lus`, counted apart).

    So the cause is that a term's typing is asked together with where it
    stands. The structure that removes it is a typing that reads no
    standing, asked first, and the count over what it typed, by where
    each part stands (below, The count over a typing). Until it is built
    the body is read as written.
  - **`rename` writes a function applied** where a stuck call of a function
    value is met: `(function (h: Natural) { match h {..} })(half(n))`,
    which the checker cannot infer, since a function is checked and never
    has its type found (`tests/equality/written_back.lus`). Today's quote
    writes it as `{ f: function (x: T) -> motive(x) = function (x: T) {
    match x {..} }; f(value) }` (`luminus_kernel`, `writer/quote.rs`,
    `match_over_variable`).
  - **Loops the core now refuses where today stands**, each a finding:
    `tests/loops/written_fuel.lus`, `walk_list`, a written fuel, refused
    with a mismatch inside the turn, at the fuel's binding; and a number
    in a loop's turn whose type nothing decides before the body waits on
    it (`after_a_jump.lus`, `written`; `in_an_expression.lus`), which
    looks like the machine's rule of choosing again (a default whose hole
    the body's own check waits on).
  - **Unification grew without bound** on a type with calls nested in it
    (`tests/elaboration/leaving_a_scope.lus`, `nested`): a parameter of type
    `function (y: Natural) -> Same(Next(Next(Next(Next(y)))))` passed where
    `function (y: Natural) -> T` is asked took more than 1 GB, with no
    join point; three `Next` took 9000 steps, two 2200. A function inside a
    body let `nested` reach it. `rename` renamed a call as it stands, its
    arguments first; where a variable escaped it opened the call and
    renamed the opened value, whose arguments are the same values: each
    level of `Next` doubled the walk. What a walk finds it cannot write,
    an escape or the solved hole met again, is now kept, once for each
    value (`Renamings`): thirty `Next` take 11486 steps and 67 MB, four 2906
    steps and 62 MB. It is kept in the state of the run, which a copy a
    trial sets aside takes with it, and it is only what no later telling
    and no place in the walk changes: kept in the world, or keeping what a
    value is written as, it changed the verdict of the prelude's
    `negative_product_distributes_over_difference`, since a told hole is
    read through at the head of a side and the decided holes' walks wait
    on each hole they meet.

**Found writing what the source leaves out of the entries**
(`explore/forms-entries`, the first mechanism of 8.4, whole).
- **The one mechanism.** What is written is placed on a list of binders
  by place and by name (`forms/entries.rs`), and each binder it does not
  fill is left out and found, as the language finds a binder a call leaves
  out. Each form of the source that leaves something out is that loop
  with fewer entries:
  - **a block with no value** is the value of the type expected with
    every entry left out (`language/syntax.md`, Blocks): a hole of its own
    for the block's node (`Reading::NoValue`), which reads the weak head of
    its type and writes the tuple of a tuple type, or the one constructor
    of a `type` that has one, with no entry. Where nothing tells the type,
    it is `Unit`, the default of the last stage, and at once where the
    block is read with no type expected. At any other type the value is
    left out (`Left::NoValue`): only a contradiction of the hypotheses
    decides it, and left open it is counted apart, as the decision by a
    contradiction at a type that is no proposition is not written (where
    none holds it is LUS2012);
  - **a function with no `->`** gives `Unit`, its body a block with no
    value at it; where nothing is expected of it, it runs
    (`language/syntax.md`, Functions); inside a body, its result is a hole
    told `Unit`, which a join point mentions again as any result;
  - **a binder given back**, a bare name in a result, is the binder of the
    parameter of that name: its type is the parameter's type hole,
    mentioned again under the binders after it, its mark the parameter's.
    The result is read knowing where the function's parameters begin
    (`Reading::Result`); a name of no parameter, or a bare name in another
    tuple type, is LUS2036;
  - **`_` in the place of a binder** is the `_` written there (`Left::Hole`
    at the `_`), so where the binder runs it is LUS2021 at the `_`, by the
    rule of every `_`; at a key it is the key left out, which the checker
    computes;
  - **a former where a type is written** (a node with no type hole) is its
    type at the parameters its entries leave out: a bare former is the
    call of it with no entry, so a parameter with a default takes it. At
    the former of a `type` a value parameter with no default left out
    makes a some-type (`Leaving::Packed`); a parameter declared a sort is
    a type, found as at any call. The caller says how a binder is left
    out, since the hypothesis a branch states is written by the same loop
    at a node with no type hole and packs nothing.
- **The causes, at `one-store` f296585e.** Of "a binder given back" (66):
  26 stand as today; 19 are refused with a `Mismatch`, all but one a `T`
  given where a `Content(T)` is asked (below); 18 wait on other forms
  (numbers at a part, a `_` left open, a tuple pattern, `Array`, a token
  left out). Of "a function with no value" (61): 35 stand as today, 11
  wait on a token left out, 3 are the `Content(T)` above and 1 a `match`
  in a binder's type, 2 are LUS1004 at today's place (a run with no
  `Unit`), and the rest are faults of the count, of a mark or of a value
  used once, near today's. Of "a block with no value" (37): 4 stand, 12
  wait on a contradiction (9 that today proves, 3 LUS2012), 11 hold a
  write that reaches past its block (below), 3 wait on a token left out.
  Of "a binder left out that unification leaves open" (128), 11 were `_`
  given for a binder, now "a `_` that unification leaves open", and 10
  are some-types; the rest wait on a type's one value, decided holes, the
  table of instances, or a lambda whose binder's type a later entry
  tells.
- **A write that reaches past its block was kept inside it.** A branch
  `{ mutable n = .No; }` rebound `n` for the rest of the branch alone, so
  the `match` around it changed nothing after it: a block with no value
  hid this until now. `{ mutable x = 1; }; p: Equal(x, 1) = .Reflexivity`
  is refused where today stands. A write to a local bound outside its
  block is counted apart (`forms/functions.rs`, `reaches_past`), but in
  the body of the function or lambda whose parameter it writes and at an
  end of a loop, whose join point binds what the loop writes. The
  measure said three such definitions (`pick` of `loops/runs.lus`,
  `in_a_match`, `decided`) froze today's terms; not explained.
- **Left open, found by it.**
  - **`T` where a `Content(T)` is expected** is its `.Initialized`
    (`language/memory.md`): a form chosen by the type expected
    (mechanism 2). `Access(at, value)` with `value: ghost Pair` is a
    `Mismatch` at `value`'s type, in 21 definitions (`Access(at, 5)` is
    `NoNumber`).
  - **A `match` in a binder's type**, `held: tracked match Writes(order)
    { .Yes { Q } .No { Unit } }` with `Q: tracked Type`, is a `Mismatch`
    with no place (`atomic.lus`, `fence`; `no_turn` of
    `matching/written_under_refinement.lus`).
  - `twice` (`usage/record_of_no_field.lus`) stands where today gives
    LUS4001.
  - **A some-type** (15) is counted apart: the tuple of the parameters
    left out, then `self`, needs each argument written under the fields
    before it.
  - **A value with no `Unit`** where the `Unit` of a function with no `->`
    is expected is the checker's `Mismatch` at the binder's type, where
    today gives LUS2027 at the value (`usage/no_value.lus`, `valued`).
  - **A field of one value left out**, `-> (word, unit: Unit = _)`, waits
    on the decision of a type of one value (`elaboration/signatures.lus`,
    `with_unit`).
  - LUS2021's message gives the value unification finds; the core's
    `HoleWhereItRuns` holds none.

### Nothing reads what is not known yet

Today 26 places of the elaborator read whether an unknown is solved, open
or stuck now, and act on a "no": `converts_as_it_stands` and its
callers, the greedy Hypothesis stage, `from_table`, `one_value`, the
token search's `is_open`, the decider's `met_unsolved`, the defaults,
the definition's end. What they read follows the order of solving. Each
becomes one of three forms the engine has, and none reads what is open
now.

- **It needs the value to go on: it waits.** It reads with `Final`,
  through evaluation or through a test comparison that tells nothing.
  So do:
  - the class of a binder's type;
  - the address of a token request;
  - a cast between two types;
  - the parts two ends of a `match` share;
  - the roles of a hypothesis, by the head of its type;
  - an instance's slot: `slot_of` already returns the unknown it met,
    and `from_table` throws it away today;
  - a kind, which today is already read least and then final.
- **It chooses among candidates: a trial of a later stage, one
  candidate to a trial, in the language's order.** A hypothesis found
  for a type that holds a hole is decided so. Each candidate, innermost
  first (`language/syntax.md`, What is left out), is a trial that may
  decide the holes of its frame. A conflict anywhere in the frame fails
  it, and the next is tried. This one mechanism does what the greedy
  Hypothesis stage and the backtracking of `answer_all` do today. A
  measure's columns (`measure.rs`) are chosen the same way, once the
  frame has settled.
- **It answers only where nothing else does: a trial of the last stage
  that requires the default.** This covers:
  - a number with no type;
  - a comparison whose operands have none;
  - a tuple with no type to take;
  - a binder's default `= e`.

  Where something else decided the hole, the requirement is entailed
  and the trial is kept with no change, or it conflicts and the trial
  is given up. No read of "is it decided" is needed. The definition's
  last try, two calls of one definition compared by their arguments
  (`ask_at_last`), is a trial of the same kind, in the order of the
  places of the comparisons.

A decider answers "proved" at once. It answers "not proved" only once no
hole it read, of the goal or of a hypothesis, is open: it waits on each.
A proof found stays found as holes are told; a refutation does not.
Today `met_unsolved` waits for the goal's holes, and a hypothesis that
holds an unknown is skipped, with no wait.

So "not built yet" (LUS9004, `waits_not_yet`) goes: what a search cannot
read yet, it waits for. What nothing decides is a group the engine
refuses as stuck, with what it waited on: LUS2002, "cannot infer", at the
hole's place.

### Instants: where absence is read

The result is the same in every order because every step but a few is
monotone, and those few run only where nothing else can move. This is
the construction of timed concurrent constraint programming, whose
`unless c next A` reads absence on the store an instant rests at and acts
in the next (Saraswat, Jagadeesan, Gupta, LICS 1994; read in Valencia,
"Concurrency, Time and Constraints", §4, and Saraswat et al., "TCC, with
History", 2013, §1.1). Dedalus proves the same rule for Datalog as
temporal stratification (Alvaro et al., UCB TR 2009-173, §4.1, Lemma 2).
LVish's freeze after quiescence is its case of one barrier (Kuper et al.,
"Freeze After Writing", POPL 2014, §4.6, `runParThenFreeze`).

- **A step of propagation is monotone.** It reads a fact or a hole by a
  threshold (`Final`, `at_least`, `any_filled`), and what it tells,
  fills or posts is entailed by its constraint and by what it read. Such
  steps reach one stable store in every order, with the same tasks
  waiting there (LVars, FHPC 2013, §5.3, Theorem 1).
- **A step at a barrier reads absence**: that a hole is not filled, that
  nothing proves a goal, that a group is stuck, that a fact or a hole is
  whole. It runs only where the block's try is stable: no task in it can
  step, and nothing outside it can still write what a task in it waits
  on, which is Oz's *stable* and not its *suspended* (Van Roy et al.,
  "The Oz Experience", 2002, §7.4.2). What a block reads of another
  block is frozen, so the try's own stability is enough.
- **A barrier takes one decision**, the first of these that applies:
  1. the least choice, by stage, then place, opens its trial;
  2. else the facts read whole and the holes' settled values are
     frozen, and their readers go on;
  3. else a decider that waits on holes still open answers "not
     proved";
  4. else the stuck group is refused, LUS2002 at the hole that stands
     first in the source.

  One choice to a barrier, as Lean applies one default instance a round
  (`src/Lean/Elab/SyntheticMVars.lean`, `synthesizeUsingDefault`): a
  choice sees what every earlier one caused, so two choices that each
  wait on the other's absence never both fire.
- **Determinism, by induction on barriers**: each instant reaches one
  stable state, the barrier's decision is a function of that state, and
  so the run is one. Machine.v's search checks it on programs that
  choose while a body waits on a hole only an item decides, that wait on
  any of several holes and read again, that nest attempts, and that have
  two absences that wait on each other.
- **Only an action reads absence.** A question has no `Acting`, so it
  reads by thresholds alone. In a store that only grows, a positive read
  never goes stale, so a question's answer holds wherever what it read
  holds, and the memory needs no invalidation (XSB completes a table
  before a negative read of it: Swift and Warren, TPLP 2012, §2.2).
- **A rule that waits on any of several holes reads again on the store
  as it is, and tells only what is entailed there.** Then which hole
  woke it does not show (LVish, POPL 2014, §3.1, Example 5). The unifier
  is the one rule that reads a hole's absence in propagation, as a
  flexible head, and it takes only steps that every later filling keeps:
  a pattern solved by its most general solution, two rigid heads taken
  apart or refused, an argument pruned only where it is rigid (Agda
  prunes no argument that could still reduce: `MetaVars/Occurs.hs`,
  issue 1147). A problem waits on any of the holes that block it and is
  read again when one is filled, as Agda's `Blocker` (`UnblockOnAny`)
  is woken: one retry for each filling, and no task for each set of
  holes.
- **Cost**: one barrier for each choice and one for each freeze; a
  blocked problem retried once for each of its holes filled; a barrier
  found where the try's queue is empty. Deterministic reservations
  (Blelloch, Fineman, Gibbons, Shun, PPoPP 2012, §5.2) would take several
  choices that do not touch each other at one barrier with the same
  result; they wait for a measure that asks for them.

What it replaces in the core: the unifier's action for each set of holes
it knows filled.

### What the engine lacks

What is left of the engine, judged by Instants above, and what each
gap is worth:
- **Mandatory:** the verdict and the frozen terms of each definition the
  same in every order. A difference there blocks.
- **Kept, and built:** the fault the same in every order. A definition
  that fails runs again in the order of the source (`Order::Source`),
  and the first conflict there is its fault.
- **Wanted, not blocking where it is costly:** the fault at the node
  today's compiler names.

The engine is finished when a form or a search written against it meets
no missing piece: groups A, B and C below, and the settled step of E.
Each entry says what the design asks and where, what Machine.v and the
search hold, what the Rust does, the smallest program that shows it,
who needs it, what it rests on, and whether it changes the semantics
(Machine.v first) or only the types or the cost.

The measure at 552a06d5, in the engine's order and two drawn: 5527
definitions, no difference between orders, no panic, 5 at the bound of
steps (`rational_product_is_associative`, `join_node`, `round_magnitude`,
`rounded`, `cells_are_exact_window`), 38 refused as stuck where today
stands, 294 counted apart as a binder left out that unification leaves
open. No difference between orders means the gaps of B are latent, not
absent: the programs do not reach them yet.

**Not gaps.**
- **A body and its waiter share a place.** In both, an attempt's body
  runs at the attempt's name and its waiter goes on at the place after.
  The waiter goes on only once the attempt has ended, kept at the body's
  end, failed after its holes are gone: two live holes never share a
  name.
- **A refusal of an attempt in the order of the source** is the world's
  (`Runs::failed`), where Machine.v has no such attempt and gives the
  fixed refusal. `../proof/README.md` says it stays `taken_back`, which
  is no longer so.

#### A. The barrier

Machine.v, the search and the machine take the barrier of Instants: a
choice while the body waits, every decision that reads an absence at a
barrier (a block's try, its space where it has none, a trial), every
total frozen at one barrier, "not proved" as a settled read answered
open after every freeze, a wait that goes on at any one hole stable only
where none can be written from outside, a body answering its attempt only
from it, and a read of a hole as it is for the unifier
(`../proof/search/README.md`: the programs of `choices/`, C4,
`settled/not_proved`, `settled/second_freeze`, and R1 to R4). What is
left of it:

5. **A run's place, from its value.** Built.
   - *Design:* a run of an action or of an equation stands at the place
     the language gives its value, under the name of the space it is
     posted in, whoever posted it: given once, as the run starts. Its
     choices, the spaces it opens and its tasks stand there, so a
     barrier's choice, the stuck space refused first and the task an
     attempt in the order of the source takes read a place off the task.
   - *Machine.v:* `run_at` gives the place of a run's value; the search's
     language writes it as the run's text, a hole read as `?`, then the
     run's code, which only keeps two runs apart. Every order of every
     program of the quick check ends alike. Design.v takes items in the
     order of the text, so where two items of a later stage may be chosen
     the two may differ: B3 does, and the search counts it apart.
   - *Rust:* a place's step that is a run carries the run's key under the
     space's name (`Names::run_place`); `earlier` compares two runs by
     `Equation::order_of_runs`, a step of the text before a run's. The
     tasks in the order of their places are a list kept sorted by that
     comparison (`tasks.rs`). An equation is posted as an action is, at
     its run's place; a language with no equation has the pair asked of
     no rule. In an attempt in the order of the source a requirement runs
     as a task of its own: there the earliest task steps, and a
     requirement run in place on its requirer would step before tasks
     whose places come first.
   - *What the language gives:* `Equation::order_of_runs`, a total order
     of two actions, each on its view, by what they hold, the place in the
     source first. The core's (`runs.rs`): the node an action stands for or
     was made at, read off its node or off the hole it decides; then its
     kind; then what it holds, by the order of solutions. A pair to unify
     is read by the holes at its heads, its member and its comparison.
   - *Total, and where it is not yet.* Two distinct runs the order finds
     equal stand at one place, and which goes first, which hole is bound
     to which, which choice and which stuck space a barrier takes, then
     follow the order of the steps. The machine notes the first two runs
     a language's order of runs finds equal, and its audit refuses them
     (`Machine::order_of_runs`); a language that declares no equation
     declares no order of runs (`Rules::order_of_runs` gives none), and
     every run of it stands at one place. Counted over the measure at
     f7c93ed4, the core's order answered equal for two distinct runs
     380,894 times: 302,579 between `Decide` and `FromHypothesis`, two
     kinds `runs.rs` did not list, which fell to the one kind that
     compares every pair equal; 17,644 between two pairs to unify; 2,590
     between two equations. An order is now part of what a kind of action
     is (`luminus_rules::OrderOfRuns`): the place in the source its run
     stands at, and how two of its runs compare by what they hold. Every
     `perform` needs it, so the compiler refuses a kind with no order; the
     listing keeps each kind's order with where the kind was first listed,
     and two runs compare by place, then by that, then by the kind's own
     order. Two runs of two kinds never stand at one place. Two pairs to
     unify are read by the holes at their heads, their member and their
     comparison: what else a `Unify` holds, its two values and the clock,
     refinements, context and depth they are read under, only the checker
     reads (`luminus_checker`, `ReadUnder`), so the order that makes it
     total is the checker's: a content order of the pair a `Unify` asks
     of, which `pairs` ends on (C.13).
   - *Two equations found equal.* Counted over the measure, every order
     and seed, each time the language's order of values or of runs answers
     equal for two distinct values or runs. At 90db9e17: solutions 1,861;
     runs 163,094 (`Unify` 137,401, `Taught` 16,692, `Equate` 8,599,
     `FromTable` 243, `FromHypothesis` 93, `Decide` 66). Of the solutions,
     1,474 were two holes whose makers said the same of them, and so were
     the ties of `FromHypothesis` and `Decide` and most of `Equate`'s: a hole
     is now named by what its maker says it is (Holes, above), and they are
     one hole. What is left: solutions 387; runs 155,944 (`Unify` 137,054,
     `Taught` 16,682, `Equate` 1,964, `FromTable` 244). Every solution and
     equation left, and 40 of the pairs, holds two holes whose scopes
     differ in what the checker reads beyond their depth and member (the
     context, clock and refinements, `ReadUnder`), or two sites; the other
     pairs differ only in their two values; two `FromTable` differ in the
     scope or the callee, which `runs.rs` does not read. Each is a content
     order of a value of the checker's (C.13).
   - *What it keeps of the order of the text:* choices, faults and stuck
     spaces stand in the order of the nodes their runs are about. A rule
     that walks several nodes in one run (a body's statements, a call's
     postfixes) does their work at the run's node: its later steps come
     before the run of an earlier node it posted, so the fault it names
     first may be a later node's. `tests/memory/locals.lus`, `written`,
     names the write of its third statement, where the address of a place
     in its second is the first in the text. The first fault in the
     source holds where each node's work runs in its own node's run.
   - *Measure*, against `explore/one-store` at a4047f0d: no difference
     between orders, none with no verdict, none that stood or was the same
     doing worse. Two move better (`computed.lus`, `integer_sum_of`, now
     stands; `no_roles`, `summed`, at the place today's compiler names);
     four move from "today stands, the core refuses" to "counted apart"
     (`atomic.lus`, `read_modify_write` and
     `sequential_read_modify_write`; `bytes.lus`,
     `cells_read_alike_from_same_bytes`; `logical.lus`,
     `equal_positives_give_equal_integers`): the construct not yet written
     is met before the mismatch, by the order above.

9. **A total order on the values an equation holds equal.**
   - *Design:* decision 2 freezes the holes' settled values: the least of
     the values the equations hold equal, by the language's order.
   - *Machine.v:* the search orders values by their texts, a total order.
     Where the language gives none, the read is the value the hole is
     bound to, the first told. It needs no change.
   - *Rust, built:* `Equation::order` gives an `Ordering`, total, and is handed
     a reader of descriptions; the engine settles a hole at the least
     (`settled_value`, `holes.rs`). The core's (`order.rs`) reads a hole by
     what its maker said it is, the place in the source first, and a site
     of the store by where it was made (`SiteMade`), which the store that
     grows keeps beside it. Two values it finds equal hold the same terms
     but for holes their makers said the same of, which stand for one node
     at one place.
   - *Program:* `?a` told `(?c, Type)` and `(?b, Type)` in either order
     settles at `(?b, Type)`, `?b` made at the earlier node
     (`luminus_elaboration`, `tests.rs`).

10. **One equation for one pair.** Built.
    - `Equation::equating(first, second)` names no hole; the engine hands
      it the pair in the language's order, so the pair met at several
      holes, or either way, is one action. The machine keeps the holes it
      met each pair at (`met_at`): a refusal stands at the one the
      language's order puts first, with what its maker said of it
      (`Met::Unequal`), and the core places the fault at that hole's node.
    - Where two values meet, every value the space's view holds equal to
      one is equated with every value it holds equal to the other, in
      Machine.v (`equation_posted`) and the Rust (`add_equation`): a class's
      equations are all its pairs. The language's equation may take two
      values as one and tell their parts nothing (`next(3)` and `4`), so a
      value equated with the first value of a class alone left a part one
      with that value's part only, and the hole settled at another value
      in another order. The search compares the values each hole's class
      holds across the orders; `settled/part_of_pairs` and
      `settled/part_after_joining` end two ways with an equation
      against the first value alone, one way with every pair.

11. **A trial kept once its frame has no choice left.** Built.
    - *Design:* a hypothesis for a type that holds a hole is one
      candidate to a trial, and "where a later proposition of the
      definition is then left with no answer, the next is tried"
      (`language/syntax.md`, A proposition left out). A trial whose
      opener says it holds to the end of its frame is kept only once its
      body has answered and no choice is left inside it; until then its
      barrier takes the choices inside it, so a later choice that finds
      no answer fails it, and its opener tries the next candidate. Every
      other trial is kept once its body has answered.
    - *Machine.v:* `Trial whole`; the language says of a question whose
      rule opens trials whether they hold to the end (`to_end`), read off
      the opener's innermost question (`holds_to_end`). The search's
      `trials/hypotheses_to_the_end`:
      `p: P(?x) = _` and `q: Q(?x) = _`, with `h1: P(1)`, `h2: P(2)`,
      `k: Q(2)`; p tries `h1`, `q` finds nothing, p's trial fails and p
      takes `h2`: `?x = 2` in every order. `trials/hypotheses_kept_first`,
      the trials kept at once, is refused. The quick check holds.
    - *Rust:* `Action::holds_to_end`, read off the action whose rule opens
      the trial (`SpaceKind::Trial { whole }`); the corpus holds
      `trials/hypotheses_to_the_end` and `trials/hypotheses_kept_first`,
      and agrees in every order.
    - *Who:* the hypotheses (stage 6), when they are written.

12a. **The barrier found by a scan.** A barrier's choice, freeze and
    open read walk every space inside it (`choosing.rs`, `choose`,
    `freezing.rs`, `answer_open`), and the settled walk finds a space
    with a step by trying each stable one (E, the settled step).

16. **A read of every value of a hole's class.** Built.
    - *Design:* a rule reads a hole's class by being taken up once for
      each value the class holds, past and future, each as it joins, in
      no order it can observe; the reader goes on at once. This is
      LVish's handler (Kuper et al., POPL 2014, §3.1), run for every event
      at or below the state; their Example 5 shows that a callback run for
      the first event, or the latest, follows the order. It is what entry
      10 does for equations: a value meets every value of a class, not the
      first. What a copy tells for its value is entailed by that value
      and the rule's constraint, so the tells of all the copies together
      are one set in every order. For the unifier (B.13) the copy of a
      told hole's value into another hole becomes one tell for each value
      of the class; those join the other hole's class, and its settled
      value picks among them by the language's order, the same in every
      order.
    - *It reads no absence, and it acts.* A copy reads a value the class
      holds, and the class only grows, so it needs no `Absence`. It posts
      and its copies tell, so it takes `Acting`: only an action's function
      makes it.
    - *Where a copy runs, and when the read waits.* The read waits until
      the class holds a value, as `Final` of the hole waits for its head:
      until then what it will take up is its space's work, and the space
      is neither stable nor kept. Then it is posted in its space, as an
      action is, and goes with that space's layer: kept, to the space
      around; failed, nowhere. A copy is posted in the outermost space
      whose view holds the read and the value, so it runs once there and
      in each space inside, as an action does. The search found both
      rules: V5 parted between orders while a read posted at once let its
      space be kept before the first value, whose copy then ran outside
      the attempt in one order and blocked it inside in the other.
    - *Machine.v:* the role `Each`; the read is posted as `Handles`, named
      by its place, its continuation kept; `taken_up`, as every step ends,
      posts `Took` of each read and each value of its class in the view
      of each group, the groups outermost first, a task that runs the
      continuation given the value at the place `run_at` gives `Took`.
      Its refusal is a conflict (`Untaken`).
    - *Search:* V1, `?a` told `next(3)` and `4` beside a rule that tells
      `?b` `List` of every value of `?a`: `?b` settled at
      `List(next(3))` in every order. V2, the rule that waits on `?a` and
      tells `?b` `List` of the value `?a` leads to, the one told first:
      the ending follows the order. V3 and V4, a value joined in an
      attempt is taken up there and goes with it, or is kept with it. V5
      and V6, the read made in an attempt. A random family of 24 programs
      in the quick check (`holes read by every value`): producers tell
      holes values that convert, a copier reads every value of one and
      tells another, beside or in an attempt; every order ends alike, the
      classes of every hole compared; 150 more drawn from seed 4 end
      alike, with local confluence on 2,574,235 pairs. A copier that tells a hole of the class it reads a
      larger value grows the class without end in some orders, as any
      rule that tells larger values does; the bound refuses it.
    - *Rust:* `luminus_rules::every_value(acting, hole, body)`, a bracket
      as `attempt` is: the engine replies `Read(None)` to the run that
      read, which goes on, and keeps a copy of its top frame (the frames
      are `Copy`, as a trial copies them); each copy is resumed with
      `Read(Some(value))`, runs `body(value)`, and ends at
      `Verb::TakenUp` with its answer (`reading.rs`). A copy stands at
      the place of its run under the name of its space, after every run
      of an action or an equation there; two by the places of their
      reads, then the language's order of values. A step notes the holes
      it bound, the equations it posted and the spaces it kept, and reads
      again only the reads whose class reached one of them; for each, the
      spaces that may hold more of the class than the space around are
      the holders of the bindings and equations the class reaches. The
      audit holds it to Machine.v's sweep after every step of the tests.
      The corpus holds V1, V3 to V6 and the random family, and the Rust
      agrees in the engine's order and the drawn ones;
      `tests/every_value.rs` runs it through `#[waits]`, 201 orders.
    - *Cost:* a read posted, O(its frame); a step that moves a read, O(the
      bindings and equations its class reaches, with their holders, and
      the class in the view of each holder among them); a copy, O(its
      frame). A step that moves no read costs nothing.

#### B. The unifier's waiting and pruning

Files: `luminus_elaboration` (`unify.rs`, `rename.rs`), the checker's
`conversion.rs` (`Unify`'s holes known filled). No engine file.

12. **One retry for each hole filled.** Built.
    - The rule for `Unify` waits on any of the holes that block it
      (`any_filled`, Agda's `UnblockOnAny`) and reads them again, all at
      one instant (`as_they_are`, one step of the engine: no other task
      steps between two of the reads). The read takes an `Absence`, which
      the engine hands only to the function of an action that declares it
      reads one (`ReadsAbsence`): `Unify`, and `Taught`, the same rule in
      its trial.
    - It prunes an argument of a hole met only where the argument holds
      rigidly a variable the inversion lacks; one that fails only for a
      hole it holds, or for the hole solved, makes the pair wait. A
      conflict stands at the hole at the head of the pair as met.

13. **What a step tells does not read whether a hole is told.** Built.
    - *The cause it closes.* A step that tells one thing where it reads a
      hole open and another where it reads it told is not monotone
      (LVish, POPL 2014, §3.1, Example 5; the search's R2, R4 and R5).
      The unifier had that shape: knowing less, it solved or wrote a
      mention; knowing more, it compared or copied the value told first.
    - *The structure.* Each step is two parts (`unify.rs`, `rename.rs`).
      What it tells comes from the pair as it stands, every hole flexible:
      a hole at a head is solved, and a hole met is written as its mention
      or pruned, told or not; a hole solved that is told meets its value as
      an equation (`Equate`). The walks that tell are handed no read of a
      hole. Only where nothing is told of the pair as it stands does the
      step go on, through the holes it waits on that its reading
      (`HolesRead`) has told: those read at one instant, and those its own
      run filled, read as the run told them.
    - *What it makes unwritable.* Two reads of one hole in one step: a step
      reads only its `HolesRead`. A told side compared where it would be
      solved: no tell reads told-ness. A hole the run filled solved again:
      the run reads it as it told it, and never solves it.
    - *The trial of what a branch taught* is posted in every order, and
      compares with a hole told at its barrier, so it is kept with no
      change or given up.
    - *What the pair as it stands waits on is kept.* A step that goes on
      through told holes says beside what it found the holes the pair as
      it stands waits on (`Step::standing`). The rule ends only once none
      of them is left untold, and reads the pair again as it stands each
      time one is told: a head whose spine held an open hole is solved in
      every order, not only in one that told that hole first.
    - *Two holes neither made under the other meet.* Neither is solved as
      the other: a hole made under a branch's refinement would stand where
      the refinement is not. Neither is told the other's value: the hole
      told second would be told the value of the one told first, which
      follows the order. The pair waits until both are told, and compares
      them (`Shaped::Meet`). A mention of a hole pruned to the variables
      the other's renaming has would be the most general solution, as in
      the elaboration-zoo; it needs a hole made at the scope the two
      share, under neither refinement, which nothing makes yet. No program
      of the measure meets the case (0 in the library and in
      `elaboration/`, `matching/`, `propositions/`).
    - *A closure is read folded.* The renamer reads each closure it writes
      with a reader that reads forms folded (`Reading::Folded`,
      `evaluate.rs`): a projection, a `match` or a field of a value that
      waits is added to it as it stands. A recursive call in a branch then
      stays the call its source writes, where evaluation opened it into a
      new `match` on a field without end.
    - *A value that read a hole is kept with its answers.* The memory of
      evaluations and weak heads keeps each question a value read with its
      answer, and a reader takes the value only where it reads the same
      answers (`waiting.rs`, `Reads`). A value that read a hole was not
      kept at all, and the renamer's reading of one head was computed
      again at every step of a Unify and at every value around it.
    - *A `match` is written only as the language's rule checks it.* Its
      branches state the equations the unification of its scrutinee
      leaves, and a weak head substitutes arguments for parameters, so a
      variable scrutinee may stand as a value that is none. The renamer's
      walk keeps its context (`Unifying::walked`) and reads the rule on the
      written scrutinee (`luminus_checker::branchings`, `enter` read by a
      reader with no question); a `match` whose branches state other
      hypotheses is a form not written. A form not written tells nothing:
      where the value as it stands waits on a hole and only its unfolding
      is not written, the pair waits; the rule goes on through the told
      holes at the heads and counts the pair apart only once those are all
      told; of two holes either of which may be solved as the other, the
      other is solved where the first is not written.
    - *Open: the copy.* A step that goes on through a told hole reads it as
      the value that leads its class (`Final`, answered at the hole's
      head), which is the value told first, and a step that then tells
      another hole tells it part of that value: the other hole's class
      follows the order. `part_of_valid_is_valid` parts so: the pair at
      statement 15, node 52 solves the hole at node 62 as `Invariant(?)`,
      a mention of the cast's hole, in the engine's order, and as
      `Invariant(join(?, b))`, the value that hole was told, in the order
      drawn from 1013. Reading the hole's settled value in place of its
      lead (`settled_value`) freezes the hole's class at a barrier, and the
      rule then tells the same hole again (a told hole is solved too): the
      engine stops at a fact written after it was frozen. The structure
      that fits is the one entry 10 gives equations: a step goes on
      through every value of the told hole's class, each as it joins, so
      what it tells is the same in every order. It needs a read of the
      values of a hole's class that waits for the class to grow, which the
      engine does not have (`luminus_rules`, `luminus_machine`), and the
      rule to read the pair again for each: an engine piece and a change of
      the rule's loop.
    - *A hole told a function, applied, reads as what it reduces to.* A
      solution writes a hole's mention, so a hole that stands for a
      `function` is mentioned applied; read through, it was the function
      applied, which no type is inferred of (`Unread`:
      `subtraction_of_natural`, the four of `levels/written_back.lus`). The
      walk that reads a term through writes it as the function's body
      under a binding of each binder to its argument (`growing.rs`,
      `told_function_applied`).
    - *Where nothing can be written, the pair goes on only through a hole
      its rule decides.* Going on through a hole another step solves copies
      the value told first with the levels and the sites of its own place:
      24 definitions counted apart on one-store were refused where today
      stands. `some` stood by such a copy and is counted apart at a
      mention under a mention that writes no site (the block's own `Option`
      under an instance), a form the store does not write.
    - *A value is renamed once in a walk* (`Renamings`): renaming as it
      stands and again once opened renamed each level twice, 2^k for k
      levels.
    - *A value is unfolded to be renamed only where what fails is rigid*:
      a variable that escapes, the hole solved met again, a prune. A value
      that waits on a hole waits as it stands and is written as the source
      wrote it once the hole is told; unfolded, it was written with the
      `match` its definition takes apart, which the stage of decided holes
      reads as another atom (`natural_positive_factor_cancels_from_equality`).
    - *Open: the copy, read through every value of a class.* With the
      engine's `every_value`, the rule read a told hole no rule decides
      at each value of its class, each in a copy of its run, given as the
      run's own fill. `part_of_valid_is_valid` and
      `step_keeps_validity_beside_frame` end alike in every order with it
      and without it (the second counted apart, a binder left open). Over
      the whole measure against 2247882f it does worse: each copy tells
      what its value entails, so a class that held one value holds
      several, and what reads a class's lead reads the one told first.
      The type of `0` in `outside` (`constants/checker_call_anywhere.lus`)
      is written `u64` in the order drawn from 7 and the application `u64`
      names in the engine's. The values the copies tell are read again by
      other reads: six library definitions reach the bound of steps, and
      the library's peak grows from 260 MB to 1.9 GB. Taking the copy out
      of the unifier needs what writes a term to read a class as one value,
      the value it is settled at, and the copies to tell no value a class
      already holds in another form.
    - *Open: the block's own member written under an instance.* The store
      writes a mention of a member of the block in work only under its own
      instance (`written.rs`, `mention_written`): a solution that names the
      block's own `Option` at levels read under another instance is a form
      not written ("a mention under a mention that writes no site"). `some`
      (`tests/elaboration/unknowns.lus`) stood on one-store only by copying a
      told hole's value, and is counted apart there. Writing it needs a site
      for the path of the block's own instance, as `mention_written` writes
      one for a member of another block.
    - *A side that reads through to the hole solved is that hole.* A pair
      `?S = ?H`, where ?H's mention cannot be written and ?H was told ?S,
      was refused as an occurrence of ?S, in the orders that told ?H
      first. A told hole at the head of the side is read through by the
      pair, where one hole met twice is one hole's two spines
      (`functions` in `equality/casts_open.lus`, `on_tuples`,
      `part_of_valid_is_valid`).
    - *A hole its maker tells at once is decided by its rule.* The type
      holes of a loop's telescope, and the copy of a type a renaming reads
      (`holes::told`, `renamable`), are told by the form that makes them,
      as it makes them (`Stands::Unwritten { told: true }`). Taken as
      holes a pair may solve, the copy of `witness`'s type in `count`
      (`loops/telescope.lus`) was solved as `Is(#n)` through the binding
      `i = n`, where the join point reads it renamed to its own `i`: the
      call of the join point was checked against `Is` of the `i` outside
      the loop. Counted among the holes their rule decides, a pair waits
      on them and reads them through.
    - *A function whose kind waits on a hole, applied, is its body under
      the arguments* (`luminus_checker`, `apply`): its kind is no part of
      what it computes. Applied, it stood as a value waiting on the kind
      hole, which no pair reads as a hole: `No(x)` in `excluded_middle`
      (`propositions/classical.lus`), `No` a function of the body whose
      kind its signature tells, was compared rigidly with `Or(?A, ?B)`, the
      comparison posted the same pair again, and `?A` was never asked. A
      side at a kind hole now waits on it, unless it meets a function or
      a function type, which tells it its kind (`rename.rs`, `kind_met`):
      a step says `Rigid` only of two heads that are no hole.
    - *The whole measure* against `explore/one-store` at d1a3f965: 0
      differences between orders, none with no verdict; of what stood or
      was the same, only `some` does worse (counted apart by decision).

#### C. The type holes

Files: `luminus_rules` (`values.rs`, `verbs.rs`, `requests.rs`,
`declared.rs`), `luminus_structures` (`Identity`, `Id`, `Filled`,
`Dictionary`), `luminus_rule` (`identity.rs`), and their uses in the
checker and the core. No change to Machine.v. Each lets a rule's result
follow when something happened, and today only tests, clippy or a text
search catch it.

13. **What a rule can read of the order, and the type that forbids it.**
    Most severe first.
    - **A hole read as told.** *Frozen terms.* The value that leads a
      hole's class is the one told first, and two values of a class
      convert: they have one weak head and need not have one form. Built:
      - *The type.* `final_value` and `at_least` read a block's fact alone
        (`Owned`). A hole is read by what its reader is: `settled_value`,
        `every_value`, or `lead`, which gives the lead only as a type the
        language declares a lead (`Leads`). The checker's `Lead` gives the
        rules no form: its solution is read by the checker's reader, at
        the weak head (`Reader::hole_opened`, `kind_opened`). A term's
        form comes from the solution a hole is settled at, from what a
        rule fills itself, and from the values the engine hands an
        equation or a read of every value. A `final_value` of a hole, or
        a `lead` read as a solution, does not compile, but by a value
        forged from a word (below).
      - *A hole its maker decides is read by its binding.* `Lead::decided`
        (`decided_solution`) reads where such a hole leads, its class's
        first value: one value only where its rule bound it to a value.
        Bound to another hole, a node's whose term mentions it, it leads
        where that hole's class leads, and unification may tell that hole
        two values that convert (the 95 definitions above). What its rule
        bound it to is the read that is the same in every order.
      - *What it moved.* The number writes its type as its type hole's
        mention, read through where its member freezes (`roles.rs`); every
        read through is the settled one (`block.rs`, `settled_through`);
        the trial of what a branch taught waits on a hole's lead and reads
        no form (`unify.rs`). The whole measure against 8635ea9f: 0
        differences between orders, and seven definitions that write a
        number at a type that is no number (`Content(T)`, in
        `tokens/building.lus`, `memory/fields.lus`, `memory/reads.lus`,
        `constants/key_at_erased_call.lus`) refused at the number, where
        reading the told type through had waited for ever on a hole the
        type does not need, counted apart; the library 0.2% more
        instructions.
      - *A hole its maker decides is read by its binding* (`bound`): what
        its rule bound it to, the same in every order, where its class may
        hold more (a term that mentions another hole binds it to that
        hole's class). The engine refuses the read of any other hole
        (`Fault::NotDecided`). The question of a node's hole and an
        operator's part read it so (`holes.rs`, `decided_solution`).
      - *One reader outside the checker takes a lead's form, by its
        name:* `Lead::told_first`, the unifier's copy (the type of a
        solved hole with a spine, `type_told`, and of a pruned hole,
        `pruned`), and the tests that run in one order.
      - *Three readers inside the checker take a lead's form:*
        `holes_told` waits on the holes the lead reaches; `form_through`
        reads the form of a part (termination, below: the form of a term
        still being written); `named` reads the variables a value names
        through its holes (`world.rs`). Each follows the value told first.
      - *What the type does not reach: a value read through a lead.* The
        reader opens a told hole to its lead's value, which is right at
        the weak head; a walk that then writes the value it opened writes
        the lead's form. The renamer does so where it goes on through a
        told hole (`rename.rs`, `opened_hole`): the copy, at the level of
        values. A value carries no mark of the holes it was read through,
        so no type forbids it yet (the next two entries).
      - *What the unifier's copy needs to come out.* The class read as
        built (`every_value`, a copy of the run for each value) reads the
        value each copy is handed, in place of `told_first` and
        `opened_hole`, and no reader of a term now reads a class's first
        value: every term frozen reads the settled one. What is left is
        what a copy tells: a solution written from the value it was handed
        joins the told hole's class to each other class it reaches, one
        value for each value of the class, each another form of one value,
        and their readers run again for each (the library at 1.9 GB). The
        structure that tells nothing of a form goes on through a told hole
        by its weak head alone, which every value of its class shares:
        the hole is told its head over new holes of its scope, one for
        each part (Huet's imitation, entailed here, as the hole is told: a
        step every later filling keeps); the engine's equation of that
        value with each value the class holds takes each apart into the
        new holes (`Equate`, once for each pair, as now); and the pair goes
        on as it stands, the told hole read as its head, so another hole
        is solved by a mention of a new hole, never by a copy. Each new
        hole is settled at the least of the parts its equations hold, the
        same in every order. Its cost is a hole for each part of a head
        gone on through, where a copy of the run for each value costs the
        rest of the run again. A head that is a variable or a stuck
        elimination is imitated the same way; one that cannot be written
        with new holes for its parts (a `match`, a closure read folded)
        waits, as a form not written does now.
      - *What imitation rests on.* In the library the unifier goes on
        through a told hole about 390,000 times, read by read: to a
        variable with eliminations about 175,000, a stuck call 83,000, a
        rigid application with arguments 60,000, a head with no part
        (a variable, a call or a rigid value with nothing applied) 78,000,
        and sorts, function types, tuple types and numbers the rest. A
        head with no part is the whole value, the same in every order, so
        it needs no new hole. Every other is read by many runs of `Unify`:
        an imitation each run makes for itself fills the hole with a value
        of its own, new holes and all, so the class grows by one value for
        each run that goes through it, as it grew by one for each copy of
        `every_value`. The imitation of a hole is one, whoever makes it,
        only where its parts are named by what their maker says they are:
        part `i` of the hole `h` at its head, the same hole in every run
        (Machine.v `hole_of`).
      - *What two builds of it showed* (`explore/type-holes-imitation`).
        Every value of a class has one weak head only where the head is
        rigid, a constructor or a type former: two values that convert
        may stand at two neutral heads, a variable or a call stuck, by
        eta, a proof or an unfolding, so an imitation of a neutral head
        follows which value was told first. Imitating rigid heads alone,
        22 definitions more differ between orders, as the imitation is
        told only in an order where a step goes on through the hole told:
        where the hole was not told yet, the pair as it stands solved it,
        and its class holds no imitation; a hole settles at the least of
        its class, and the mentions of the parts are values of it. A tell
        that is entailed keeps the store one only where every order makes
        it: the imitation of a hole told a rigid head wants telling
        wherever the hole is told, not where a step reads it.
      - *Where the imitation is told: in the join.* Two places were
        proved in the search (`../proof/search/wide.ml`). An action of each
        hole that reads every value of its class (`every_value`) and tells
        a rigid one's head over parts named `(hole, head, place)` holds
        (`imitation/part_settles`, `imitation/part_is_told`,
        `imitation/part_read_from_head`, `imitation/hole_never_read`, IM1,
        IM2, `imitation/part_holds_two_numbers` and IM4; `./run.sh wide
        imitation`: `imitation/part_is_told`, IM1,
        `imitation/part_holds_two_numbers`), but costs
        the library 9.3% more instructions for reading the classes alone,
        one action for each of 60,407 holes where 22,016 pairs of a hole
        and a head are ever imitated, and leaves a group waiting on a hole
        nothing tells (`imitation/hole_never_read`), which refused three library definitions that
        were counted apart. The other place is the engine's tell, built in
        Machine.v (`told_value`, `equation_one`). The language gives the
        engine only a value's shape (a hole, a rigid head over its parts,
        or a neutral value) and how to rebuild a head over parts; the
        engine imitates, names the parts `(hole, head, i)`, chooses the
        equations and their order. A hole told a value of a rigid head is
        bound to that head over its parts, and the value is taken apart
        against the imitation in the same step, down through rigid heads.
        Only a pair the engine cannot take apart, two heads apart or a
        neutral value, is the language's equation, run as a task. Where
        the value reaches the hole, the hole is bound to it as it is, a
        cycle the step ends on: imitated, each part would be told a value
        that reaches it again. A class with an imitation settles at it,
        each part read through. The tell is one recursion on fuel; at its
        end the pair goes to the language's equation, which tells the
        same. `next` and `Thr` are neutral in the search: their equations
        compute or make a hole, so their parts are not one exactly where
        the values are.
      - *What the search proves of it* (`./run.sh wide join`; each of the
        122 programs of holes run alone, in seconds,
        `imitation/part_is_told`, IM1 and
        `imitation/part_holds_two_numbers` under `CAP=100000`). Every tell of a rigid value imitates: a hole no
        rule decides that a layer binds to a rigid value is bound to its
        imitation, in every state reached (the check fails 735 of the 919
        states of the join's programs with the imitation off). Every program ends alike in
        every order and as expected, its classes read alike, and two
        machines alike end alike (96,933 pairs). A class with an imitation
        met through it alone (`THROUGH=1`) gives the same in every
        program, in 164,376 states where every pair takes 165,060;
        `imitation/part_holds_two_numbers` takes 56,192 where it takes 97,676. With the taking apart posted
        as tasks, one for each pair, the search tried every interleaving
        of them: `equations/through_made_hole_in_attempt_and_frame` took
        more than 60,000 states, where it takes 1,589, as
        each order took 38 steps of equations alone where it takes 6.
        `imitation/part_read_and_told`, IMJ2,
        `imitation/part_of_two_numbers_told` and
        `imitation/second_part_read_and_told` take 93, 86, 546 and 94
        states. V2, which reads `?a` as it
        is, answers alike with the join: `?b`'s part is read through to
        `?a`'s class, which holds both values. Its store still follows the
        order, as `imitation/part_read_and_told`'s and
        `imitation/second_part_read_and_told`'s do: each reads a hole as it is. Run
        with the imitation off, the search's quick check holds but one
        part: `holes, random` checks 435,311 pairs where its share is
        400,000, all in one program that no engine ends within 40,000
        states, cut at 5,000, where a tell that binds every part at once
        wakes more readers in a step (55 pairs a state, 33 before). Every
        program that ends takes as many states or fewer. Its cost in the
        library follows the rigid tells: the imitations once each, 14,377
        part holes, one equation for each of 39,028 rigid values told, and
        a class met through its imitation, 2.5 equations for each of its
        22,016 classes of a hole and a head where every pair would come to
        more. Not built in Rust.
      - *What a rule can still read as told under that interface.* The
        language, given only shape and rebuild, reads no class as told. A
        rule still can, in three ways:
        - a hole read as it is (its lead). A class with a rigid head leads
          to an imitation, but where two classes that each hold one meet,
          each hole keeps its own, and a hole told after they met leads
          to the other's: which part holes a lead names follows the order
          (`settled/part_after_joining`). Whether a hole is open or told
          follows it too (`imitation/part_read_and_told`,
          `imitation/second_part_read_and_told`, V2). A typed read, the head by threshold and a lead that gives
          no form, removes it.
        - every value of a class, each as told (`Each`). It sees the
          imitation as a value of the class, and a value in two
          representations (`List(?d)` beside `List(3)`, `?d` being `3`). A
          typed read keeps it: it is the read the unifier's waiting needs.
        - the value a class settles at, where its holes are not read
          through. A class with an imitation settles at it read through,
          the same in every order. A class with no rigid head settles at
          its least value by the order of texts, which reads a hole inside
          a value as written. A typed read, the settled value read through
          recursively, removes it.
      - *Differences between orders it is to clear.* The measure that reads
        every part of every form (e7a305f4) and the forms-roles sites
        (18f180d3) show five; all freeze a value the order chose.
        `rational_sum_of_integers_is_integer_sum` froze a decided hole at
        the least of its class, which a hole bound to it fills by the order:
        a member now freezes a decided hole at its binding (`block.rs`),
        and it is alike. `excluded_middle` conflicts in the engine's order
        alone, and the attempt run again in the order of the source writes
        other terms: a check finds a proof where `v1(?)` is asked, as the
        proof stage reads `v1(?)`'s type, a type hole every order tells
        `?H2(v0)` by the pair as it stands, through its leads, and `?H2`'s
        lead, the value told first, is no proposition in that order. No
        solution of the definition is told after a step goes on through a
        told hole, and the solutions told are one set in both orders: the
        order enters by the lead read, not by a copy. `is_proposition` reads
        a type hole through its lead, which is safe only while its class is
        one value up to conversion, and is the read an information layer
        would make wait for the class. `decide_integer_equal`,
        `decide_order_of_natural` and `decide_less_or_equal` settle a hole
        told two values that convert at a different one by the order.
      - *A decided hole read by its binding in a step.* Read so, a hole
        whose rule wrote a mention of another hole is that mention, and
        the step waits on the other hole for a round more where its lead
        read through at once: three definitions reach the bound of steps
        (`round_magnitude`, `part_less_is_transitive`,
        `rational_product_with_inverse_is_one`), and the library holds 878
        MB where it held 194. The step still reads a decided hole by its
        lead; the question of a node's hole and an operator's part read it
        by its binding (`bound`).
    - **`identical` and `==` on a value not read through.**
      `Identity` is given to every `Eq + Hash`, and `#[derive(Identity)]`
      writes `PartialEq`, so `Sides`, `Expected`, `Node` and `TypedNode`
      have `==`; `Infer` and `Check` join their answers by handle. A "no"
      changes the outcome in `equality.rs` (a cast written),
      `properties/mod.rs`, `properties/stated.rs`, `world.rs`
      (`wholes`), `arithmetic.rs` (atoms merged). *Verdict.*
    - **A node of a value not read through.** `Store::node` is public,
      with about 256 uses, and `Head::Hole` is matched in about 26: a
      branch on a hole sees whether it was read yet. *Verdict.* A reader
      that asks for a weak head says so only in its words:
      `Reader::number_type` reads "a type at its weak head", and the rule
      of a number hands it the type as evaluated (`features/numbers.rs`).
    - *Built of the node.* What a value is is read at its weak head: the
      reader alone makes a `WeakHead` (`Reader::weak_head`), a hole at its
      head read through, and `Store::node` reads one; a read of a value as
      written says so (`Store::node_as_it_stands`). Of 189 such reads, 100
      took a weak head their function or its caller had just read, 49
      write or wait, 27 handle holes by design (conversion that requires,
      the unifier's `HolesRead`), and 9 decided by a hole they had not
      read. Seven of those now read the holes at their head through, no
      definition opened: an operation (`operation_of`), a number
      (`is_number`), a value's type and whether it is a proof (`type_of`),
      what a value names (`names_variable`), whether a call goes down on a
      piece (`goes_down_on_a_piece`), and the canonical walk's visitors
      that answer whether they met something. Four library definitions
      then stand as today does (`lookup_*` in `logical.lus`); the measure
      0.8% more instructions, no difference between orders more. One is
      the decider's and was read through already (`called_type`). One is
      not a local read: whether an answer's share is erased reads the
      answer's type as it stands (`Acting::answer`), and reading it at its
      weak head would make a typing wait on its own type hole; what is
      erased is the count's to say where it replays the share, once the
      type is known. Four reads are not judged yet (`applied`,
      `variable_level`, `copied`, `declared_closure_in`).
    - *The type of these two.* A value read at its weak head is not
      enough to have identity or a node read whole: its head is the same
      in every order, but its arguments are parts of the term evaluated,
      and where a hole was read through, that term is the lead's, the
      value told first. Two values of one class have one weak head and
      need not have one form, so two weak heads read through a hole may
      differ as they stand and be one. What is the same in every order is
      the head alone: which global, constructor, variable, sort, and how
      many arguments. The type: a weak head gives its head kind, which a
      rule may compare and branch on, and its arguments as values, which
      have no identity and are compared by conversion; a value outside
      the store has no identity and no node; the memos keep identity for
      their keys, through a key only a map compares, since a memo may
      save work and never change an answer. The derive then writes
      `Identity` alone, and the stores (`Interned`, `Filled`, `Map`) key
      by it, not by `Eq + Hash`: in the checker alone that is 126 places
      that do not compile, first the stores, which the old kernel shares
      (its types keep `Eq + Hash`, which gives them identity). Not built.
    - **A fact read whole read with no `Acting`.** Built. How a fact is
      read is in its type (`Fact::Read`: `ReadAsTold`, or `ReadWhole`),
      and `Join` and `Union` each require theirs, so a fact is listed one
      way. `owned` names a block's fact typed by its kind (`BlockFact<F>`):
      `final_value` reads one read as it is told, `whole_value` one read
      whole, with what acts, `at_least` either. A block's try is handed
      what acts there, and the three whole reads of the rules (the levels
      in the checker's try and the core's, the actions told in the
      core's) take it. A guard reads a fact as it is told.
    - **The bound follows the memory.** *Verdict, near the bound.*
      - *The fuel counts work, not calls.* Built. A world says what its
        runs' fuel counts (`Runs::SPENDS`): the checker and the core count
        work alone (`Spends::Work`), a node evaluated and a head opened, one
        each, besides what a rule says it does (`Region::spend`), so how a
        rule is cut into calls moves nothing (`call_opened` written as two
        waiting calls ran `length([0; 100000])` out of fuel). The kernel of
        today counts each call besides (`Spends::Calls`, the default), as
        its evaluator says no work of its own. The bound is 2^22 steps,
        about twice the most a run spends that ends within it over the
        measure: 2.3 million, one block, every other under 71,000. The
        measure: 0 differences between orders, no row moved;
        `equality/deep_rows.lus` (`differ`), which today refuses and the
        core runs to the bound, costs about twice what it did, the
        `equality` process 2.1 times.
      - *A memo's hit.* Still free, so a run that reads what another kept
        spends less than one that computes it, and near the bound one
        order passes where another is spent (`evaluations`, `heads` in
        `evaluate.rs`). A hit that spends what its entry cost is the same
        in every order, but counts shared work once for each way to it: in
        `literals/computed.lus` (`masked`) one hit came to 7.6 × 10^11.
        What is the same in every order and linear is a run that pays each
        distinct computation it reads once: an entry keeps its own work and
        the entries it read, a run the entries it has paid, and a hit walks
        what it has not paid. Built once, on `explore/type-holes-paid`: 0
        differences between orders and no row moved, but the library held
        57% more heap (194 to 304 MB) and ran 4.5% more instructions. Not
        the nodes nor the set paid: the entries each computation in work
        has read are kept beside the run, and a run's state is copied into
        the world's store at each pause, as the questions it read are
        (`READS`): 3.4 million pauses copied 24 million entries. It wants
        the computations in work kept where a pause does not copy them,
        each entry written once.
    - **A value forged from a word.** `ValueId(word)` is public, `u64::of`
      reads any value's word, `Cell::new` and `Cell::index` are public
      (`Cell::of` of a word in the checker's `values.rs` and the core's
      `rename.rs`), and `Ends` is forged through `BlockEnds::of`
      (`block.rs`). A text test (`structure.rs`) keeps them out. The
      engine's `Acting` has no `Value` and cannot be forged. *Type:*
      `Value::of` private to `luminus_rules`, a word typed by what it
      holds (`ValueId<T>`), cells made by the engine alone, `Ends` given
      by the end's rule alone.
    - **A number in the order of creation.** `Half::half`, `Id<T>`
      (`Ord`, `word`, `index`), `Site` and `Import` (`Ord`, `index`) are
      public; `Dictionary::entries` iterates by such an order. A hole's
      name holds none (Holes, above), and `told_order` reads a kind's site
      by what it is, the node it was written at and the scope it was
      written in (`World::scope_order`): one node's function type written
      under two clocks makes two sites, which a number alone told apart
      and the node alone tied. Read still, where a number of the
      block in work is one the store that grows gave as it was written:
      the checker's order of instances and of a level's atoms
      (`instance_order`, `at_order`, `values.rs`), which compare two sites
      by their numbers, where the core's order of solutions reads a site
      by where it was made (`SiteMade`, `order.rs`). One order of sites,
      the checker's, given the language's order of holes, serves both.
      *The place of a fault.* *Type:* `Id<T>` is both a place (a member
      in its block, a statement in its file), whose order is the text's,
      and a store's number, which has none: two types, the second with no
      `Ord`, `word` or `index` but where the store reads it.
    - **No content order of the checker's values.** Two runs of `Unify`
      or `Taught` differ, where the order of runs finds them equal, in
      their two values and in what they are read under (`ReadUnder`:
      clock, refinements, context, depth), and two holes in their scopes
      (the same `ReadUnder`), and two `FromTable` in their scope and
      callee: 155,944 runs and 387 solutions over the measure (entry 5).
      A value is a handle of the store, whose number is the order it was
      made in, and the checker orders none by what it holds; a scope it
      orders by all it holds but the values of its refinements and of its
      variables' types (`World::scope_order`). *The order of
      runs, and so which choice, stuck space and task of a member run again
      in the order of the source goes first.* *Type:* an order of the
      store's values by what they hold, in the checker, given the
      language's order of holes: a node by its tag, then what it holds of
      its own, then its parts, a loop over pairs as `order.rs` reads
      terms, a closure's term read in its source; `pairs` (`runs.rs`) ends
      on it, and `order.rs` reads a scope by it.
    - **A join told which value came first.** `Join::join(old, new)` and
      `Fact: Ord` are order-free by convention, checked in tests. *Type:*
      a join of an unordered pair; a fact's order by a key of its
      content.
    - **The form of a term still being written.** A rule of the checker
      that reads a term as written, where the elaborator writes a hole,
      sees the hole and not what it stands for: termination twice
      (`form_through`), an action's name given to a constructor
      (`held_as_name`); `calls_through` and other reads of a term's
      syntax remain. *Verdict.* *Type:* the form of a term the checker
      is given is read through its holes, and the raw form only by the
      walks that write it.
    - **A clock that sees what the block decides at its end.** A clock
      read inside a member's attempt that sees the actions, the kinds
      or the block whole waits on a statement told only once every
      attempt has ended, and hangs it (`Clock::kind_found` was one).
      *Type:* the clock of an attempt is a type of its own, which no
      reading of the block's end takes.
    - **The scope of the kernel of today.** The engine's verbs of scope
      (`under`, `depth`, `variable_type`, `variable_value`, `in_force`,
      `ask_on`, `Uses`) serve the kernel of today alone; they go with it
      at step 8.5. Until then the structure test holds that only
      `luminus_kernel` calls them, so nothing new comes to rest on them
      (`only_the_old_kernel_calls_the_verbs_of_scope`): no other file
      takes one from `luminus_rules` or writes its verb by hand, but the
      engine's and the crate that declares them. Built.

#### D. The memory

Files: `memory.rs`, `../proof/rules/Memory.v`.

14. **A run that ran a round is not kept.** `Memory.v` proves a record
    takes again only a run with no round (`kept_kind`), so the class of a
    type and a judgment run again at each ask. Cost only.

15. **An ask does not join a run of its question in flight.** Asked
    while it runs, a question runs again. Cost only; the checker's
    sequence needs it (below).

#### E. Cost

Files: `lib.rs`, `spaces.rs`, `trail.rs`, `memory.rs` beside A; then
`choosing.rs`, `freezing.rs`, `holes.rs` once A is done. Each costs more
than what it reads or writes:
- **the settled step**: it walks every task within the space
  (`tasks_within`, O(the live tasks)), and `stuck_inside` is quadratic
  in the spaces inside. Instants asks "a
  barrier found where the try's queue is empty", one for each choice:
  part of "finished";
- reading another block's fact, and every recount: `block_key_of` finds
  a block in a list, and `gone` loops over every verdict, where a flag
  would do;
- `wake_answering` wakes every answering task at each task removed;
- `note_settled_written` checks every frozen hole at every binding,
  each a closure of equations, where its header says nothing is paid;
- opening and keeping a trial walk and recount everything in the frame;
  `begin_trail` copies the trails of every trial inside; a layer's copy
  is the whole map;
- in an attempt in the order of the source, each step scans the queue
  against every such attempt;
- a barrier's choice compares every choice inside it at its place, and
  the tasks in the order of their places move a list at each task
  written: each a comparison of places, two runs by the language's order;
- a read of a hole follows every link with no compression, and a read
  of a fact filters every space that held it; `waits` is computed five
  to eight times for one wake;
- a memory hit walks every event of the record and of those inside it;
  a paused run is copied as its bytes.

Sampled on the library in the engine's order (`measure.py library
--seeds=`, about 7 s), the core's run is about 3.5 times today's
elaborator and kernel on the same blocks. Of the core: rule steps 68%;
the order of the source 5%; `waits` 6%, with the walk of a hole's links
4%. A memory hit is under 1%. In `traits/instance_errors.lus`, `asks`
runs to the bound of steps, 131,072, in 26 s for its three orders; its
time is the checker's rule steps.

#### F. The proofs

`../proof/rules/check.sh` builds to `Alike.v`; `Respect.v` stops at
`layer_of_alike`; seven step lemmas of the invariants are admitted; the
theorems that read C1 are to be proved again with `takes_tell`;
`Memory.v` is not reached by the check and holds neither rounds nor
posted actions. The search checks every change meanwhile.

#### Not the engine's

- **A type a later statement fixes** (`operators/orders_waiting.lus`,
  `later`; `p = function () -> Natural { y = pick(a = 2); y }` with
  `pick = function (T: Type = _, a: T) -> T`) is the checker's: its
  sequence asks each statement once the one before has answered, so the
  first waits for ever on what the second tells. Question Q12.
- **The table's item at a binder whose type is a type parameter** reads
  the slot's trait at the call's arguments and waits on its head
  (`binder_slot`); with entry 9 built, the measure shows no order in which
  it freezes another term.
- **A premise that asks for itself** (`traits/instance_errors.lus`,
  `asks`) is the core's: the chain of premises becomes questions, and
  the engine refuses one asked under itself. With choices taken while a
  body waits it reaches the
  bound.
- **The class of a sort at a hole** is the checker's: an open class in
  its values.
- **`Unread`**, which the trait instances of numbers reach once choices
  run while a body waits, is the core's.

#### What the searches need

| Search | Needs of the engine | Left |
|---|---|---|
| tokens (stage 1) | an item whose trial reads decisions with `Final`, and waits where a decider has not answered | none |
| a type's one value (2), decided holes (3) | an item whose trial runs a decider that waits on the holes it read, "not proved" at a barrier | none |
| the table (4) | an item that waits on the head of the slot | 9 |
| a fact in scope (5) | an item that waits on the arguments the call fixes | none |
| a hypothesis (6) | one candidate to a trial, in the language's order, tried again where a later proposition finds none | 11 |
| the default (7) | a trial that requires the default | none |
| deciders | "proved" once proved, "not proved" at a barrier | none |

#### The order to build them in

Three sessions, which never touch one semantic file at once:
1. **The barrier (A):** 5, 9, 10, 11, 12a, 16. Machine.v and
   the search first in each, then the Rust and the corpus.
2. **The unifier (B):** its pruning only of rigid arguments at once; its
   waiting once 9 has landed.
3. **The type holes (C):** from the start, beside A, in `luminus_rules`,
   `luminus_structures`, `luminus_rule`. It touches the checker and the
   core too, so it runs where no session writes forms, and after B's
   files are its own again.

Then E's other items and D, beside each other (`memory.rs` is D's).

Left out of "finished": F, since a form never meets a proof and the
search checks each change; D and E but the settled step, since none
stops a form or changes an answer and each is measured where it bites.

#### Questions of design

- **Q2 (entry 2). What takes a decision at the try's barrier?** (a) The
  four decisions of Instants, at the try alone; a group inside still
  keeps a trial whose body answered, keeps itself, gives its body's
  refusal and starts a round again where it is settled, since these read
  only its own work. (b) Everything a settled group does today, at the
  try. (a) keeps an attempt that tries alternatives in order, and a
  member's run in the order of the source, deciding themselves. **Pick
  (a).**
- **Q5 (entry 5). Where does a run stand?** At the place the language
  gives its value, under the name of the space it is posted in (entry 5).
  The least place of its posters is the same in every order too, but it
  is a function of every post ever made, which grows with each, and a run
  whose runs nest pays it again at every choice; a place from the value
  is given once. What the least poster kept and the value does not, a
  later node's work done in an earlier node's run, is the language's to
  give: each node's work in its own node's run.
- **Q10 (entry 10).** One equation for a pair, in the language's order,
  as Machine.v (entry 10).
- **Q11 (entry 11).** The opener says so, and the trial is kept only
  once no choice is left inside it (entry 11). It is said by the action
  whose function opens the trial (`Action::holds_to_end`), not at each
  `attempt_in`: a hypothesis tries all its candidates so, and the
  declaration beside its stage keeps one place for it. Every trial so
  would nest the rest of the definition under each default; a body that
  waits for the end would say nothing of why.
- **Q12 (the checker). How does a later statement fix a type an earlier
  one waits on?** (a) The sequence posts the check of each statement
  whose type is declared (written, or a hole) before it asks them in
  order; the asks find the answers in the memory, and entry 15 keeps
  each from running twice. (b) A verb that asks several questions beside
  each other and gives their answers in order: a fork in Machine.v. (a)
  adds nothing to the semantics. **Pick (a).**

### Stages

The engine chooses an item once its attempt has settled: the least
stage, then the earliest place. The stages are the language's, in its
order (`language/syntax.md`, What is left out):
1. tokens;
2. a type's one value;
3. decided holes;
4. the table of instances;
5. a fact in scope;
6. a hypothesis;
7. the default.

The elaborator today runs the table and the hypotheses before the
decided holes. The table
has one candidate for a slot (the orphan rule), so it is an item and not
a search: it waits on the head of the slot and requires the instance.

**What waits on which stage** (`explore/core-stages`, measured at
18963dd3 with a log of the stage of today's elaborator that answered
each unknown, joined to the definitions the core counts apart as a `_`
or a binder unification leaves open, where today stands; 310 and 361 of
them):
- decided holes, alone: 288 of the `_` and 74 of the binders; with
  others, 390 definitions in all. Of those, 278 need only a certificate
  (about 237 of arithmetic, at `Equal`, `Empty` or no head of a decider,
  and 41 of a judgment read off a type), 65 a written proof (`Equal` by
  the closure, `Full`, `Valid`, `Filled`), 27 a contradiction or cases;
- a hypothesis: 80, 46 of them alone;
- a type's one value: 17, 5 alone;
- tokens: 3;
- none: 193 binders and 2 `_` today's unification decides alone, which
  are the unifier's.

**Decided holes** (`luminus_elaboration`, `decided.rs`): the goals a
`decided` term proves, the arithmetic and the judgments read off a type,
first, by that count. A judgment has no certificate: the checker's walk
of the type, with the hypotheses as its facts, is its decision, and
says which facts it read; the elaborator keeps those.
- **Posted by the question that asks for the hole at a type**, not where
  the hole is made. A hole the source leaves out has a type hole that
  only its question tells: a binder no rule asks a question of (the type
  parameter of a constructor, taken from the type expected) has one
  nothing ever tells, and an item that waited on it made a group stuck
  that the program is not. A hole no question asks for at a type is no
  goal to decide.
- **It reads, and waits.** An item of the third stage: it reads the type
  with the checker's reader, which waits on each hole the type holds.
  The checker says whether it is a goal (`reads_a_goal`): a proposition
  first, since data is never searched and a record that holds itself
  read as one does not end.
- **The elaborator writes, the checker reads.** The goal is closed over
  the locals it reads, as a `decided` term holds it, and the checker
  reads that closed goal into the problem (`goal_read`) by the rule its
  check of the term runs. The elaborator searches that problem with
  `luminus_decide`, so a certificate is over the one reading, and cuts
  the hypotheses to those it names, again until each is named. Then the
  checker checks the term at the hole's type, which checks the
  certificate by lookups.
- **The closed goal is written as the site reads it.** A place a binding
  gives a value, or a branch's refinement decides, is written through
  and is no local. The locals are what the goal, the hypotheses and
  their types name, each after those its type names: a refinement gives
  the subject of a `match` the fields bound after it. The walks of
  `rename.rs` write it, reading each hole through once it is told
  (`Told::Waited`): a mention of a hole in a closed goal is asked where
  the hole does not stand, which the hole's question refuses.
- **The hole is told the term**, not required to equal it: a proof's
  value is a proof nothing opens (`Node::Proof`), which no walk writes
  back as a term. A hole decided otherwise as well meets the term as an
  equation, and two proofs of one proposition convert.
- **A proof is a hypothesis whatever its value**, as the language reads
  it by its type alone: a proof a binding gives (`rest: ones(w1, half(n))
  <= w1 = self(..)`) stays a binder, where any other place a binding
  gives a value is written through.
- **Not proved is read through the settled read.** Only a goal the
  search does not refute reads its hole's settled value. Where it leads
  to no value: past the budget, it is refused as stopped (`Wrong::Bound`);
  else it is counted apart, not refused with LUS3001. The language tries
  the closure of equalities, a contradiction and cases before it says a
  goal does not follow, and those are not written: a refusal now would
  be the verdict of a part of the rule. A settled read of a hole that has a value
  freezes it, and what propagates after the freeze may still tell it a
  value of its class, a fault of the run (`tests/meetings/used_once.lus`,
  `never_one`, when every hole the source leaves out read its own first):
  so no item reads a settled value it can do without.
- **A parameter a constructor's result leaves out is the parameter.**
  The rule of a constructor compares each parameter of its result with
  its variable (`luminus_checker`, `declarations.rs`, `shape`), so a
  parameter left out there is told it by unification, before any later
  stage: `Equivalent` (`library/prelude.lus`) leaves out `objective:
  Objective(T) = _` in `Self(Related, x, y)`. The rule tested each
  parameter where it should compare it: a test waits on a hole and never
  tells it, and the hole then took a `decided` term, which a judgment's
  parameter is not. The language's order of the stages stays.
- **A hypothesis whose type no walk writes is dropped**, not the goal:
  `first: Self(Related, x, y)` in a constructor of the block in work.

**A hypothesis** (`luminus_elaboration`, `hypothesis.rs`), the sixth
stage, posted beside a decided hole by the question that asks for a hole
the source leaves out at a type.
- **Its candidates** are each variable of the scope whose type is a
  proposition, then its fields at any depth, each a record or a tuple:
  the innermost variable first, the fields of one by the order of their
  paths. A record is a `type` of one constructor and no index, applied
  to its parameters: a projection reads its fields, where the fields of
  any other `type` need a `match`. Each record is met once on a path, so
  one that holds itself ends. Which fields it has is the checker's
  (`fielded`), as for the field step.
- **Each is a trial** that holds to the end of its frame
  (`holds_to_end`): the checker checks the candidate at the hole's type,
  which unifies the holes the type holds, and the hole is told it. A
  candidate that does not fit is given up at once, one taken where a
  later choice is left with no answer, and the next is tried.
- **What the checker checks** is the hypothesis written in, by the rule
  of a variable or a projection.
- **Not written yet**: that a binder left out is searched only where it
  is a proposition of its call (no key, nothing else in the signature
  mentions it); every proposition left out is a candidate's.

- **Found: the checker unfolds a `#[unfolds_only_when_closed]` call on
  open arguments**, which the kernel keeps shut (`luminus_kernel`,
  `evaluate.rs`, `only_when_closed`). Its reading then proves
  `twice(n) == n + n`, which the language says does not follow
  (`tests/arithmetic/unfolds_only_when_closed.lus`, `not_read`, LUS3001
  today, standing in the core). The rule belongs in the checker's
  evaluation.
- `luminus_decide` cuts a certificate by the checker's `reach`, the rule
  that checks it. It named it through `luminus_kernel`, which only
  re-exported it.

**Written proofs** (`explore/core-proofs`): the deciders of a decided
hole that write a proof term, not a certificate.
- **What waits on them**, measured at 706a39c3: 134 definitions are
  counted apart as a goal not decided, 85 of them standing today. A log
  of the decider of today's elaborator that proved each of their holes
  orders the 85: the arithmetic 28 (with views and ranges 16, fraction
  laws 11, equations of the closure 4, `depth` facts of function
  hypotheses 2, a rule with a condition 1, some among several); `Empty`
  or a contradiction 22, most of them the closure's; `Equal` by the
  closure 14; cases 14; a judgment read off a type 7; none logged 3.
- **The closure first** (`closure.rs`): it decides the `Equal` goals,
  most contradictions and the equations the arithmetic needs from it.
- **The proof is a term at the hole's scope**, checked by the checker's
  rules of a call, a projection, a function and a `match`, and not a
  certificate of steps checked by lookups: injectivity and disjointness
  are already the rows of `Equal` at constructors, so a checker of steps
  would state them a second time. The checker gains no rule.
- **A number is a leaf to the closure**, read through its holes alone and
  never to its weak head: the language reads a call of an operation of a
  number as one number to the closure, and the arithmetic reads numbers.
  Two are one leaf by identity or as one variable.
- **Any other leaf is one with a leaf before it** that converts at a type
  that converts, both at their weak heads, as the reading of the
  arithmetic compares its atoms. A head is its member, at any instance.
- **A value is written back as it was met**, not at its weak head: a
  variable a refinement decides is written as the variable, which the
  walks of `rename.rs` write where they refuse the constructor read
  under the branch's instance ("a mention under a mention that writes no
  site").
- **The hypotheses are walked once**, by the walk the hypothesis stage
  tries its candidates in (`hypothesis.rs`, `in_scope`).
- **A hypothesis of a `decided` term is a place of the scope or a proof
  another decision wrote** (`decided.rs`, `Hypothesis`): the closure's
  equations of numbers are given to the arithmetic so, each written with
  its proof and read at its type, and the term is applied to the proof.
  The checker reads the binder as any hypothesis. The same carries the
  facts today's elaborator adds (views, ranges, lengths): one way to give
  the arithmetic a fact, whoever finds it.
- **A congruence captures only what the call's fixed arguments name**: it
  is one `congruence` over `function (w: (A1, .., Ak)) { f(.., w.i, ..) }`,
  each compared argument a field of the tuple and each other argument the
  left call's, at the tuples of the two calls' compared arguments, along
  the tuple of a proof of each, which the row of `Equal` at a tuple type
  reads. A compared argument is read by no other binder, so the tuple
  type is of their types at the left call; a fixed one is read by a later
  binder (`natural(width, x)`), and as a field it would make the body
  ill-typed. The lambda of one argument that
  differs, which today's elaborator writes, captures the other arguments,
  and a capture of a value whose type is not objective is LUS4028
  (`language/syntax.md`, What no lambda captures): `tuples` in
  `tests/equality/decided.lus`, at `external Map: ghost Type`. Today's
  kernel takes that lambda; the checker refuses it.
- **What a value names is the checker's one reading of it**
  (`luminus_checker`, `World::named`, where a hole names what its solution
  names), a hole at its head read through first. Read as naming its whole
  scope, a field type written as a hole fixed every binder before it.
- **Found: `World::named` reads a solution that mentions another hole as
  naming that hole's scope**: the renaming of the mention counts as named
  (`closure_named` takes the term's free range). A field type whose hole
  is told the mention of the type hole of a node names every variable of
  that scope (`tests/equality/shared_with_arithmetic.lus`, `of_a_tuple`).
  The closure reads a hole at the head through before it asks.
- **Cases make a hole for each branch** (`cases.rs`, `Stands::Case`), a
  decided hole as what the source leaves out is: the check of the `match`
  asks each at the motive at its constructor, which posts its `Decide`.
  So a branch is decided by the one stage of decided holes, cases among
  it, waits on what it reads as any hole does, and the deciders are not
  run again by hand in each branch. The `match` and its holes are told in
  one trial; given up, the holes go with it. A field a split gives is
  split again only at another former, read off the chain of `Case`s.
- **The motive is the goal written with the variable as the scrutinee**,
  through the walks of `rename.rs` with the variable's place left out and
  its value the binder after the scope. A mention of the hole's type hole
  under another renaming is no node the hole questions read (a type hole
  of a hole left out has no node to place a sort at).
- **What is left of the 85** (31, at 9c88fa47): the default branch's
  exclusions (6, `forms/matches.rs` above); a value its own part
  (`Conflict::Cycle`, 3); a `match` stuck on a value that is no variable,
  taken over by a new one (3); the rules of computation in force
  (`rules.on`, 4); numbers split only after the bounds of each atom and a
  `type` with indices (4); a contradiction at a judgment (2); `depth`
  facts of a function hypothesis (2); `NoSize` (2); an argument whose
  type a later one reads (cast positions, 1); and 4 not read yet.
- **Found: a contradiction at a goal of a judgment costs where it is
  asked of every such goal.** Running the closure at a judgment's goal
  and the arithmetic at `Empty` decides `at_judgment` and
  `constructors_at_judgment`, but the closure then reads `IsChain(c)`'s
  values through a record that holds itself (`tests/elaboration/eta.lus`,
  `of_chain`, refused as stopped), and three goals of `library/bytes.lus`
  and `logical.lus` pass the bound of steps. The closure must not open a
  value of a record that reaches itself by its fields, as the row of
  `Equal` does not (`equality.rs`); and what each search costs at a goal
  it does not decide wants measuring before it is asked of every goal.
- **A constructor of no argument is a head**, not a leaf, so the closure
  reads `.Red` and `.Green` as disjoint.
- **Found: the checker's weak head of `power_of_two(64 + x)` does not end
  within the bound of steps** (`tests/arithmetic/shared_terms.lus`, `f`),
  where the reading of the arithmetic, which opens a step at a time and
  reads a value once, reads it at once. The closure no longer asks it.
- **What the block in work reads in a role is said by its names**
  (`luminus_checker`, `World::stated`, `Statings`; `luminus_elaboration`,
  `stated.rs`). Every reader of a role the block states (`Known::stating`:
  a fraction type and its laws, a view, the reader of the number of a
  fixed integer, `from_bits`, a word of `rep`, packing, the instance of a
  judgment at a former) asks `World::stated`: the block's own statement,
  else what the elaborator's names give (`Names::stated_member`), kept
  with the mention written. The block frozen states each mention read
  (`measure.rs`, `freeze`), so the checker of the frozen block reads what
  the block in work read. A role read is read by a question of the try,
  a pure function of the names, so the set read is the same in every
  order; it is read whole once every rule has ended
  (`Filled::entries_once_ended`), as a fact is read whole at the end.
    - What a view says (`views.rs`): where the arithmetic does not decide
    a goal, each atom that is the number of a value through the view the
    table holds at its type's former is stated in its range, and each
    equation, difference and negated difference in scope of two values
    of a type with a view of their numbers, each a lemma of the prelude
    over the view written with its proof (`Hypothesis::Given`), its type
    read off the lemma's at the values. A view's former is a `type` or a
    declared former applied (`FixedInteger` is declared).
  - The rules of computation in force are not stated yet (`rules.on`):
    `tests/computation/conditional.lus` and `lists.lus` wait on them.
  - `layout` is not stated yet: read, it refuses a binder with no layout
    (LUS6002) as `Copied`, asked at the block's end under no node, so the
    fault has no place (`tests/memory/no_layout.lus`). It waits on the
    faults placing such a refusal at the binder.
  - Found: `mark_two` (`tests/traits/judgments.lus`), now decided as a
    judgment read off a type with the instance stated, is then required
    to be the instance the table gives (stage 4), and the two values of
    `Objective(Mark(2))` part (Mismatch): the walk's term and the
    instance are two values of a judgment, which no proof irrelevance
    makes one.
- **Found: the core's default branch states no exclusion.** The
  decision tree writes the default branch with no hypothesis
  (`forms/matches.rs`, `written_up`), where the language gives it, for
  each constructor with a branch of its own, `function (fields,
  Equal(e, .C(fields))) -> Empty`, which the checker checks
  (`taking_apart.rs`, `default_branch`). The closure reads such a
  hypothesis; the 6 programs of `tests/equality/default_branch.lus` wait
  on the tree stating it.

### Moves

A move is a statement the token search writes in front of the statement
that asked: the certificate of what it found. It is one of:
- a call of a tracked function: `split_part`, `join_part`, `thaw`,
  `freeze`, `forget`;
- a cut or a mend (`Form::Cut`, `Form::Mend`);
- a cast along a decided proof;
- a take-apart.

The elaborator writes, in front of each statement of a sequence, a hole
for its moves: a list of statements. The token search is the rule that
decides it. Its rule reads the tokens live before the statement, a
question over the statements before it, their moves included, which
waits on their holes. So moves are written in the text's order. A
`freeze` after a `thaw` goes in front of the next statement, or of the
block's end, as `refrozen_in_front` does today. The search reads a
request's address and every decision with `Final`. Where a decider has
not answered yet, it waits: today it goes on as where nothing is proved.

So no channel is added: a move is part of a term written with holes.

### What attempts did not undo

| Today | In the engine |
|---|---|
| `held`: the member a trait field calls at a former | a question; its answer reads the table of instances, so an instance added drops it |
| `premises`: the chain of instances, for LUS2001 | each premise a question; one asked under itself refuses, as any question that assumes nothing of itself does |
| `conditions_asked`: a condition asked again under itself is not taken up | the same case; with "no fact" as what it assumes, a round gives the least answer |
| `cycles`: the calls between definitions, and whether a cycle is whole | facts that only grow, read whole once the block's try settles |
| the budget of a search (`splits`, `operations`) | the engine's bound on a run: at the bound the run stops, and no rule sees it |
| `names_read`, `roles_read`, `reads` | the engine's record of what an answer read |
| `locals`, `binders` | nothing: a variable is its level |

Two places read the budget as an answer today, and go:
- `conditional.rs:263`: with no budget left, the rules end as refuted;
- `pieces.rs:512`: `Stopped` becomes an error of the program.

### Order

| Decision today | It reads | In the engine |
|---|---|---|
| the order steps wake in | a stack of the run | no decision reads it |
| the order unknowns were made in, for the stages and for blame | a counter | a hole is named by its place; items go by stage, then place |
| unknown against unknown | the left side first | the one made deeper is solved, and of two made in one group the later named |
| hypotheses | innermost first, the language's order | kept; ties between the fields of one binder go by the path of fields from the binder, where today four gatherers break them four ways |
| the definition's last try | the order of the steps | the places of the comparisons |
| the budget shared by a goal's search | how much earlier probes spent | a bound on one run |
| iterating a `Map` or `Set` | insertion order, which is a run order where several rules insert | no decision iterates one |

### When the stages run

Every decision of a later stage is made at the end of the definition:
once nothing else in it can move, by stage, then by place. That covers:
- a hypothesis for a type that holds a hole;
- a token request that waits;
- the table of instances;
- the defaults.

Until now `language/` put the first two and the defaults at the end of
their statement, and the literals, the table and the last unification at
the end of the definition. It now says the end of the definition for all
(`syntax.md`, What is left out and Defaults; `tokens.md`).
- **One time for every decision, in place of two.** The language already
  decided literals and its last unification at the end of the definition.
- **Fewer parts in the engine.** Ending each statement in order would
  need the statements of a definition to reach their stages one at a
  time. It would also need a kind of group that settles while the next
  statement can still tell its holes, which is an engine part for one
  rule. The attempt of the definition settling serves as it is.
- **It is what other compilers do.** Lean applies default instances only
  once every other pending problem is stuck, when it ends the
  elaboration of a term (`synthesizeSyntheticMVars`). Rust applies its
  fallback of integer types at the end of checking a body (recalled, not
  read again).
- **What it changes.** A later statement may fix a binder before its
  default does. A program where a later statement contradicted the
  default is now accepted, with the later statement's value.
- **What it keeps.** The signature of a function written with its body,
  and the written type of a binding, end before the body or the value,
  as a definition does, so what others read is fixed by itself.

### Faults

A fault names a place of the source, with the data its message names.
The elaborator keeps, beside each hole, the node it stands for, and a
conflict on a hole is reported at that node. Each member is asked in an
attempt of its own, so one fault does not hide the faults of the members
after it.

What a definition reports is read off the final state of a run, as what
it accepts is: a conflict is a state the run reaches, not a step it
takes first. (Built after the elaborator's forms; today the engine still
runs a definition that fails again in the order of the source, `pick`
taking the step of the earliest place, and reports the first conflict.)
- **Why.** The spec gives the same bytes for the same source, and no
  answer depends on how a check runs (`tests/CLAUDE.md`). Two tells that
  conflict reach the conflict in every order; which of the two came
  second follows the order. So a fault named by the step that met it
  follows the order, and one named by the tells that conflict does not.
- **How.** A run that fails runs again in an explanation: the same rules
  over values annotated by their sources, where a class keeps every
  value told to it with the tells it rests on and picks no winner, and
  what a rule derives from a value rests on that value's sources. The
  annotated state only grows, so it is the same in every order. The
  definition's one error is its least conflict, the one whose sources
  stand first in the source, written with every place that took part
  ("`x` is `Natural` because of this, and `Bool` because of that"); what
  rests on a conflict is that conflict's, not an error of its own. Only
  a definition that fails pays for the explanation. `language/errors.md`
  (What a run reports) changes with it: the error is the conflict whose
  sources come first, where today it is the first conflict a run in the
  order of the source meets.
- **Sources.** GHC keeps the origin of every constraint and reports the
  insoluble ones sorted by place ("arising from a use of"). Helium
  (Heeren, *Top Quality Type Error Messages*, 2005) blames from the
  type graph of every constraint in a conflict. Swift solves again in a
  mode of diagnostics where the solve fails. Provenance semirings (Green,
  Karvounarakis, Tannen, PODS 2007) and de Kleer's ATMS (1986) are the
  annotated state: a derivation carries the set of assumptions it rests
  on, and a conflict is a least such set.

## The measure

`Kernel::admit`, under a switch of the tests, admits each block by both
and writes what each said: accepted, or the first fault's code and
place. A block the checker cannot read yet (a form with no rule) is
counted apart. The report is per block, and a difference names the
member. The suite's programs and the oracle's mutants are the blocks.

The elaborator is measured the same way against the elaborator of
today: for each definition, the code and place of its fault, or that it
stands, and the block it writes admitted by the checker. The elaborator
of today is read for what it found, and copied in nothing: where the two
differ, the language decides. A difference is a defect of the new one,
or of the old one, whose test then changes, and each is listed per
program with the rule that decides it. The language can be wrong too:
where a rule of it is, it changes first, by the criteria of `README.md`,
with the argument written here, as for when the stages run.

### The count over a typing

**The cause.** Where a part stands is read off its binder's type: a
binder held `ghost` by the class of its type makes the argument erased.
In the core that type may be told only by the part's own typing (`made`:
`T` is the type of the tuple given for it). So a question of typing that
carries where its term stands has its rule say where a part stands before
it asks the part, and wait on what only the part tells: the call rule met
it three times. And a count run where the term is read places its fault
at a term the core shares between nodes (Faults).

**What others do.**
- Quantitative type theory (Atkey, *Syntax and Semantics of Quantitative
  Type Theory*, LICS 2018, <https://doi.org/10.1145/3209108.3209189>;
  McBride, *I Got Plenty o' Nuttin'*, 2016,
  <https://doi.org/10.1007/978-3-319-30936-1_12>): the
  judgement is indexed by a usage σ in {0, 1}; at 0 it is the typing, with
  no resource read, and a term typed at 1 is typed at 0 with its context
  scaled by 0. Taken: the typing is the judgement that reads no usage, and
  holds of every term the count reads; usage is a second judgement over a
  typing that already holds. Not taken: QTT's usages are written on
  binders, so σ is known before the term is typed; here a binder's hold is
  read off the class of its type, which is why the count must come after.
- Idris 2 (`Core/LinearCheck.idr`,
  <https://github.com/idris-lang/Idris2/blob/main/src/Core/LinearCheck.idr>):
  the elaborator passes a multiplicity down as it checks, and once holes
  are solved, `linearCheck` walks the checked term again to count each
  linear binder's uses, expanding a solved hole into its solution and
  counting nothing inside one not solved; each fault names the location
  of its own variable or binder. Taken: the count is a walk after the
  typing, through holes as they are solved, and a fault is placed where
  the walk reads it. Not taken: the second walk re-reads the term from
  scratch, a second implementation of each form.
- The kernel of today (`rules/count.rs`, `replay.rs`): the rules of typing
  do not count; each writes what it knows as an event, and the log is
  replayed when the member is whole, since a class may wait on an unknown
  until then. Taken: the rules keep one vocabulary of what they place and
  tell, and the count is a replay of it, so no form has a second
  implementation.

**The shape.** The typing of a term (`Check`, `Infer`) reads no standing:
its answer is the type, what it reaches (`termination`), what it runs
(`actions`), the variables it mentions outside a type (`Mentions`), each
read where a part stands by the rule (`Stands`), and the log of what the
rule placed and told (`answers.rs`, `Log`), each part by the question
that typed it and its answer. The count (`Count`) is a question of a
typing, its answer and a standing, `Runs` or `Tracked`; at `Erased` it is
nothing and is not replayed. It replays the log with the analysis of uses
(`uses.rs`): the standing of each part is read off the rule's and where
the part stands (`part_standing`), and the part's count is asked there.
What the rules read of the standing is the replay's: how a binder holds
(`closing`), what a binder chosen at compile time may not hold, what ends
a path, the keys and the arguments the checker computes, a call that is no
term in a tracked function (`Step::NoTerm`), and a `_` held where code
runs, which is the core's count of a hole (`luminus_elaboration`,
`holes.rs`, `count_hole`). A member types its body, then reads where it
stands through the hole it was written as, then asks its count; the
block's end counts each body it types. The count of a hole the core wrote
is asked through the hole, so a fault it finds is placed at the hole's
node, the innermost first.
- **Mentions are the typing's.** What a term mentions changes with no
  standing, so it is an analysis of the typing, and a function written
  inside another is judged objective (LUS4028) where it is typed. Then
  nothing at `Erased` reads a count, and parts erased are never counted.
- **The log is interned, each event and placement by its shape.** A
  value that holds a `Kept` array has no equality and cannot be an
  answer, so a rule's log is frozen where it answers. A step is then 28
  bytes, where an event inline made it 72 and the library's peak went from
  235 to 289 MB.
- **A count names the typing's answer.** Whoever asks a count holds the
  answer of the typing it counts, so the count does not ask the typing
  again: asking it again cost 8.5% of the engine's steps.
- **A function's binders are told after its body is placed**, so they
  are held where the body stands.
- **A branch on a subject the checker does not compute marks its context
  wherever it stands**: only a key's argument computed where code runs
  reads the mark (`decided_since`).
- `properties/canonical.rs` reads the standing of a property's question
  (`properties::Standing`), no standing of a term, and holds no part of
  this.

**Cost.** Typing: once for each term, context and type asked. Count: once
for each typing and standing where something is counted, O(the steps of
its log) beside what `uses.rs` states, each part's count asked once by the
engine. Space: a log of O(the parts placed and the events told) for each
typing, interned, beside the uses node of each count.

**Pieces, each landed whole.**
1. The log and its replay inside the question as it is: each answer's
   uses are the replay of its own log at its own standing. Nothing any
   test or the measure sees changes.
   Done (7015e8f7): `Parts` keeps the log (`answers.rs`, `Step`), and
   `answer` replays it, a loop whose waiting logs stand in the run's
   region; the measure is unchanged, instructions 1.000.
2. The standing leaves the typing: the count is its own question, and the
   call asks its arguments with no standing. Done (0a6d226b, 09a6b7cc): the
   rows and the differences between orders
   as they were, instructions 0.996 of the base and every peak at or
   below it (the library's 233 MB, the base's 270).
3. Where a body stands read through its hole once it is typed, and what a
   definition's declared type bears out asked of one whose body is not
   written yet (`stated.rs`). Done (92049e35): `made` and `shows` stand, `passes`
   and `unified` are refused, `missing` and `asked` are measured, no
   difference between orders. What is left of them is the elaborator's:
   - `unified` (`tests/elaboration/call_errors.lus`): the core writes
     `a = _` as the binder asked for at the call and refuses a binder
     that runs left out (LUS2008) at the call. The language says `_` in
     the place of a binder that runs is LUS2021 at the `_`, with the value
     unification finds (`language/syntax.md`, "`_` at a call").
   - `passes` is refused at the node of the signature the core infers,
     the whole definition, where today places LUS4024 at its body.
   - The two `runs` (`numbers_errors.lus`, `propositions_errors.lus`): a
     literal's default is posted by the question of its hole, which reads
     no standing now; the language's rule of where a literal nothing types
     is a `Natural` is the elaborator's to write where the literal's hole
     is counted.
   - `in_binding` (`tests/tokens/meetings.lus`), counted apart before,
     is now refused by the count: the core writes no meeting at the end of
     a block, through which today's token leaves it.
4. The core's faults placed at their nodes, through the count of a hole.
   Done (bea90a28): a site of the count is a term or a node
   (`uses.rs`, `Site`), and the count of a hole places the sites of the
   term written there at its node (`placed_uses`), so a fault found where
   a scope closes names the node of the use: twelve definitions of
   `usage/` refused where today refuses them, none moved worse. Left:
   - A fault at a binder (a path never used, LUS4001) is placed at the
     node of the rule that binds it; today places it where its rule says
     (the result's type of a function, the name of a binding), which the
     core's binders do not name.
   - A fault of the typing about a mention (LUS4028) names the variable's
     term, placed at the function's node: the typing of a hole answers
     the typing of the term written there, so no hole places a mention.
5. `fielded`: a constructor of no binder builds a record of no field
   (`constructor_binders`), where `fielded` refused it as malformed; the
   rule of a statement that opens a value reads that in place of a case of
   its own, and the hypotheses in scope count a record's fields through
   `fielded`. No row moved, no difference between orders.

### What today refuses and the core stands on

Each is a rule of the language, written once where its information is.
The checker holds a rule of a term or of a block; the elaborator holds a
rule of names, of modules, of attributes the block does not keep, and of
the run.

- **Written in the checker.** A definition `#[unfolds_only_when_closed]`
  (`computation.rs`, `held_shut`; `convert.rs`, `held_step`). The count of
  uses (`uses.rs`): a path that flows out of two parts of one rule is
  placed twice; a default branch does not take the scrutinee apart; a path
  held `ghost` that flows out of its scope is refused where a value must
  exist; a statement's binder ends a path only where the path reached it;
  a value in the program whose type keeps no tag has nothing to look at
  (rule 5). A call in a tracked function of an action that runs
  (`actions.rs`). A mark read again at each instance of its type
  (`functions.rs`, `Fit::Instance`).
- **The checker's, not written yet.**
  - LUS2051, that a rule of computation ends and joins. The search is of
    a status for each member, over the order of the definitions of the
    program and the rules in scope, which no block holds; so the
    elaborator searches and states the statuses, and the checker checks
    the order with them, the critical pairs and the join with the
    definitions, by lookups and conversion (`luminus_kernel`,
    `writer/rule_stands.rs`, is what to read).
  - LUS6010 and LUS6013: the checker computes no C type. The walk that
    lays a type out reads it to C as it goes (`luminus_kernel`,
    `memory/crossing.rs`, `Words::crossing`); the checker's layout walk
    would do the same, and the declaration of an `external` refuse what
    does not cross. That two declarations of one symbol agree (LUS6006)
    stays the run's.
  - LUS4025, a field of a `type` that mentions a former of its thread,
    is written on `explore/checker-masks` (312a5f75): at the block's end
    beside positivity, `Holds(OfItsThread)`, in which a type variable
    mentions nothing. It agrees with the kernel on today's blocks, and
    waits on the core: a former's instance of `NoMask` is read from what
    the block states it read, which the core's block does not state (the
    elaborator's, below), so `Pass` of `tests/judgments/no_mask.lus` would
    be refused.
  - What the core's attempt never asks where code runs: every function
    body is checked there where nothing runs (`body_asked` reads the body
    as written, a hole, until the call rule says its arguments' fit first,
    above). So `passes` (LUS4024), whose block the checker refuses, and
    `unified` (LUS2021, a `_` held where code runs,
    `tests/elaboration/call_errors.lus`) stand. The two `runs` of
    `numbers_errors.lus` (LUS2002) are the elaborator's: where nothing
    runs a literal nothing types is a `Natural`, and in code that runs it
    is LUS2002 (`language/values.md`, Literals), so the default must be
    posted by the question of the number's hole, which knows where it
    stands, not by its form (`forms/roles.rs`, `number`); and that
    question is asked only where nothing runs, by the same cause.
  - `left` and `twice` (`tests/usage/path_errors.lus`,
    `tests/matching/unreached.lus`): the core writes a sequence where
    today writes the projection and the call; the checker admits the
    core's block, not yet read why.
- **The elaborator's.**
  - The block states nothing it reads (above, Found: the block in work
    states nothing it reads): no `layout`, so a binder with no layout is
    never asked (LUS6002, `tests/memory/no_layout.lus`). The checker's
    rule holds where the block states it.
  - A role: the frame states no name the rules know (`state_known`), so
    the checker's `StatedKnown` reads no shape; a role no `Known` reads is
    checked against its text by today's elaborator alone (`roles.rs`,
    `fits_expected`), the elaborator's to keep. A role written twice, or
    one that is no role, is a fault of names (LUS1007, LUS1004).
  - An instance written on an `external`, twice for one slot, or
    narrower than its former: the table of instances is the elaborator's.
  - `inline` and `rarely_called` on a function that does not run: the
    block keeps neither attribute, so the core judges them once the kind
    is found.
  - A name defined twice, or bound twice by one pattern (LUS1007); a
    value that holds tokens opened outside its module (LUS4022): the
    checker knows no module.
  - `main` (LUS2041, LUS6005): which member is `main` is the run's.
  - A lambda that leaves out a binder that runs (LUS2008, `not_listed`):
    the core's lambda writes a binder for each it leaves out
    (`forms/functions.rs`). A field and a parameter of one name (LUS2037)
    and a type that differs from its forward declaration (`b` of
    `tests/elaboration/forward_typed.lus`) are of the frame.
  - The warnings LUS2053 and LUS2057: the core reports none yet.

### The names

What a name and a path stand for reads the syntax, the names the
blocks before give and the modules of the run, each complete before
the run (`language/syntax.md`, Definitions, Modules and visibility). No
term and no hole is read, so it is resolved over the syntax, before the
run or where a form reads the name, never in a rule that waits.

**The causes**, at `one-store` 9c88fa47, the 279 definitions counted
apart as one of the four forms of names, sorted by what stops each:

- **A statement that binds a name to what a path ends in** (136): a
  pattern on a module at the top level, `(Pointer, Access) = std.memory;`,
  all 136 of "names from a module". It defines nothing: each name is
  the field, a member, a module or a definition that failed. Today
  makes no member of it (`definition.rs`, `module_pattern`); the core's
  frame laid one, and its signature had nothing to read. So is a
  definition whose value is nothing but a path that ends in a module, or
  in a member of another module (`shapes = app.shapes;`, `app = shapes;`),
  which the core read as a value.
- **A forward declaration** (77, and the definitions of their cycles
  that stop on it as `Recursion`, `RestsOn`, `Undeclared` or a lambda
  with no type expected): a declaration and its definition are one
  member (`language/theory.md`, Blocks), and the frame laid two.
- **A path** (45): a name at the head of an operand that is a root
  (`std.memory.Pointer`, `app.shapes.zero`; 29 of "a name nothing
  binds") or that stands for a module (`shapes.Point`, `box.x`; the 16
  of "a module"), its fields the steps of the path to what it ends in.
  Today resolves the path where it is written (`resolve.rs`, `path`),
  and the kernel is shown a mention of the member. Of these, today
  refuses 11: a module where a value is asked (LUS1010), a name not
  `public` (LUS1005), a field the module has not (LUS2011).
- **A name no scope binds** (10): LUS1004, which the core counted apart
  in place of refusing. The label of a `type` read in its parameters
  (`labels.lus`, `Wrong`) is one.
- **The label of a `type`** (2): `type N { Zero, Successor(predecessor:
  N) }` binds `N` in its constructors.
- **`decide(P)`** (9, `operators/decide.lus`): a form of the language
  written as a call (`language/values.md`, Deciding a proposition), no
  name; it is the form chosen by the role of the head of a type
  (mechanism 2), counted apart by its name.

**The core's rules of names** (`luminus_elaboration`):
- `paths.rs`: what a name the block does not bind stands for (a name of
  the file before its statement, a root, a name bare in the file), a
  path through roots and modules to what it ends in (LUS1005, LUS1010,
  LUS2011), and what a statement that makes no member binds (a pattern
  on a module, LUS0005, LUS1007; a definition whose value is a path to a
  module or to a member of another module). It reads the syntax and the
  names alone, so it runs before the run, not in a rule that waits.
- `frame.rs`: a statement that binds to a path lays no member, and the
  frame keeps what it binds; a forward declaration and its definition
  are one member, laid at the declaration, its statement the definition
  (`Laid::declared`); a statement that gives a name the block gave
  before is marked.
- `block.rs`: a member declared ahead has the declaration's type as its
  signature, and what its definition writes of its type again (a
  definition's declared type, a `type`'s parameters) converts with it, a
  `Mismatch` at that node (LUS2001). What `Declare` says of it is said at
  its definition's value, as today checks the class of a declared value
  there. A declaration with no definition is LUS1006 at its name; a name
  given again, by the file before or the block, LUS1007 at its name.
- `forms/mentions.rs`, `forms/calls.rs`: a name is a variable, then the
  label of the definition's function, then the label of a `type` in its
  constructors, then a member of the block, then the file
  (`paths.rs`); a module or a root alone is LUS1010, a name nothing
  binds LUS1004. An operand whose primary is a root or a module and whose
  postfixes start with fields is a path, and its term is a mention of
  the member it ends in.
- The measure compares what a statement that makes no member binds with
  today's names (`Export`): the same names, as `public`, standing for the
  same member, module or failure.

**What is left of the names**: a module or a field of one bound by a
statement inside a body (`modules/paths`, `inside`), which is no local
and is kept beside the scope; a mention of a name whose definition
failed in another module (`failed_reached`, `roles`): today checks
nothing that mentions it and says no error of its own, which the
measure reads as standing, and the core has no fault that is no error
of its own but `RestsOn` of a member of its block.

**What the core rests on of `luminus_elaborator`.** When it is deleted
(8.5), these move to a crate that survives, as they are, since they read
the syntax and the modules and no term:
- `names.rs`: `Names` (the names of a file the blocks before give:
  `named_before`, `bare`, `module_name`; the roles, `role_played`,
  `played`, `stated_member`; the constructors another module may write,
  `may_write`; the table of instances, `instance_at`), `Program` (the
  roots and paths, `is_root`, `reached`, `module`; the module of a
  block, `home`; `member_written` for the measure), `Module` (`field`,
  `name`), `Stands`, `Export` and `Gives`, `Failure`, `Found`,
  `Reached`, `Header`, `Below`.
- `roles.rs`: `Role`, `Roles`, and the reading of the roles' declarations
  from the syntax; `operators.rs`, `of_an_operation`.
- `blocks.rs`: the statements of a file grouped into blocks, and the
  paths a file writes from a root (`blocks`, `written`, `exported`,
  `reaches`), which the run reads before any file is checked.

Three things in them hold the kernel's types and are written again, not
moved: the rules of computation in force (`Names::rules`, `Stood`, read
by LUS2051, which the checker does not write yet), the C type of an
`external` (`ExternalSymbol::prototype`), and the parts of members of
other blocks read (`ReadOf::part`). And `Names::add` takes today's
`Elaborated`: at the switch the core gives what a block gives the file,
its names (the frame's members by their statements and what each
statement that makes no member binds), the constructors of its `type`s,
its roles and its instances.

### What unification leaves open

A binder left out or a `_` that no step of the core tells is counted
apart as "a binder left out that unification leaves open" or "a `_`
that unification leaves open". At `one-store` 9c88fa47 these were 322
and 110 definitions, 370 of them standing today. Each was sorted by
what solves the hole today (a log of the phase that solved each unknown
in today's elaborator) and by what the core's pairs did with it (a log
of each `Unify` step). The causes, the largest first, each with the
definitions standing today that it took out of the two rows:

1. **Two calls of an `external` former waited on their holes** (123:
   92 at the pair itself, `FixedInteger`, `Float`, `Pointer`, `At`, the
   rest behind it). `Fixed(?s)`
   against `Fixed(s)` went to the shortcut that compares two calls of
   one definition as written, which tests where a side mentions a hole
   and waits until the hole is told; nothing else told `?s`. A declared
   former is injective (`language/theory.md`, Declared formers), and the
   comparison of heads takes two calls apart by their arguments, giving
   each pair met at a hole to `Unify`. The shortcut is now taken only for
   a call that would open, of a `Definition` (`convert.rs`,
   `written_same`).
2. **A comparison that waited on a hole in one part held the others**
   (23). `Pair(plus(?n, 1), .Successor(?n))`
   against `Pair(plus(m, 1), .Successor(m))`: the first arguments are two
   calls of one definition, whose test waits until `?n` is told, and the
   second, which tells it, was never compared. Today's conversion goes on
   with the other parts, as Agda postpones each blocked argument apart.
   A comparison that requires now gives a pair that mentions a hole to
   `Unify` whole, but the pair the rule for `Unify` compares in its own
   task (`convert.rs`, `same`, `Comparing::own`): that rule takes it
   apart one layer, and each part that mentions a hole is a `Unify` of
   its own, which waits alone. With it, two numbers of one `Natural` more
   than a value are taken apart as the constructors they stand for
   (`successors_peeled`): `1 + ?n` against `1 + m` is `?n` against `m`,
   where the linear reading waited on `?n`.
3. **A comparison read the type of its second operand too** (25).
   `take(count, xs) == replicate(count, .Uninitialized)`: the form read
   the type of each operand to say that two numbers of two systems meet
   by a view, and the type of `replicate(…)` is found only once its
   arguments are checked, of which `.Uninitialized` takes its type from
   the binder `T` the call's result type fixes against the first
   operand's: a cycle. The second operand's type is now read only where
   the first is a number (`forms/operators.rs`, `comparison`); elsewhere
   the call the comparison writes checks it against the first's.
4. **An operand with no type of its own waited on its own check** (18,
   17 of them `0 < n` at a fixed integer, whose keys were left
   open). `0`, checked against the binder `a: FixedInteger(sign, width)`
   of the comparison's call, waits until the keys are told, and the call
   checks its arguments in order, so `n`, which tells them, was never
   checked. The language gives such an operand the type of the other
   (`language/values.md`, Operators): its type hole is now required to
   be that type as soon as it is found (`forms/operators.rs`,
   `typed_as`), in the comparison and in arithmetic alike.
5. **A hole whose scope holds a binding's value** (15 stand, and 22
   refused as stuck before now get as far as a form not written). A pair
   solves `?h` with a value that mentions `?m`, and `?m`'s scope holds, at
   the place of a binding `x = e;` or `p: P = _;`, that binding's value,
   which is no variable: `?m`'s mention could not be written, and the
   pair waited on `?m` for good. `?h`'s scope binds the same binding at
   that place, which its inversion leaves out; the mention now keeps the
   place where the scope as it is held holds the same value there
   (`rename.rs`, `scope_kept`, `Inversion::bound`), as Lean's
   `checkAssignment` reads a let-variable. In four lines: `same: k == k =
   _; congruence(function (n) { plus(m, n) }, same)` stuck, and stood
   with no binding. A definition that stood before takes 0.8% fewer
   steps; the library's 9.2% more instructions are the definitions that
   go further, and its heap fell from 194 to 117 MB. No difference
   between orders.

At edc234c8 the two rows held 120 and 109 definitions, 181 of them
standing today, of which the fifth cause took out 42. What is left, by
the same two logs, the largest first:

- **The decisions of a decided hole other than arithmetic** (74). Today
  proves the hole with a decider of its goal's head (decided equality
  23, `Valid` 9, `Full` 9, `Filled` 4, `Plain` 4, `Objective` 1), the
  rules the library states of a head (5), cases (5), a disjunction (4),
  one constructor (4), arithmetic under those (5) or a contradiction (1).
  The core's `Decide` reads only goals of decided arithmetic and leaves
  the rest to no stage, so these show here and not as "a goal not
  decided where the other decisions are not written".
- **A hole the core makes where today makes none** (21): a some-type
  (`Vector(Single)`, 9), `_` in a signature or in the result written for
  a binding (8), and the type of a constructor whose parameters a
  later operand fixes (4). Each is a form, read as a call that leaves
  binders out.
- **A pair met by `fits` waits on a hole at a covariant head** (16).
  `?T` fits `function (x: ?A) -> ?B` waits until `?B` is told, since its
  most general solution follows what `?B` is (`rename.rs`,
  `widened_at`). Where `?T` is the type of a lambda, the lambda waits on
  `?T` and `?B` on the lambda's body. The most general solution that
  waits on nothing is a new hole for the result, required to fit `?B`.
- **A default required in a trial** (8, `order_of_natural` and the like):
  the default is a closure the renamer does not write (a mention under
  an instance, a `match` whose scrutinee leaves other equations), and
  the trial that requires it is given up with nothing said, so the
  binder shows as left open.
- **A stage after unification** (10): a hypothesis in scope (3), the
  table of instances for a `_` (3), a type of one value (2), the
  propositions that hold a hole (1), an inversion of a `match` (1).
- **Two calls of one definition taken apart at last** (7 that today
  solves there, and 17 more whose own pair is two such calls, among 26
  where the rule for `Unify` waits inside its own comparison): the
  language's last step for two stuck calls with erased holes
  (`language/syntax.md`, Unification), not written. Written as an action
  of the last stage that takes the pair apart by its arguments in a
  trial, posted where the rule meets two calls of one member that mention
  a hole, it moves 10 more definitions to the same and 3 to the bound,
  but every such pair posts one, most of them already one by then: the
  definitions that stood take 4.5% more steps, and the library 16% more
  instructions. It wants to run only where the pair's own test still
  waits at the last stage, which is a read of absence at a barrier, as
  the trial of what a branch taught makes, or a piece of the engine that
  waits on holes and, at the last stage, does something else instead.
- **The rule for `Unify` waits inside its own comparison, on calls of two
  definitions** (9): each stuck on holes of arithmetic, in the rationals
  and the memory model.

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
8. The elaborator on the checker (above). The checker is at parity with
   the kernel on the suite and on the oracle's mutants. Then, in this
   order:
   1. **The engine's holes.** Holes as bindings, with the language's
      `equate` (`explore/engine-holes`). After that, since both touch
      the path of a requirement: a requirement of a computation
      (above), and `Question::REQUIRED`, so a restriction cannot be
      asked.
   2. **Holes in the checker's values.** This adds:
      - `Head::Hole`;
      - `Form::Unknown` evaluated, with a head read through `Final`;
      - conversion that requires `Unify` where it meets a hole;
      - the mode `Holes::Wait` for tests;
      - quote, with holes read through;
      - the store of terms that grows, read with `Unknown = Cell`.

      No hole is made yet, so every net stays as it is. Tests of the
      checker on terms whose holes the test fills cover the rest.
   3. **The elaborator's core**, in a crate of its own,
      `luminus_elaboration`, beside the elaborator of today:
      - a rule for each kind of node, which reads the node against the
        type asked, writes its term and requires the hole to be it;
      - the rule for `Unify`;
      - the node of each hole, kept beside it, for faults;
      - a definition that fails run again in the order of the source.

      It runs beside the elaborator of today under a switch of the
      tests, as the checker ran beside the kernel. What the core needs
      first, found building step 2:
      - a question names the source of its term, so the checker's
        questions can be asked of a written term (`Asked` holds a
        `Term` with no source today);
      - a writer of the store that grows refuses a node past the bound
        of its binders, as `TermBuilder` does, where today it panics;
      - `rename`: a solution written into the store that grows;
      - `holds_a_hole` sees the holes a written term mentions
        (`World::mentions_hole`), so no fact of a block holds one;
      - the handle of a written term has no order, by type, since its
        number follows the order of the writes (`Term` derives `Ord`
        today);
      - the kind of a function type may wait on a hole;
      - whether a value mentions a hole is a bit of the value, set where
        it is kept from the bits of its parts and read in O(1). Today
        `World::mentions_hole` walks the whole value at each comparison
        of two calls as written. The merge of step 2 costs the checker
        13.3G (226.1G to 239.4G) on programs that make no hole; this walk
        is the part of it that is plainly wrong, not measured apart.

      Then the core is set on questions and actions (above), in three
      parts:
      1. **The engine** (`luminus_rule`, `luminus_rules`,
         `luminus_machine`, Machine.v and the search): `Action`, `post`,
         `.perform`; `.answer` for `.rule`; `#[waits]` alone, every listed
         function run as a run; `Acting`; `hole` with its description and
         `description`; `any_filled`; `Equation` an action; the memory
         keeps every question with the actions it posted; the log names
         actions; `Union`; `require_that` and `Question::stage` go.
      2. **The checker and the core**, on the first: `Unify` an action of
         `Conversion`; `Prune` part of performing it; the comparisons
         required as `Converts`; a rule posts what it knows before it
         waits (the call posts its result's fit before its arguments are
         checked); a hole's spine holds the variables bound with no
         value; `Elaborate(hole)` for each node; `ElaborateMember`; the
         tables of the core go. And the cause of `termination/fuel.lus`:
         with the core's holes the checker unfolds `spend` past a fuel
         that is not known, and its memory grows faster than its steps,
         where the kernel of today unfolds no such call. The rule the
         kernel has and the checker lacks is found and written once.
      3. **The measure**, beside the first: one script; each program run
         in two or three orders drawn, and the verdict, the fault and the
         terms compared; a bound of steps that refuses where the run had
         none; a program past a cap of memory reported stopped.
   4. **On that core, the rest of the elaborator.** Of the 53k lines of
      `luminus_elaborator`:
      - **8.4k go**: what the engine and the checker now do (waiting,
        unknowns, the stage driver, undo logs, the count of uses).
      - **Kept as they are, where they touch neither the kernel nor an
        unknown**: `luminus_decide` (a problem and a budget in, an
        answer out), the resolution of names over the syntax, the
        printing of terms. What turns out to lean on the kernel of
        today when it is used is written again too.
      - **18.9k searches and deciders are written again for the engine**:
        the deciders and the congruence closure (9.4k), the token search
        (3.8k), measures and termination (2.2k), meetings (1.1k), the
        table of instances (1k), the decision tree of rows. They are
        written against the kernel of today, synchronously, with
        unknowns of their own, and the reads of what is open now are in
        them. Each is read for what it found, its cases and its tests,
        and written as rules that wait, as the checker was written from
        the kernel.
      - **18.2k are translation, written again**, and smaller, since a
        rule writes one layer and computes no type. Of 41 forms of the
        syntax, 19 are core and 17 are sugar that needs the type
        expected; 5 are sugar with none. They share six mechanisms,
        each written once:
        1. the entries of a call over the callee's binders: a call, a
           constructor, a tuple, a lambda, a pattern;
        2. a form chosen by the role of the head of the type expected,
           read with `Final`: a number, a float, a string, a list, an
           array, `.Name`, a tuple, a lambda, an operator, a comparison,
           each a library member by role at that type;
        3. a path through memory: a field, a dereference, an index, a
           pointer;
        4. a function bound by a statement and called at each end: a
           `loop`, alternatives of a row, where paths meet;
        5. one decision tree for patterns: a `match`, a binding by
           pattern, a lambda's parameter, an `else`;
        6. the moves in front of a statement.

        Today each is spread over several modules: join points are
        written in three, and a form chosen by the type expected in
        five.
      - **Order by the measure.** The measure counts apart each
        definition stopped by a form no rule reads yet. The next
        mechanism is the one whose forms stop the most.
      - **Who does which.** What needs judgment (the mechanisms, the
        searches and deciders) goes to Opus sessions; what is mechanical
        once designed goes to Sonnet. Two run at a time, in files of
        their own.
   5. **The switch turned.** The new elaborator and the checker are the
      compiler. The tests the two decisions of the language change are
      brought to them (When the stages run, Faults). `luminus_kernel`
      and `luminus_elaborator` are deleted.
