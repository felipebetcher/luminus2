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
  rule `equate` on them (`../proof/Machine.v`, "the holes"). The order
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
- **What requiring costs.** Every caller of the conversion and of the
  class-fit question requires (`explore/required-in-place`). The engine
  runs a requirement in place, on the requirer's task, and moves it to a
  task of its own only where it cannot go on. A conflict keeps in the
  log what the question gave, so every fault of the oracle net is what it
  was. On the programs net the checker goes from 220.35G to 226.3G
  instructions (+2.7%), for about 1.28M requirements. Running in place
  took back little of the cost. What remains is that each comparison is
  a question of its own: interning it and its key, opening it, recording
  it in the memory and starting its frame cost about 4k instructions
  each.
- **A requirement of a computation** would take that back: the engine
  would run a body in place, as it runs a requirement now, with a
  refusal of it a conflict. The comparison would stay a call, with
  nothing interned or recorded, and still could not be caught. Not built.
- **Only unification tells a hole.** Every other rule says what it
  found of one by requiring `same`: the term the elaborator wrote for a
  node, an instance, a default, the moves of the token search. The
  structure test holds that `fill` is called by the rule for `Unify`
  alone.
- **A hole only one rule decides** (a token's request, the moves in front
  of a statement) says so where it is made, as a fact of the elaborator's
  told with it. `Unify` meeting one waits on it in place of solving it, as
  the elaborator's `Purpose::Token` and `Purpose::Late` unknowns are
  stuck today.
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

The fault a definition reports is the first its check meets when it
takes the definition's steps in the order of the source
(`language/errors.md`, What a run reports).
- **Why.** The spec gives one error per definition, and the same bytes
  for the same source. `tests/CLAUDE.md` says no answer depends on how a
  check runs, and the tunings test it. The first conflict the engine
  meets follows the order it runs in, and that order moves with any
  change to how it schedules. The engine already breaks every tie by
  place: items, stuck groups, refuted scripts.
- **How.** The engine runs a definition in any order. Where its attempt
  fails, it runs it again with `pick` (`Machine.v`'s choice of the next
  step) taking the step of the earliest place, and reports the first
  conflict of that run. The verdict is the same in every order, so the
  second run fails too. Only a definition that fails pays, about twice
  its check.
- **Not taken: collecting every conflict and sorting them**, as GHC
  reports every insoluble constraint. After a conflict, which of two
  conflicting restrictions stays follows the order, so the later
  conflicts do too.
- **Not taken: always running in the order of places.** It costs a heap
  operation at every step, and it ties every change of the engine's
  schedule to the messages.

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
      the path of a requirement: a requirement of a computation, which
      takes back the +2.7%, and `Question::REQUIRED`, so a restriction
      cannot be asked.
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
   4. **On that core, one session to a part**, the parts in files of
      their own so that no two sessions change one file:
      - the stages and the defaults;
      - instances and operators;
      - hypotheses, as trials;
      - the deciders (`luminus_decide` inside a rule);
      - tokens and moves;
      - measures and termination;
      - actions;
      - the printer and the diagnostics.
   5. **The switch turned.** The new elaborator and the checker are the
      compiler. The tests the two decisions of the language change are
      brought to them (When the stages run, Faults). `luminus_kernel`
      and `luminus_elaborator` are deleted.
