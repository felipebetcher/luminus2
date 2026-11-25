# The machine

The engine that runs rules: any listing of `luminus_rules`, with no
feature known to it. It is `scratchpad/proof/Machine.v` in Rust, one
definition for one function; each module names the section of Machine.v
it is, and says where it replaces a scan of the machine by a structure
(`scratchpad/proof/machine/ALGORITHM.md`).

- A **task** is a rule running, with the frames it returns to. Asking a
  question runs the question's rule in the same task, on a frame above
  the asker's (`task.rs`). A requirement runs in place the same way,
  and moves to a task of its own only where it waits. Each rule's
  frames are kept in a table of its own coroutine type (`luminus_rules`,
  `listing.rs`), so a frame is held at its size and nothing is boxed. A
  frame is `Copy`, and a trial copies it as bytes.
- A **space** (Machine.v's group) is a part of the run with its own layer
  of the store: the root, a block's, a block's try, an attempt's, a
  trial's or a round's (`spaces.rs`). A space commits into the one
  around it or fails (`ending.rs`).
- A block's facts are told only in its try: the attempt its question's
  rule opens before it makes any other name (Machine.v, C1). The try is
  the space whose conflicts the block's rule gets as a refusal, and whose
  settling makes the block's facts complete for a read whole. Elsewhere
  in the block a tell of one is a conflict, and the block is refused: one
  before the try would meet a conflict no attempt catches, one after it
  would move what the try read whole once the freeze is gone with it, and
  an ask in its place would wait on a try not yet open or already ended.
  `luminus_rules` makes such a tell impossible to write (`Rules::block`);
  only raw verbs, as the search's language writes them, reach it.
- Inside the try, a fact read whole told in an attempt is held in the
  attempt's layer, joined into the space around when it is kept and
  dropped when it fails (`takes_tell`). Every read of it waits for the
  try to freeze it, and its join is a union, which cannot refuse
  (`luminus_rules::Union`), so the order the attempts end in does not
  show. Any other block's fact told in an attempt is an
  ask: it steps where the try holds the value, and waits otherwise. Read
  early, or joined by a join that refuses, it would make the verdict
  follow the order: in one order the attempt meets the conflict and is
  given up, in another the try does and the block is refused.
- A space steps only where it is stable: nothing inside it can move and
  nothing outside its frame can still wake a task in it, a task that goes
  on at any one of several holes waiting so on each (`choosing.rs`).
  Every other step is monotone, and these read absence, innermost first.
  A space's own steps read only its own work: it opens a trial for a task
  of it waiting to open one, gives its body's refusal, keeps a trial
  (one whose opener's action holds it to the end of its frame,
  `Action::holds_to_end`, only once no choice is left inside it),
  restarts a round from what it answered, or keeps itself. The others are
  a barrier's, a block's try, its space where it has none, or a trial,
  one decision at a time: the least choice inside it runs, whatever the
  bodies inside wait on; else every total its tasks wait to read is
  frozen at once (`freezing.rs`); else the earliest read of a hole's
  settled value whose hole leads to no value answers that it is open,
  "not proved" to a decider; else the stuck space earliest in the
  text is refused, logging what each task waited on under the block whose
  work the task's space is. A body a trial took answers its attempt only
  from the attempt.
- An action posted (`Verb::Post`) is a fact of the layer of the space
  it is posted in (`Fact::Posted`, by its key: the action on its view):
  where that space or one around it holds it, it runs no more; else it
  is required as a question is, in place where it can, apart where it
  waits, a choice of its stage where its stage is later. What a kept
  space posted joins the space around, and a space dropped drops it, as
  every fact of a layer. An action keeps no answer: its run is no
  record, and adds nothing to its poster's, which records that it posted
  it; a record taken again posts it again there (`memory.rs`). The
  language's equation is an action the engine posts where two values
  meet at a hole, by the same rule.
- A read of whether any of several holes is filled (`Asking::AnyFilled`,
  the holes named by `Verb::Watch` before it) goes on once one has a
  head, and waits on each. A read of the holes so named as they are
  (`Asking::AsTheyAre`) waits on none: it says which lead to a value, all
  in the one step, as Machine.v's `AsItIs` of each in a row.
- A read of every value of a hole's class (`Asking::EveryValue`, Machine.v
  `Each`) waits until the class holds a value, as a final read of the
  hole does; then it is posted in its space, as an action is, its run
  kept as it is, and the reader goes on with no value. As each step
  ends, each read a space's view holds is taken up at each value of the
  class in that view, past and future: a copy of its run, given the
  value, runs as a run of its own, posted where the read and the value
  first meet, and ends where its body answers (`Verb::TakenUp`; a
  refusal is a conflict). A step notes the holes it bound, the equations
  it posted and the spaces it kept, and reads again only the reads whose
  class reached them (`reading.rs`). Which value joins first follows the
  order, and so does a run for the first value; a run for each tells,
  for all of them together, the same in every order, where what each
  tells is entailed by its value (LVish's handlers).
- A read of the value a hole is settled at (`Asking::Settled`) waits,
  and is answered as a fact read whole is (`freezing.rs`): at a barrier
  with no choice left, by the space whose frame made the hole, with the
  least, by the language's order (`Equation::order`), of the values the
  equations posted on its line hold equal to the one the hole leads to
  (`settled_value`). The language's equation may take two values that
  are not one term as one, and the hole is bound to the first told, which
  follows the order; read so, it is the same in every order. A write
  that moves it after is the fault of a fact read whole moved. The order
  is total, and reads a hole by what its maker said it is: two values it
  finds equal are written alike.
- A failure is logged with the questions and the actions the task that
  met it was asked under, innermost first (`Machine::failed_under`): the
  questions and actions open around it, out to its block's. A task of an equation is asked under its
  own question, then under the tell that made it, so a conflict in it
  names the questions of its teller; only its block's question is open in
  it.
- A fact can be listed read whole (`whole_fact`, a `luminus_rules::Union`),
  with the value it starts from, the union's identity. A barrier with no
  choice left freezes it, for each task inside it that waits to read it,
  at what was told of it on the reader's line, or at that value where
  nothing was, and answers the reader. A write that moves it after is a
  fault of the rules: the run ends there, naming the fact and the two
  spaces (`freezing.rs`).
- An attempt opened in the order of the source (`Order::Source`) takes,
  of the tasks inside it that can step, the one at the earliest place,
  one step at a time; a space inside it that may take its step at an
  earlier place takes it first, judged by Machine.v's scan, since tasks
  queued elsewhere are counted nowhere (`lib.rs`). While its earliest
  task waits on facts made outside it, work outside goes before any later
  task of it: no task inside tells such a fact before the attempt is
  kept, so the wait ends by work outside or not at all, and a later task
  steps only where nothing outside can. It is a choice of the next step,
  so it changes no verdict, only which conflict is met first. No two
  tasks stand at one place, which the audit checks; and of two holes made
  in one space, the later by the language's order of holes is bound to
  the other, the one first made at the later place where the order finds
  them equal.
  There a requirement runs as a task of its own, never in place on its
  requirer: the earliest task steps, and which that is is the order of
  places alone. Inside such an attempt
  the memory takes only a record made inside it, so its steps follow
  what it holds, not the order the work outside it ran in (`memory.rs`).
  Such an attempt logs the conflict that fails it, under the block whose
  work it is, as a try does, and is refused with what it met, as its
  world reads it with the questions and actions it was met under
  (`Runs::failed`; `ending.rs`): a refusal its rules gave, a required
  question answered otherwise, every hole a stuck group waited on, for
  the language to say which it names, or a hole bound to a value that
  reaches it. In that
  order what it met first is the same in every order the engine runs
  in. Any other attempt gets the one fixed refusal, since what it meets
  first follows the order. Machine.v has no attempt in the order of the
  source; there every failed attempt gets the fixed refusal.
- A hole is bound at most once in each layer, to a value or to another
  hole, and a space reads the holes through its own layer first, then the
  layers around it (`holes.rs`). The engine never unifies: where a tell
  meets two values that are not one, the engine posts the language's
  equation of the two in the teller's space (`luminus_rules::Equation`,
  an action), and a
  refusal fails the attempt it is in; a language that declares none
  reads each value as a head of its own, so two values conflict. The
  equation is of a pair, in the language's order, not of a hole: where
  two values meet, every value the space's view holds equal to one is
  equated with every value it holds equal to the other, so a class's
  equations are all its pairs, the same in every order, and the pair met
  at several holes, or either way, runs once. The machine keeps the holes
  each pair was met at, and a refusal of it is logged at the one the
  language's order puts first, with what its maker said of it
  (`Failure::Unequal`, `Met::Unequal`). The
  task works for the block whose work the space is, so it reads that
  block's facts as every task in the space does. What a
  space binds of holes made outside it that the view around leaves
  unbound is its script, which keeps it from being stable, and a binding
  around of one of them gives the space an equation of the two values. A
  final read of a hole reads the head at the root of its bindings. As a
  step ends, a space whose view holds a cycle that the view around it
  does not fails.
- A hole its maker decides (`Equation::decided`) is bound by its rule
  alone (`Verb::Decide`), to a value or to another hole. A tell leads no
  further than such a hole; of two holes a tell meets, the other is bound
  to it; a tell that would bind it, or a second binding of it to another
  value, ends the run at the fault of the rules (`Fault::Twice`).
- A trial gives its frame back by a trail (`trail.rs`), and the memory
  takes an answer again where what its run read still holds
  (`memory.rs`).
- A run of an action or of an equation stands at a place of its own: the
  step that is the run, under the name of the space it is posted in
  (`Names::run_place`, Machine.v `run_at`), given once, as the run starts,
  whoever posted it. Two runs are ordered by the order each kind of
  action states (`luminus_rules::OrderOfRuns`), a step of the text before
  a run's; two the order finds equal are noted, and the audit refuses
  them: that
  orders which choice a barrier takes, which stuck space it refuses first,
  and which task an attempt in the order of the source takes. So a
  choice's place, and every task's, is read off the task, and no place is
  built again at a barrier. Two runs of one value run in two spaces, under
  two names, so every task stands at a place of its own.
- Names: places, scopes, keys and cells as Design.v makes them
  (`names.rs`), but a hole: it is named by its block and what its maker
  says it is, its description (Machine.v `described`), so every maker in
  the block that says the same of a hole makes that hole, and the
  description is read off the name. A hole stands in every space that
  made it, each deciding it in its own layer (`made_in`). The search's
  holes made where they stand (Machine.v `NewCell Hole`, `hole_of`) are
  named by their place: in a block's own work by the block and its place
  there, in the run of an action by the action, as it is posted, and its
  place inside the run. A place keeps the order of the text.

A task that can step is on a queue; one that cannot waits on the fact it
read, and a tell of that fact wakes it. `Machine::audit` checks every
structure kept in step against the scan it replaces; the tests run it
after every step.

## What it holds

Any algorithm runs inside one rule, with any data structure, at its own
time and space: a rule is plain Rust, and its own state is its own. The
engine costs only where rules meet: a question, an answer, a fact. So no
check needs another model; at worst it is one large rule, which loses
what the engine adds (reuse of parts, no dependence on order, waiting)
and nothing else. Using what the engine adds, each kind of work keeps the
cost of its direct algorithm:

| Work | Channel |
|---|---|
| typing a node from its parts | a question per part |
| a log accumulated over a member (uses, mentions, reasons, captures) | carried up in answers, spliced in source order, joined by handle |
| an analysis over a member's log (count of uses, termination) | a rule at the member's end, the analysis local |
| order fixed by the text (the clock, members declared before) | part of the question |
| refinements in force under a branch | put on the way down |
| memos of pure computations | questions; a comparison of values that mention holes stays a cache local to its rule |
| lazy cells filled once in place | the store of values |
| a provisional answer under an assumption (classes, judgments) | a round |
| a loop until stable over a block (positivity) | local to one rule, or a round |
| facts about levels, a cycle a refusal | one fact of the block that only grows, told in the space where each comparison runs, read whole once the block's try settles |
| whether two mentions are one level | a choice, tried in a trial |
| an unknown solved by unification | a hole, bound once in each layer; two values a tell meets are taken apart by the language's equation, run as a rule |
| work postponed until an unknown is solved | a rule waiting on what it read |
| phases at the end (defaults, report what is stuck) | stages |
| "is this unknown solved now?" answered "no" | a wait, a stage, or a read of what only grows |
| alternatives tried in order, first success wins | attempts in sequence; a wait in an earlier one blocks the choice |
| a search with several states alive (instances, overloads) | one rule with its own forkable store; the query a question |
| arithmetic, congruence closure, case splits | local to one rule; nested quiet goals as attempts |
| budgets | the engine's bound; a limit only refuses |
| a goal asked under itself | the questions open (`AsksItself`) |

A hole's solution is fixed up to definitional equality, the verdict
exactly: two producers of one hole, in two orders, may leave two terms
equal by definition. The order of choices is a total order the program
fixes (stage, then place).

A read costs what was told of its fact around it, never the depth: each
space has labels in one list kept in order (`luminus_structures`,
`order.rs`), so "is inside" is two comparisons, and each fact keeps the
spaces whose layer holds it. `examples/nesting.rs` measures a read, a
memory hit and the opening of attempts at depths up to 9000.

## What is proved and what is assumed

This crate freezes facts read whole as Machine.v does. Where it
differs, `scratchpad/proof/README.md` ("The machine") says why.

Proved over Machine.v (`scratchpad/proof/rules/`):
- an answer taken from the memory is the answer the run would give
  (`step_moves`, `replays` in Memory.v; `takes` in Grows.v, for the record
  as this crate keeps it), with freezing in for `replays`;
- every order of the steps ends alike, attempts, choices and rounds in
  (`ends_alike`, Closing.v), for Machine.v before freezing. With
  freezing, the theorem is weaker: a run that does not fault ends as
  every other that does not. Its proof is ported up to the group
  diamonds (`scratchpad/proof/rules/README.md`, "Facts read whole").

Both rest on what is assumed, and checked rather than proved: the
invariants of a reached machine (`Machine::audit` at every step of the
tests, the search on every state of the model); that every run ends (the
budget refuses where one would not); that a rule is a deterministic
function of its question and its replies (nothing shared but
`Shareable`); that each fact's join is commutative, idempotent and
associative (checked on the values met, in tests); that the value a fact
read whole starts from is its join's identity (checked by
`Machine::audit` on each value a layer holds; the order theorem holds
for any value, the identity makes a fact that nothing told mean the
same as one told it); and that a join
reads the shared world only through the handles of its two values, the
content of its result a function of their contents. Machine.v holds a
value as a number; a handle interned in the world by its content stands
for one, as equal contents are one handle. That the join of a fact read
whole never refuses, so what attempts inside a try told of it meets in
any order, is no assumption: such a fact is a `luminus_rules::Union`,
whose union gives a value.

## How it is checked

`tests/reference/` holds the programs the model's search runs
(`scratchpad/proof/Engine.v`), one file each, and what the model says
of each, generated by the search; `tests/reference.rs` reads them, and
checks that each program has its model and its mark agrees with it.
The engine must end each program as the model does, and count what it
counts (`tests/reference/README.md`).

`tests/corpus.rs` runs the programs of `tests/corpus/quick.txt` and
compares each ending with Machine.v's: the verdict, the facts owned in
Root, and the failures logged. The file is written by
`scratchpad/proof/machine/dump.sh` from the search's quick check, and
holds only systems whose every order ends alike on the machine, so a
difference is a fault of the Rust. Among them are the search's programs
of the holes' store: those written by hand and the random ones that end
within its bound, with values that are terms over holes and the
equation `lang.ml` gives. The corpus runs again in three orders drawn
one step at a time (`Machine::draw_order`). `tests/freezing.rs` runs
the search's programs of facts read whole, each in 201 orders: the runs
that end without the fault end alike, and the fault comes in every
order, in none, or in some, as Machine.v says. The other tests are
languages written for one point each: the memory and attempts (`rules.rs`), patterns,
guards and contributions (`features.rs`), levels (`levels.rs`) and the
count of uses (`count.rs`).

`examples/tour.rs` is the engine in one page. `examples/speed/` measures
it against a checker written directly.
