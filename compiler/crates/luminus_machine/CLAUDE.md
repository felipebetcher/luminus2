# The machine

The engine that runs rules: any listing of `luminus_rules`, with no
feature known to it. It is `scratchpad/proof/Machine.v` in Rust, one
definition for one function; each module names the section of Machine.v
it is, and says where it replaces a scan of the machine by a structure
(`scratchpad/proof/machine/ALGORITHM.md`).

- A **task** is a rule running, with the frames it returns to. Asking a
  question runs the question's rule in the same task, on a frame above
  the asker's (`task.rs`). Each rule's frames are kept in a table of its
  own coroutine type (`luminus_rules`, `listing.rs`), so a frame is held
  at its size and nothing is boxed.
- A **space** (Machine.v's group) is a part of the run with its own layer
  of the store: the root, a block's, a block's try, an attempt's, a
  trial's or a round's (`spaces.rs`). A space commits into the one
  around it or fails (`ending.rs`).
- A space takes a step of its own only where nothing inside it can move
  (`choosing.rs`): it opens a trial for its least choice, restarts a
  round from what it answered, or refuses what is stuck, logging what
  each task waited on.
- A trial gives its frame back by a trail (`trail.rs`), and the memory
  takes an answer again where what its run read still holds
  (`memory.rs`).
- Names: places, scopes, keys and cells as Design.v makes them
  (`names.rs`).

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
| facts about levels, a cycle a refusal | facts that only grow; the ranks a round; the least ranks a final stage |
| whether two mentions are one level | a choice, tried in a trial |
| an unknown solved by unification | a hole; a second producer reads the final value and asks definitional equality |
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

Proved over Machine.v (`scratchpad/proof/rules/`):
- an answer taken from the memory is the answer the run would give
  (`step_moves`, `replays` in Memory.v; `takes` in Grows.v, for the record
  as this crate keeps it);
- every order of the steps ends alike, attempts, choices and rounds in
  (`ends_alike`, Closing.v).

Both rest on what is assumed, and checked rather than proved: the
invariants of a reached machine (`Machine::audit` at every step of the
tests, the search on every state of the model); that every run ends (the
budget refuses where one would not); that a rule is a deterministic
function of its question and its replies (nothing shared but
`Shareable`); that each fact's join is commutative, idempotent and
associative, and takes nothing above a final value (Design.v,
`join_laws`, `final_is_kept`; checked on the values met, in tests); and
that a join reads the shared world only through the handles of its two
values, the content of its result a function of their contents. Design.v
holds a value as a number, and a handle interned in the world by its
content stands for one: equal contents are one handle, so the laws held
of contents hold of handles, and two orders of the steps that name one
content by two handles end alike up to that naming, as answers that are
handles already do.

## How it is checked

`tests/corpus.rs` runs the programs of `tests/corpus/quick.txt` and
compares each ending with Machine.v's: the verdict, the facts owned in
Root, and the failures logged. The file is written by
`scratchpad/proof/machine/dump.sh` from the search's quick check, and
holds only systems whose every order ends alike on the machine, so a
difference is a fault of the Rust. The other tests are languages written
for one point each: the memory and attempts (`rules.rs`), patterns,
guards and contributions (`features.rs`), levels (`levels.rs`) and the
count of uses (`count.rs`).

`examples/tour.rs` is the engine in one page. `examples/speed/` measures
it against a checker written directly.
