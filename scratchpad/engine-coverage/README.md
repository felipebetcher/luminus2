# What the engine must hold

The round asks whether the engine (`compiler/crates/luminus_machine`,
modelled by `scratchpad/proof/Machine.v`) can hold every check of the
kernel, every mechanism of the elaborator, and the elaboration of Lean 4
and Rocq, each at the time and space of its own algorithm; what the model
must change for that; and which theorems are worth proving. It is settled
before the kernel moves onto the engine (`scratchpad/kernel-on-machine/`).

The surveys it rests on: `kernel.md`, `elaborator.md`, `lean-rocq.md`.

## The floor

Any algorithm runs inside one rule, with any data structure, at its own
time and space: a rule is plain Rust, and its own state is its own. The
engine costs only where rules meet: a question, an answer, a fact. So no
check that will ever be written needs another model; at worst it is one
large rule, which loses what the engine adds (reuse of parts, no
dependence on order, waiting) and nothing else.

What the rest of this file weighs is the next level: the same cost while
using what the engine adds.

## How each kind of work fits

| Work | Seen in | Channel | At the cost of the direct algorithm |
|---|---|---|---|
| typing a node from its parts | kernel, elaborator | a question per part | yes: a step per part |
| a log accumulated over a member (uses, mentions, reasons, captures) | kernel | carried up in answers, spliced in source order | yes, if segments are joined by handle, not copied |
| an analysis over a member's log (count of uses, termination, what may not end) | kernel | a rule at the member's end, the analysis local | yes |
| order fixed by the text (the clock, members declared before) | kernel | part of the question | yes |
| refinements in force under a branch | kernel, elaborator | put on the way down (Design.v `Refine`) | yes |
| memos of pure computations | kernel, elaborator | questions | yes where what they read is small; a comparison of values that mention holes stays a cache local to its rule (Lean tried otherwise and gave up) |
| lazy cells filled once in place | kernel evaluation | the store of values, inside the engine | yes |
| a provisional answer under an assumption (classes, judgments) | kernel | a round | yes |
| a loop until stable over a block (positivity) | kernel | local to one rule, or a round | yes |
| facts about levels, a cycle a refusal | kernel, Lean, Rocq | facts that only grow; the ranks a round; the least ranks a final stage | yes |
| whether two mentions are one level | kernel | a choice, tried in a trial | the cost of a trial per choice |
| an unknown solved by unification | elaborator, Lean, Rocq | a hole; a second producer reads the final value and asks definitional equality | yes, but see decision 1 |
| work postponed until an unknown is solved | elaborator, Lean, Rocq | a rule waiting on what it read | better: Lean polls and re-runs, Rocq scans every pending problem |
| phases at the end (defaults, report what is stuck) | elaborator, Lean | stages | yes, with local decisions of a part (not the whole program stopping) |
| "is this unknown solved now?" answered "no" with no wait | elaborator, Lean, Rocq | must become a wait, a stage, or a read of what only grows | yes, but each such read is rewritten |
| alternatives tried in order, first success wins | elaborator, Lean, Rocq | attempts in sequence; a wait in an earlier one blocks the whole choice, as Lean's | yes |
| a search with several states alive, resumed out of order (tabled type classes, overloads) | Lean | one rule with its own forkable store; the query a question, its answer a value | yes |
| arithmetic, congruence closure, case splits | elaborator (`luminus_decide`) | local to one rule; nested quiet goals as attempts | yes |
| budgets | all | the engine's bound; a limit only refuses | yes |
| a goal asked under itself | elaborator (`conditions_asked`) | the engine's questions open (`AsksItself`) | yes |
| terms written in front of a statement by a search (moves) | elaborator | part of the statement's answer | yes |

## Settled

- **A hole's solution is fixed up to definitional equality; the verdict
  exactly.** Two producers of one hole, in two orders, may leave two terms
  equal by definition, as in Lean and Rocq; fixing the term itself would
  wait for every producer and change no verdict.
- **A hole's second value changes nothing in the model.** Its producer
  fills inside an attempt; where the fill conflicts, it reads the final
  value and asks definitional equality, which may solve other holes.
- **The order of choices is any total order the program fixes.** Theorem
  2 is proved for such an order; stage then place is the one in use, and a
  priority would be another key, not another proof.
- **Each read of "not solved yet" in the elaborator** becomes a wait, a
  stage, or a read of what only grows: how the elaborator is written on
  the engine, not a change of the model.
- **A read costs what was told of its fact around it, never the depth.**
  Today a read walks the chain of spaces around and joins each layer, and
  opening a trial puts the trial between the frame and its children. The
  engine keeps, for each fact, the spaces whose layer holds it, and labels
  each space with its entry and exit in one list kept in order (Bender,
  Cole, Demaine, Farach-Colton, Zito, "Two simplified algorithms for
  maintaining order in a list", 2002): "is inside" is two comparisons, and
  a trial put between a space and its children is two labels inserted,
  with no label of a descendant changed. The meaning is the machine's, so
  no theorem is added: `Machine::audit` compares the read with the walk of
  the chain at every step, and the corpus compares the endings.

## What is assumed

Each is checked in Rust, not proved:
- every run ends (the budget refuses where one would not);
- a rule is a deterministic function of its question and its replies (by
  type: nothing shared but `Shareable`, handles with no order, no hash
  order);
- each fact's join is commutative, idempotent and associative (checked on
  the values met, in tests);
- the invariants of a reached machine (`Machine::audit` at every step in
  tests; the search on every state of the model), among them that the
  layers a read sees join (`reads_join`).

## What is proved

1. **An answer taken from the memory is the answer the run would give.**
   Over the machine. Proved: a step of a question's run is a function of
   what it reads (`step_moves`, `scratchpad/proof/rules/Memory.v`), so a
   record holding those reads holds every step. It found that a record
   did not note the questions its run entered that were not open, and
   that a task restored from a trial's copy broke the counts of its runs
   (both fixed, each with a test in `luminus_machine/tests/rules.rs`).
   A record taken where it holds is the run done again (`replays`), and
   so it is where the Rust record holds (`takes`, `rules/Grows.v`): a
   record keeps each read by its value, checked where it is taken, and
   each tell it does again only grows what the reads after it see. Rests
   on two invariants of a reached machine, checked by the search and by
   `Machine::audit`.
2. **Every order of the steps ends alike**, with the decisions of a space
   taken where it is stable, in three degrees: attempts, then choices,
   then rounds. Each degree checked first by the search of the model.
   Proved for attempts (`ends_alike_plain`, `rules/Closing.v`). For
   choices with their trials, two task steps meet again
   (`diamond_tasks_unrounded`, `rules/DiamondTasks.v`). Left: a task step
   beside a group's step, two groups' steps (`rules/DiamondGroups.v`),
   and rounds. The route is `order.md`.
What is measured, not proved: the same complexity as the direct
algorithm, per kind of work above and in worst cases built on purpose
(deep nesting of attempts, many stages, long chains of facts, a block of
a hundred thousand statements, reuse after a small change).

## Measured

`compiler/crates/luminus_machine/examples/nesting.rs`: a block tells a
fact in its try, opens attempts `depth` deep (or, with `asks`, asks
questions `depth` deep, each kept by the memory), and reads the fact at
the bottom. Release, one machine:

| | depth 100 | depth 1000 | depth 9000 |
|---|---|---|---|
| a read under attempts, before | 21 µs | 1.77 ms | |
| a read under attempts, now | 0.07 µs | 0.07 µs | |
| 100 000 reads under kept asks, before | 43 ms | 564 ms | |
| 100 000 reads under kept asks, now | 7 ms | 5.9 ms | |
| opening the attempts, before | 1.1 ms | 412 ms | 8.4 s (2500) |
| opening the attempts, now | 0.4 ms | 2.3 ms | 16 ms |

What changed: each space has labels in one list kept in order, so "is
inside" is two comparisons; each fact keeps the spaces whose layer holds
it, so a read and a tell join those around them; each space names the
nearest frame, attempt, round and trial around it; the stable spaces are
kept in the order of their labels, so a step of a space starts at the
innermost and one comparison tells whether a stable space inside it
holds it back; a run's events are frozen into a segment the runs around
it name; a task is counted active only where it waits on a fact, in the
spaces its wait spans, since the counts are read only when no task can
step. The audit checks each against the walk of the spaces around, at
every step of the corpus.

## Open

- Whether the elaborator needs a priority key before it writes default
  instances.
