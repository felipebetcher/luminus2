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

## Where the model must change

1. **Reads through nested attempts cost the nesting.** A read joins the
   layers of the spaces around. A deep search pays its depth on every
   read; Lean and Rocq pay O(log n) with persistent stores. The store of
   a space must be found in O(log n) or O(1) whatever the depth. Two
   ways, to weigh by measurement: a persistent map per space, copied
   when it opens; or one store with a trail, where attempts nest strictly.
   A copy is right only if nothing outside changes what the space sees
   while it is open: true of a trial (its frame is stable), not of an
   attempt, where an outer fact may grow; this is what theorem 3 states.
2. **A hole's second value.** Today a hole is filled once and another
   value is a conflict. In elaboration a second producer unifies its value
   with the first, which may solve other holes. The model needs it as a
   rule: read the final value, ask definitional equality.
3. **The order of choices may need a key beyond stage and place**, as
   default instances are ordered by priority. Proving theorem 2 for any
   total order the program fixes makes this a change of key, not of
   proof.
4. **Each read of "not solved yet" in the elaborator** becomes a wait, a
   stage, or a read of what only grows. Not a change of the model: a
   change of how the elaborator is written on it.

## Decisions to take

1. **Is a hole's solution fixed only up to definitional equality?** Two
   producers that fill one hole with values equal by definition, in two
   orders, leave two different terms (the verdict is the same). Fixing the
   term itself in every order means choosing among the producers by their
   place once all are known, which waits. Proposed: up to definitional
   equality, the verdict exact.
2. **The key of choices.** Proposed: theorem 2 over any total order the
   program fixes; stage, then place, until a feature needs priority.

## What is assumed

Each is checked in Rust, not proved:
- every run ends (the budget refuses where one would not);
- a rule is a deterministic function of its question and its replies (by
  type: nothing shared but `Shareable`, handles with no order, no hash
  order);
- each fact's join is commutative, idempotent and associative (checked on
  the values met, in tests);
- the invariants of a reached machine (`Machine::audit` at every step in
  tests; the search on every state of the model).

## What is proved

1. **An answer taken from the memory is the answer the run would give.**
   Over the machine.
2. **Every order of the steps ends alike**, with the decisions of a space
   taken where it is stable, in three degrees: attempts, then choices,
   then rounds. Each degree checked first by the search of the model.
3. **While a trial is open, what it sees from outside does not change.**
   What lets its store be a copy.

What is measured, not proved: the same complexity as the direct
algorithm, per kind of work above and in worst cases built on purpose
(deep nesting of attempts, many stages, long chains of facts, a block of
a hundred thousand statements, reuse after a small change).

## Open

- Which of the two stores of change 1, by measurement.
- Whether a priority key (change 3) is needed before the elaborator
  writes default instances.
