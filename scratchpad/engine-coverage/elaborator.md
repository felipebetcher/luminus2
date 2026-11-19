# The elaborator's mechanisms, against the engine's channels

Read from `compiler/crates/luminus_elaborator` and `luminus_decide` (a
read-only survey; file:line kept where it decides something).

## The mechanisms

- **Unknowns** (`unknowns.rs`): one entry each (purpose, type, standing,
  refinement at creation, dead). Solved by Miller pattern unification
  (`unify.rs::solved_with` :148, `spine`, `inverse`, pruning a deeper
  unknown to a fresh shallower one). Cost: the solution and the binders
  that differ.
- **A second fill is a conversion**, not a comparison of atoms: equal is
  fine, different is a mismatch, and either side may hold other unknowns.
  Solving may make new unknowns and solve others (pruning).
- **Postponed comparisons** (`Waits::Comparison`): hung on the unknown they
  met, woken when it is solved; O(1) to wait and wake.
- **Postponed walks** (`walk.rs`): a step whose type head is unknown is kept
  with its parts walked, a placeholder unknown stands for its term; taken
  up when the head is solved, inside the solving comparison's drain
  (wake order `LastFirst`, a tuning; three orders tested equal).
- **Stages at the end of a statement** (`unify.rs::stages` :865): Token,
  OneValue, Table of instances, Hypothesis, Deciders, Default; stage-major
  over the statement's unknowns, creation order within a stage. A stage
  answers Solved, Waits(u) or not mine; a wait is offered the list again
  when `u` is solved.
- **Instances** (`operators.rs::from_table`): by (trait member, head of the
  type); one path of goals, no backtracking; a head not known yet is "not
  mine" (no wait), retried by later stages and at the definition's end.
- **Hypotheses**: indexed by head, innermost first, the first that converts
  "as it stands" is taken; greedy, no backtracking.
- **Backtracking over hypotheses** (`answer_all` :2212): depth-first over
  the open propositions of a statement, one open attempt per proposition;
  explicit loop; worst case the product of candidates.
- **Token search** (`tokens/`): unique match, never goes back; writes moves
  (calls of tracked functions) in front of the statement; a decider that
  waits makes it go on "as where nothing is proved".
- **Deciders** (`deciders.rs`, `luminus_decide`): by role of the goal's
  head, then arithmetic (simplex, branch and bound), one constructor,
  disjunction, conditional rules (E-matching-like), contradiction, cases
  (DPLL(T)-like splits by probe), congruence closure with union-find
  (Nelson-Oppen exchange with arithmetic). A refutation that met an
  unsolved unknown becomes a wait. One budget per outermost goal, not
  restored by attempts.
- **Defaults on "nothing found"**: the Default stage; a tuple with no type
  makes its own; numbers become `Natural`/`Integer` at the definition's
  end; comparison operands default to numbers; constructors with no type
  are an error at the end.
- **Kinds**: "least so far" then final, with a wake list: already the
  shape of a fact read at least / final.
- **Late values** (`actions.rs`): decided at the block's end by one
  breadth-first closure, O(members + mentions).
- **Measure search** (`measure.rs`, `termination.rs`): column by column, a
  quiet decided hole per call, Tarjan SCC of mentions.
- **Attempts** (`elaboration.rs:1407`): undo the kernel region, the
  unknowns, wake lists and logs together, by a trail; some run-wide
  tables are deliberately not undone (`premises`, `held`, `cycles`,
  `conditions_asked`, the budget).

## What reads "what is X now" of what can still change

`solved_with` (is it solved, under which refinement), `converts_as_it_stands`
(an unknown met means "not equal", no wait), the Hypothesis stage and
`answer_all`, `from_table` (`Stuck` means not mine), the token search
(`is_open`, `Proved::Waits` goes on), `deciders::proved` (`met_unsolved`
turns a refutation into a wait), `one_value`, the number and comparison
defaults, `kind_read`, the definition's end (`finished`).

## Where search nests

Quiet goals inside quiet goals (deciders asking parts, conditions, cases,
the closure asking arithmetic), bounded by a shared budget; the token
search proving each candidate; measure columns; `answer_all` (depth: the
open propositions); wake chains on the thread's stack; inversion of a
`match` (one level).

## What does not fit the channels as they are

1. A hole's join is unification: it may make unknowns and solve others.
2. Reads "as it stands" that answer "no" on an unsolved unknown, with no
   wait recorded: later stages re-ask by chance of order.
3. Moves written in front of a statement by a search: an effect on the
   term being written, neither a question nor a fact.
4. Run-wide tables that attempts do not undo (memos, cycles, budgets).
5. Decisions only tested to be order-free: wake order, creation order of
   unknowns for stages and `answer_all`, innermost-first hypotheses.
