# A model of the engine, and why its verbs are these

A Rocq model of the state and verbs of `scratchpad/store/engine.rs`, with
proofs of five metrics. `./check.sh` builds it in a few seconds, with
Rocq 9.2 in the opam switch `luminus-model` and only its standard library.
`Assumptions.v` prints what each theorem rests on: every one is closed
under the global context, so none uses an axiom or `Admitted`.

## The claim

Among engines that own the state and treat a rule as a black box, this
set of operations:
- is complete;
- has no operation that can be taken out;
- is the largest set that keeps the guarantees;
- reuses an answer exactly where what it read is the same;
- costs at most a constant times the rule's own steps, plus a check that
  no engine can do with less.

Each clause is a theorem, listed below.

What is assumed:
- A rule is a deterministic tree of interactions (`prog` in `Model.v`).
  The engine sees only the interactions, never the rule inside them.
- Each operation reads or writes one part of the state.
- For the clauses on improving facts, the join of two facts is a
  semilattice: commutative, associative, idempotent.
- The constants of cost are measured in the Rust prototype, not proved.

## The state

| Part | What it is | Written by | Read by | Holds for |
|---|---|---|---|---|
| facts | the latest answer told of each fact (cells are facts) | `Tell` | `Ask (Fact f)` | the run, unless an enclosing attempt fails |
| cells | how many cells were made | `NewCell` | `NewCell` | the run; never taken back |
| scope | each open variable: type, value, what is known of it | `Put Bind / Define / Refine` | `Depth`, `TypeAt`, `ValueAt`, `KnownAt` | the extent of the put |
| forces | the context in force, by slot | `Put Context` | `InForce` | the extent of the put |
| open | the questions being answered | `Ask (Ruled q)` | `Ask (Ruled q)`: a cycle | the answering of q |

Memory, meaning the answers kept with their records, is not a part a rule
can see: `Reuse.v` proves that a kept answer is the answer running the
rule again would give.

## The theorems

**Coverage** (`Coverage.v`)
- `readings_decide`: two states that the readings cannot tell apart
  behave alike under every program.
- `readings_separate`: two states that every program treats alike are
  alike to the readings.
- `told_reaches`, `puts_reach`: the verbs reach every store of facts,
  every count of cells, every scope and every set of contexts.
- `every_operation_is_a_program`: an operation that reads finitely many
  readings and then tells facts is a program of the verbs.

**Guarantees** (`Model.v`, `Guarantees.v`)
- `deterministic`: a run gives one answer and one state.
- `extent`: what is put ends with its extent.
- `undo_restores`, `refused_leaves_nothing`: a failed attempt or a
  refused question gives back the state before it. The cells it made
  stay made, so a cell name it waited on never names another cell.
- `told_stays_told`: a fact only improves.
- `cells_are_new`: the count of cells only grows.
- `order_of_telling`: facts told in any order leave the same store. A
  check that is woken tells what it tells, so the order of waking changes
  no fact.

**Exactness** (`Exact.v`)

An operation is atomic where it makes one edit or one look:
- an *edit* changes one part by one element;
- a *look* reads one element of one part;
- an edit held for an extent is made in a bracket, and the edit and its
  taking back count as one operation.

This is the finest grain at which the state changes, so a count of
operations at this grain cannot be gamed by one operation that does
everything.

Each verb is needed:
- `needed_ask_fact`, `needed_look`, `each_look_sees`: without a given
  look, no program tells apart two states that differ only in what that
  look sees. Each is an instance of one theorem, `simulate`.
- `needed_open`, `needed_define`, `needed_refine`, `needed_context`,
  `needed_ask_ruled`, `needed_tell_and_new_cell`, `each_edit_is_made`:
  without a given edit, no program passes through a state that has it.

Two operations can be written from the others:
- `depth_by_types`: Depth is a chain of questions over TypeAt. It stays
  a reading because the chain costs depth + 1 steps and reads every
  level, which takes away reuse.
- `attempt_is_an_unnamed_question`: an attempt is a question whose rule
  is its body. It stays a verb because in Rust the body is a closure,
  not data, and a try needs no memory entry. Asking a ruled question is
  an attempt plus the cycle check plus memory.

Nothing more can be added:
- `net_effects_exact`: a run can change the state from s to s' if and
  only if the change keeps the guarantees.
- `puts_exact`: inside a bracket, the scope can become exactly the
  scopes that know more.
- `outside_operations_break_guarantees`: each operation outside the set
  breaks a named guarantee. The operations are: overwriting an answer,
  forgetting a fact, forgetting a cell, putting with no extent, closing
  or retyping a variable inside its extent, refining what is known, and
  `Under` with an absolute scope.

**Reuse** (`Reuse.v`)
- `reuse_is_sound`: a run under a record gives the same answer on every
  state that agrees with the record.
- `record_is_minimal`: each kind of item is needed in a record.
- `failed_reads_dropped_is_unsound`, `unknown_unrecorded_is_unsound`,
  `depth_unrecorded_is_unsound`, `refused_tell_is_a_read`: each refutes,
  with a counterexample, a rule of recording that leaves out a read.

**Cost** (`Cost.v`)
- `work_is_linear`: a run takes back at most what it wrote, and writes
  at most one entry per step.
- `check_reads_every_item`: any sound check that gives an answer again
  looks at every item of its record.
- `restoring_writes_every_change`: taking a store back writes at least
  once each place that changed.

## Not proved

- **Waiting.** A check that waits is parked, and is woken when its fact
  is told. The model has no parked checks.
  - Conjecture: telling a check before its fact gives what telling it
    after gives.
  - What blocks it: the model needs a pending list and its wake rule.
- **Cycles.** An answer found again from what it assumes of itself
  (`assumed`, `Leaned`) is not modelled.
  - Conjecture: for a rule that is monotone in the assumption, the
    answer is the least fixed point above the assumption.
  - Conjecture: an answer that read a provisional answer must carry the
    record of the cycle's head (gap 7 below).
  - What blocks both: the model needs an `assumed` answer and the
    iteration.
- **Laws.** The law `Every`, several rules joined, is not modelled.
  `order_of_telling` covers the join being order-free.
- **`parts` and `FactsTold`.** These read an answer's record. They are
  not modelled. By `record_is_minimal`, the scope a handed part carries
  is an item of the record.

## The model and the Rust code

| Rust (`engine.rs`, `derived.rs`) | Model |
|---|---|
| `Cx::ask` of a question a rule answers | `Ask (Ruled q)`, `asked_ruled` |
| `Cx::ask` of a fact, `Filled` | `Ask (Fact f)` |
| `Depth`, `TypeAt`, `ValueOf`, `InForce`, `NewCell` | `Depth`, `TypeAt`, `ValueAt`, `InForce`, `NewCell` |
| the engine's step of a refined variable (`taken`), `Unfold` | `KnownAt` |
| `Cx::tell` of a fact | `Tell` |
| `Cx::tell` of a question a rule answers (a check) | ask plus join; parking is not modelled |
| `Cx::scope` with `Bind`, `Define`, `Refine`, `Context` | `Put` |
| `Under` | not a primitive: a replay of `Bind`, `Define` and `Refine` |
| `Cx::attempt` | `Attempt` |
| `Cx::part`, `Cx::parts`, `FactsTold` | not modelled: readings of a record |
| `Record` (scope, depth, mask, empties, contexts) | the items of `within` |
| `Frame`, `fail`, `close_into_parent` | `settle`, `undo` |

The model and the code differ in these places:
- `Refine` in the model refuses a variable that is already known. Rust
  overwrites it.
- The model's join never refuses in `Reuse.v`. Rust's default join
  refuses where two answers differ, and `refused_tell_is_a_read` covers
  that case.
- Rust compares a whole entry where the model compares a whole entry.
  Rust holds levels of 64 and more as one flag. That record is coarser,
  and soundness holds for any larger record.

## The gaps found in the prototype

Each gap is a read that a record left out. In each, an answer kept in
memory could differ from the answer with memory off (`FORGET`).
- **Gap 1.** A failed frame dropped its scope reads. Fixed in
  `e6dc5203`. Theorem: `failed_reads_dropped_is_unsound`.
- **Gap 2.** A variable found not refined was not recorded. Fixed in
  `e6dc5203`. Theorem: `unknown_unrecorded_is_unsound`.
- **Gap 3.** A handed part carried an absolute scope, which `Under`
  put back. Fixed in `dddf962c` by replaying the difference. Theorems:
  `puts_exact`, `record_is_minimal`.
- **Gap 4.** A level looked at past the depth was recorded nowhere.
  Theorem: `depth_unrecorded_is_unsound`.
- **Gap 5.** A tell refused by its join was not recorded as a read of
  the fact. Theorem: `refused_tell_is_a_read`.
- **Gap 6.** `Refine` overwrites what is known. `puts_exact` allows only
  growth.
- **Gap 7.** A read of a provisional answer in a cycle records nothing
  (`found` returns before `used`). Found by reading the code; not
  modelled.
