# The least engine that meets the criteria

A Rocq model of the engine of `scratchpad/store/`, and proofs that its
design is the least that meets the criteria below. `./check.sh` builds
it in a few seconds, with Rocq 9.2 in the opam switch `luminus-model` and
only its standard library. `Assumptions.v` prints what each theorem rests
on. Every one is closed under the global context: no axiom, nothing
admitted.

## Criteria and what they force

A *system* is any type of state with any way of running rules it cannot
look inside (`Designs.v`). The table says, for each criterion, what part
every system that meets it must have, and the theorem that says so.

| Criterion | Forced part | Theorem |
|---|---|---|
| Every case can be written: a rule reads and changes all the system keeps | facts, cells, scope, contexts in force, questions open: at least what the model's state keeps, and the model keeps no more | `state_is_forced`, `readings_separate`, `readings_decide`, `every_operation_is_a_program` |
| Every case can be written: each capability | each look and each edit of the model; none can be taken out | `needed_ask_fact`, `needed_look`, `needed_open`, `needed_define`, `needed_refine`, `needed_context`, `needed_ask_ruled`, `needed_tell_and_new_cell` |
| No invalid state: only what keeps the guarantees | the changes a run can make are exactly those that keep them; inside an extent, exactly those that only add knowledge | `net_effects_exact`, `puts_exact`, `outside_operations_break_guarantees` |
| An answer given again is the answer computed, and every answer that can be reused is | per answer, what it looked at and what it found, and nothing else | `record_is_forced`, `reuse_is_sound`, `record_is_minimal` |
| A failed try leaves nothing | what the try wrote, kept until it ends; taking it back writes each place once | `undo_restores`, `restoring_writes_every_change`, `work_is_linear` |
| What is put holds for an extent | the scope and the contexts, given back at its end | `extent`, `puts_exact` |
| Wait in place of doing again | each waiting check, the fact it waits on, and that it has not run | `waiting_is_in_place`, `keeps_the_check`, `keeps_what_it_waits_on`, `keeps_that_it_waits` |
| What was told stays told; a fact may improve; order changes nothing | a join with one law: joining a then b gives what joining b then a gives | `told_stays_told`, `order_free_iff`, `told_twice_iff`, `order_of_telling` |
| Several rules answer one question, in no order (`Every`) | the same join law | `order_free_iff` |
| A question that asks itself has an answer | an assumed answer, and finding the answer again, joined, until nothing changes: the least answer the rule cannot raise | `cycle_answer_is_least` |
| Constant work for each operation | a constant per step; taking back within the steps; checking a kept answer reads each item once, as any sound check must | `work_is_linear`, `check_reads_every_item` |
| Nothing in the system is about one feature | no part: a feature is new questions and rules, never a new verb | `every_operation_is_a_program` |

## Parts no criterion of meaning forces

These parts are kept for cost alone. Each has a theorem showing it can
be written from the others.

| Part | Written from | Kept because |
|---|---|---|
| `Depth` | a chain of questions over `TypeAt` (`depth_by_types`) | one look in place of a search; every variable typed reads it |
| `Attempt` | a question whose rule is its body, asked once (`attempt_is_an_unnamed_question`) | the body is a closure, not data, and a try needs no memory entry |
| `Under` | `Bind`, `Define` and `Refine` put again (`puts_exact`) | taking the scope the edits lead to is one look; putting them again costs what the rule put, which is quadratic on a sequence |

## How far "least" holds

- The state is least over every design: any system that meets the
  criteria keeps at least the model's state, up to `alike`
  (`state_is_forced`), and the model keeps nothing more
  (`readings_separate`). This is the minimal realization of a behaviour
  (Myhill and Nerode).
- The record is least over every design: reuse that is sound and
  maximal decides exactly by what was read (`record_is_forced`).
- The operations are least relative to two things:
  - the grain of an operation. An operation is atomic where it makes one
    edit (one element of one part) or one look; an edit held for an
    extent is a bracket, counted once. At a coarser grain one operation
    could do everything, and any count would mean nothing.
  - the capabilities rules are written against. A design that offers
    other capabilities is another language for rules. Against the list
    of what must be writable, each capability is needed and none is
    missing.

What is assumed:
- a rule is a deterministic tree of interactions, and the system sees
  only those interactions;
- facts join by a law that does not depend on order;
- the constants of cost are measured in the Rust prototype.

## Not proved

- **Laws.** The law `One` (the rule that names a kind most precisely)
  is not modelled. The argument: answers must not depend on the order
  rules were listed in, so two rules for one kind must be refused or
  combined by an order-free join (`Every`, `order_free_iff`). Precision
  is a choice that does not depend on order.
- **Handing back parts.** `part`, `parts` and `FactsTold` are not
  modelled. The argument: an analysis that cannot look inside typing,
  and may not copy how typing asks, must read the question typing asked
  of each part from typing's record. That makes the record per part a
  forced part. `parts` and `FactsTold` both read a record, so they
  should be one mechanism.
- **What a question declares.** `answered`, `otherwise` and `BY_PARTS`
  are not modelled. `join` and `assumed` are covered by `Joins.v`.
- **Waiting with cascades.** In `Waiting.v` a woken check tells facts
  but does not wake further checks.
- **Limits.** The semantics is relational: a run that does not end has
  no derivation, and no budget can change an answer. The engine's
  bounds are not modelled.
- **Cycles: the count of rounds.** `cycle_answer_is_least` bounds the
  rounds by the height of the answers. No lower bound for a black-box
  rule is proved.

## Findings for the design

- **A check woken once, on a fact that improves, makes the store depend
  on the order of telling** (`woken_once_depends_on_order`). A check
  that waits on a fact that may improve must run again as the fact
  improves, or must wait only on facts told once, as cells are. The
  engine has such a fact (`FieldsOf`, joined by union). The fix
  planned: a woken check that read a fact that improves waits on it
  again, and runs again each time it changes. Then the order of telling
  changes nothing where the check is monotone: what it tells only grows
  as what it read grows.
- **Seven gaps in the prototype's records, all fixed by #1035 on
  `explore/one-store`.** In each, a record left out a read. Each fix has
  a case under `== MEMORY` in `main.rs` that runs with answers kept and
  with none.
  - **1 and 2** (`e6dc5203`): a failed frame's reads, and a variable
    found not known. Theorems: `failed_reads_dropped_is_unsound`,
    `unknown_unrecorded_is_unsound`.
  - **3** (`dddf962c`): the scope of a handed part. Theorem:
    `puts_exact`.
  - **4** (`50405fb6`): a level past the depth. Theorem:
    `depth_unrecorded_is_unsound`.
  - **5** (`cd2d7105`): a refused tell. Theorem:
    `refused_tell_is_a_read`.
  - **6** (`cd2d7105`): refining a variable already known now refuses,
    as in the model.
  - **7** (`50405fb6`): reading an answer still being found in a cycle.

## The model and the Rust code

| Rust (`engine.rs`, `derived.rs`) | Model |
|---|---|
| `Cx::ask` of a question a rule answers | `Ask (Ruled q)` |
| `Cx::ask` of a fact, `Filled` | `Ask (Fact f)` |
| `Depth`, `TypeAt`, `ValueOf`, `InForce`, `NewCell` | `Depth`, `TypeAt`, `ValueAt`, `InForce`, `NewCell` |
| the step of a refined variable (`taken`), `Unfold` | `KnownAt` |
| `Cx::tell` of a fact | `Tell` |
| `Cx::tell` of a question a rule answers (a check) | `check_on` in `Waiting.v` |
| `Cx::scope` with `Bind`, `Define`, `Refine`, `Context` | `Put` |
| `Under` | a replay of `Bind`, `Define` and `Refine` |
| `Cx::attempt` | `Attempt` |
| `Record` (scope, depth, mask, empties, contexts) | the record of `within` (`Reuse.v`) |
| `Frame`, `fail`, `close_into_parent` | `settle`, `undo` |
| `Law::Every`, `Question::join` | `order_free_iff` |
| `Question::assumed`, `How::Leaned` | `cycle_answer_is_least` |
