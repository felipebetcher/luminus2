# What `FedBack(Hole)` is, and two fixes

`one-order.md` read `FedBack(Hole)`, the largest row of the base, as a
barrier that freezes a hole before the rule that would tell it has run,
and proposed to drop the promise of `engine.md` to remove it. This note
traces it in today's engine and fixes it there, keeping the promise. Both
fixes are prototypes behind switches on the branch
`feat/engine-barrier-prototype`, from `76cea29c`, and are not to land as
they are.

## The trace

`LUMINUS_BARRIER_TRACE` (`luminus_machine/src/trace.rs`) tags each task
with the barrier decision that last let it go on, passed along every wake
and every task a step makes. Where a frozen value moves, it writes the
step that moved it, that step's decision, and the barrier each moved
target was frozen at. `Runs::trace_said` lets the world say what a hole
and a value are. The measure writes one `barrier-core` line per run of
the core: its steps, its barriers, and what its barriers read (each task
and group a census or a freeze walks, and each task `settling` walks).

On the 129 sampled `FedBack(Hole)` (`one-order-samples/fed-back-hole.tsv`
on `origin/design/engine-one-order`), every one reproduces at the base:
- In 124, the step that moved the frozen value was let go by a freeze at a
  later barrier; in 5, by the same barrier.
- In 121, that step tells a part of an imitation, the third part of a
  function type (its result), a term (`Scoped`). In 118 it runs at node 2
  of its statement: the function's own form.

Traced through `arithmetic/integers.lus`, `not_above = function (x:
Integer, y: Integer) -> x <= y { _ }`:
1. The class of the result's node hole (`Node Result(0)`) and the part 2
   of the function type's imitation holds `x <= y`, a call with no head.
2. A read by head of that class waits for a barrier. At barrier 1 no head
   has come, and the class is frozen at that value.
3. The function's form waits on that same class, through the reader the
   freeze at barrier 3 answers. Once answered, it tells part 2 the result
   type again: the same proposition, written at the function's scope.
4. The class's value is its least by structure, so the second value moves
   it, and the freeze reads that as `FedBack`.

So the read was needed: no head ever comes, and the rule that tells the
class waits on the read. And what moved it is the same value written
again. A barrier that waits for rules still waiting cannot help: the rule
waits on the read. The variant that does so (`promised`: a read waits
while its class holds a decided hole not decided yet) changed none of the
first 20 samples.

## The two fixes

**`pin`: a value read by head at a barrier stays what the read saw.** A
value told the class after meets it by the language's equation
(`same_solutions`), which refuses where the two do not convert. The
freeze of a hole that only reads by head read is no longer watched for
`FedBack`; a freeze that a `SettledValue` read, of the whole value, still
is. (`groups.rs`, `freeze`.)
- *Of the cause.* `FedBack` compared the frozen value to the class's
  least value by structure, a representative any later value moves. What
  a reader must keep is the meaning, and the equation already checks it.
- *The promise holds.* The value read is a function of the barrier's
  state. Later values meet it by an equation that the law makes
  symmetric. In 534 drawn orders, none differs from the engine's order.
- *What it does not do.* The store still settles a class at its least
  value at the end, so a frozen term may hold a later value that converts
  with the one read. A whole fix keeps the value read as the class's
  representative.
- *In one order* this is built in: there a class keeps the first value
  told it, and a second value meets it by the equation, at every read.

**`scopes`: two scopes that differ only in how the types of their
variables are written are one where those types convert.** Once `pin`
lets the run go on, the equation refused the second value as `Malformed`.
It refuses two terms written at two scopes, and here the two scopes have
the same member, clock, refinements and depth. Each variable is the same
but for its type: one is written as its type hole, the other as the value
the hole holds. The fix compares those types, pair by pair, by
conversion, then the terms at the first scope
(`luminus_checker/src/features/typing.rs`, `types_apart`).
- *Where it showed, not of the cause.* A scope is named by the handle of
  its context, and the context holds each type as the value read when the
  scope was made. So one scope, made before and after its type hole is
  told, is two handles. Two places compare scopes by handle:
  - the equation, fixed here;
  - the unifier's hole for a hole (`unify.rs`, `solution_of`, `other.scope
    == entry.scope`). The cycles that remain (below) come through it.
  
  Of the cause: one comparison of scopes, by conversion of their
  variables' types, used at both places. Or contexts that hold each type
  as written, a mention of its hole, so that one scope is one handle.
- *In one order* the same equation meets every second value, so the same
  refusal can arise there. It was not measured there. That prototype's
  `Malformed` were traced to cycles, which come through the second place
  above.

**`unsettled`: with `pin`, `settling` goes.** `settling` answered no read
by head at a barrier while an equation runs on the class. With `pin`, a
head told later meets the value read, so the wait buys nothing. It cost a
walk of every task for each such read at each census. Measured with
`pin,scopes,unsettled`, the engine's order and seed 1:
- The verdicts are those of `pin,scopes` on both samples.
- No drawn order differs (130 and 137 lines).
- On the standing sample, over the base: barriers read 0.43 in total
  (median 0.94); the steps are 0.993, the barriers 1.001 and the bytes
  held 0.93. One definition takes 7 barriers where it took 4.

## Measurements

The samples are those of `one-order.md`, section 11. Each definition ran
in a process of its own, under `capped.py --seconds 60`, 4 GB. Each ran in
the engine's order and in orders drawn from seeds 1 and 2. The base is
`76cea29c` with no switch. "Stands" is the core's verdict for the
definition. `pin` alone ran in the engine's order only.

**The 129 `FedBack(Hole)`**:

| Row | Base | `pin` | `pin,scopes` | one order, level 2 |
|---|---|---|---|---|
| stands | 0 | 16 | **86** | 66 |
| counted apart | 0 | 7 | 16 | 14 |
| `Malformed` | 0 | 104 | 14 | 24 |
| `Mismatch` | 0 | 0 | 7 | 11 |
| `FedBack(Hole)` | 129 | 1 | 4 | 5 |
| other | 0 | 1 | 2 | 10 |

Today's elaborator stands on 69 of the 86 and refuses 17. Drawn orders:
260 lines; at the base, 26 differ from the engine's order, every one only
in which hole its fault names. With `pin,scopes`, none differs.

**The 119 that stand today**:
- 117 stand at the base and with `pin,scopes`. The same 2 are
  `Malformed` in both.
- None falls.
- No drawn order differs (274 lines in each).

Cost where both stand, `pin,scopes` over the base:

| Count | Median | 90% | Most | Total |
|---|---|---|---|---|
| engine steps | 1.00 | 1.00 | 1.20 | 1.001 |
| barriers | 1.00 | 1.00 | 1.00 | 1.000 |
| what barriers read | 1.00 | 1.00 | 1.03 | 1.000 |
| bytes held by the block | 1.00 | 1.00 | 1.05 | 1.000 |

The two above 1, `tuple_pattern_of_one_entry.lus` `three` (+64 steps) and
`shared_with_arithmetic.lus` `of_a_tuple` (+82): at the base the equation
refused two scopes there, in work that was given up. Now it compares
them, which is the conversion of their variables' types.

Barriers per block, in the base's engine order:

| Sample | Median | 90% | Most |
|---|---|---|---|
| standing | 3 | 11 | 4,349 |
| `FedBack(Hole)` | 5 | 14 | 43 |

A barrier reads 537 tasks and groups on average in the standing sample,
most of it one definition. A census walks every task of the block and,
for each read by head of a class with no head, every task again
(`settling`). That is the structure to replace, should barriers ever
cost:
- the reads that wait for a barrier kept in an index by class;
- the classes an equation runs on counted once per census.

With `pin,scopes` the `FedBack(Hole)` sample takes 6.6 times the steps of
the base and 4.1 times the barriers. That is the work the base skipped by
stopping at the fault, not a cost of the fixes.

**The programs:**
- `equality/deep_rows`: in both, `differ` is refused `Bound`. The heap is
  2,229,939,207 bytes at the base and 2,229,938,959 with the fixes; the
  steps (5,758) and barriers (20) are the same. One run of the base was
  killed past 4 GB by its footprint; two others ended at the heap above.
- `arithmetic/in_a_loop`: every definition stands in both. The steps
  (2,444), the barriers (63) and the heap (43.76 MB) are the same.

**The three elaboration tests** fail at the base and with `pin,scopes`
alike (23 of 26 pass):
- `what_is_no_pattern_waits_until_its_hole_is_told`
- `what_is_no_pattern_reads_through_every_hole_it_waited_on`
- `a_function_written_for_the_body_hole_is_the_whole_body`

They are about the unifier's waits, which neither fix touches; one order
passes them by reading what a hole holds.

## What still fails among the 129, by cause

| Count | Row | Cause |
|---|---|---|
| 16 | counted apart | forms the core does not write: a field through an address (5), a proof the checker is not shown (3), an or-pattern (2), a value the checker computes (2), a tuple pattern, a row on two paths, an index, a loop's written variables read after it; 3 of the 16 also hold the cycle below |
| 4 | `Malformed` | a cycle: a hole is told the mention of a decided hole, the decided hole's value mentions it back, and writing the frozen term never ends (`TooDeep`). In `not_above` these are the `_` body's node hole and its left-out hole. That is LUS3001 today. |
| 4 | `Malformed` | two scopes that differ in more than the types of their variables, still refused by the equation; two of them also hold two heads |
| 5 | `Malformed` | two different heads in one class, refused at the tell by the engine's own equality (`Unequal`, no refusal of the language); today stands on 3 |
| 2 | `Mismatch` | the equation refuses: the two values do not convert |
| 6 | `Mismatch` 5, `Hypothesis` 1 | an action refused (`Unanswered`), not traced further |
| 1 | `Malformed` | no root conflict written, not traced further |
| 4 | `FedBack(Hole)` | a binder left out (`LeftOut Binder`), frozen for a `SettledValue` read and moved by a step a later freeze let go: the same pattern as `pin`, for a read of the whole value |
| 1 | bounded | the run reaches its bound of steps |

The cycle comes through the unifier's hole for a hole. A hole told the
mention of a decided hole is not read through the decision, which is the
mention of the told hole itself. The fix of the cause is the occurs check
reading through decided holes, as `one-order.md` section 2 writes it for
told holes. It holds in both designs. The two heads are the engine's
equality, which the one-order design removes.

## What changes elsewhere

**The code:**
- `pin` changes what a freeze watches. In full, the class keeps the value
  read, and `settling` goes, measured above.
- `scopes` adds one comparison of scopes. For the cause it belongs in one
  function that the unifier uses too.

**The proof:** `Engine.v`'s `freeze` and `fault_now` stop counting a hole
read by head as a target of `FedBack`. `every_order_ends_alike` is
untouched: a decision still reads only the barrier's state. The
equation's law (`equation_law`) must still hold of `same_solutions` with
`scopes`: it compares at the first scope, by conversion, which is
symmetric. The model's search would need programs where a class read at a
barrier is told a second, converting value.

## The switches

`LUMINUS_BARRIER`, apart by commas:
- `pin`, `promised`, `unsettled` are read by `luminus_machine`;
- `scopes` is read by `luminus_checker`.

`LUMINUS_BARRIER_TRACE` writes the trace to standard error, and with the
value `reads` also each read at each barrier. `LUMINUS_BARRIER_BACKTRACE`
writes where each `Malformed` was made. The scripts that ran the samples
and compared the runs are in `barrier/`.
