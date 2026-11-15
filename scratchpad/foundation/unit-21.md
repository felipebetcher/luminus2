# Unit 21: atomic regions

The replay of the count's log as one engine over the paths with analyses
that each own their state (`s1 f6`), and the atomic region as one more
analysis: LUS4024, LUS4029, and the orders as propositions so that
LUS4026 goes (`plan.md`, 21).

## Step 1: the engine, a move that changes no answer

`count.rs` keeps the log and the `Check` methods that write it, which
other units call. The replay leaves it for `rules/replay.rs` (the
engine) and one module per analysis under `rules/replay/`.

**The engine** (`Paths`) is where the replay stands, which every analysis
reads and none writes:

- the positions and the statements in front (`Entered`, `fronts`,
  `begun`), each `At` found as today (`held_position`);
- the scope: each binder bound, with how it is held, the functions
  around it and whether it ended its path (`ends`); a use is resolved
  there once, through the fields read and the refinements in force
  (`through_refined`), to a binder, a path and the position below;
- the functions around (tracked, checked, run by the checker, join
  point) and the `match`es whose branches run (how many returned);
- whether control reaches here (`never_returns`, `Unreached`, join
  points that never end);
- the outermost constant standing, and the refinements of the branch.

It drives the splices as today and calls each analysis at fixed hooks:
a position entered or left, a binder bound, a use, a call, a function
begun or ended, a `match`'s branches begun, a branch begun or ended,
the branches ended, and the events that only one analysis reads.

**The analyses**, each its own state and its own join at a `match`:

- `uses.rs`, the count: slots of fields, the trail, the scope's end,
  the subject given back. UsedTwice, NeverUsed, BranchesDisagree,
  Copied, ErasedUsed, TokenWhereValueRuns, Captured, JoinCaptured,
  JoinNotCalled, PartLeft.
- `closed.rs`, what the checker computes: the open parts met, whether
  each part and binder is closed, the end of a constant standing
  (`constant_whole`) and whether the path is decided (`path_decided`).
  NotClosed, UndecidedPath, Stuck, CheckerMemoryEscapes.
- `runs.rs`, what runs: the reasons of actions and the members they are
  of, what leans, what may not end, a call or a mention where nothing
  runs, and a `match` that looks at a value not in the program
  (`taken`, the `match` out of the program). NoTermWhereNothingRuns,
  ErasedFunctionRuns, MayNotEndErased, NothingToLookAt.

What units 9, 5, 37 and 12 added each finds its place: `path_decided`
and `compiled_here` in `closed.rs` (the second stays in the log, as it
is asked while writing); `Given::TrackedBinder` in the engine's
`held_position`, one reading for every analysis; `through_refined` in the
engine's resolution of a use; the `Framed` kinds in the engine's frames
(`Loop` and `Label` keep the path of the function around, `Function`
starts one).

**What established checkers do, and what was weighed.**

- rustc's borrow checker was three dataflow analyses (`Borrows`,
  `MaybeUninitializedPlaces`, `EverInitializedPlaces`), each with its
  own engine and its own fixpoint over the MIR, then one visit that read
  the three results together. Since 2024 it runs them as one analysis
  over a tuple of their states (`BorrowckDomain`), one walk that each
  rule reads. Clang's `-Wuninitialized` and its dataflow framework run a
  walk per analysis. Idris 2 checks linearity in a pass of its own
  (`LinearCheck`), a second walk over the term.
- A walk per rule pays the engine again for each: the positions, the
  scope and how each binder is held, which costs a class query of its
  type (`class.rs`). That is most of the work of the replay, and it is
  the same for every rule. A fixpoint per analysis, as rustc's engine
  runs, is not needed here: a loop is a join point whose binders the
  rules state, so the log is one path tree, and a `match` joins its
  branches once, at its end.
- So one engine, walked once, and each analysis its own state and its
  own join, called at hooks (`Analysis`): what rustc arrived at, and
  what the old replay had in one struct with no owner per field. Against
  it: a hook is a call through `dyn` for each analysis at each event,
  four calls where there was one `match` arm, each O(1) beside the class
  queries the engine makes once for all.
- Cost: O(1) for each event in the engine and in each hook, beside what
  an analysis states of its own (a class at a bind, the cells of a
  sequential invariant at an instruction). Space: the positions open,
  one binder for each local bound, and each analysis's own, which it
  states at the top of its module.

Unit 4 left an operator of the oracle's mutants that targets the excuse
of an ended path: it is written on the engine's `never_returns`, the one
place the excuse is read.

## Step 2: the atomic region, `region.rs`

**What the kernel reads.** Two new `Known`, stated by role and checked
for shape as every `Known` is:

- `Known::Opened { kind: u8 }`: `Opened` of `invariant.lus`
  (`#[role(Opened)]`), a declared former to a `tracked` sort whose
  binder at `kind` is of a `type` of three constructors, in the order
  `.Atomic`, `.Local(thread)`, `.Sequential(cells)`, the last of one
  field, a `List` of addresses.
- `Known::Instruction(Instruction)`: a declared function that runs,
  one instruction of the target. `Instruction::Atomic` for `load`,
  `store`, `compare_exchange`, `read_modify_write`, `fence`,
  `rise_load`, `rise_store`; `Instruction::Sequential { at }` for the
  four sequential instructions, `at` the position of the binder of the
  address; `Instruction::Value` for an operation on values that
  touches no memory and no token, the fixed-integer operations that
  have a role today (`fixed_integer_sum` and the rest). The backend's
  table of instructions (`compilation.md`, Declared functions) is the
  same statement, so unit 56 reads it and adds the instructions with no
  role yet.

**The log.** `Event::Call` is logged for every call whose callee runs,
with the instruction it is and, for a sequential one, the value of its
address. A call of a label whose entry is walked is a jump to the rest
of its sequence, and no call that runs (`Check::jumps_to`). A cut and a
mend of an access are logged as tracked: they give a new value and emit
no code.

**The analysis.** It keeps the `Opened`s held on the path, each with its
kind read where it is bound (a kind not known is `.Atomic`), and one
instruction spent for all of them together. From a binder of an
`Opened` that is not `.Local` to its use:

- a call that runs is LUS4024, unless it is an instruction: `Value`
  costs nothing, `Atomic` and `Sequential` spend the one instruction, a
  second is LUS4024;
- under a `.Sequential(cells)`, the instruction is sequential and its
  address is one of `cells` by reduction, for each such `Opened` held,
  else LUS4029;
- a loop (`Framed::Loop`) is LUS4024; a function written there is a
  value and opens a region of its own; a label's rest goes on in it;
- a `match` on a value in the program, tracked and erased calls,
  constructors and everything else that is no call costs nothing.

At a `match` each branch starts from the state where the branches
began; the instruction is spent after it where any returning branch
spent it.

**Only tracked functions pass one on.** The type of a declaration (a
definition or an `external`) that is a function that runs, one of whose
binders in the program or whose result holds an `Opened` by the walk of
a type, is LUS4024 (`declared_class`, `Obligation::NoOpened`). The walk's
property is the one that finds the mark of a cell in the frame, made
general: `Holds(Sought::Frame | Sought::Opened)`. It is asked of
declarations and not of every function type, since the function of a
join point carries what is in scope, an `Opened` among it, and a label
is no function passed anything. An `Opened` given where it runs, as to a
binder `X` of a function that runs at `X = Opened(..)`, or to a lambda,
is LUS4024 at the use.

**What is left out of `Instruction::Value`.** The operations with no
role yet (`and`, `or`, `xor`, the shifts, the float operations other
than the four with roles) are refused under an atomic region until the
table of instructions states them (unit 56). A key passed through to an
instruction cannot fill its order's proposition: the function that
passes it takes that proposition as a binder of its own.

## Step 3: the library, the orders, the model

- `atomic.lus`: the roles of the instructions; `LoadOrder`,
  `StoreOrder`, `FailureOrder` and `RiseStoreOrder`, each a proposition
  that computes on the key, taken by `load`, `rise_load`, `store`,
  `compare_exchange` (its `failure`) and `rise_store` after their order.
  `success`, `read_modify_write` and `fence` admit any order, as C11
  does: a fence at `.Relaxed` is no step, and the model proves a fence
  at each of the five.
- `invariant.lus`: `#[role(Opened)]`.
- `tests/std`: `invariant.lus` and `atomic.lus` as the library writes
  them, but what the compiler does not read yet (`tests/CLAUDE.md`).
- `model/`: no lemma changes. Each lemma takes the order of the machine
  the README's table of orders gives, so the new proposition is read as
  its premise on that order (`Relaxed ⊑ o`, `writes_at o = AcqRel`); the
  README says so, and the table gains `rise_load` and `rise_store`.
- LUS4026 goes from `code.rs` and the text.

**Which code a failed order is: LUS3001.** The hole's type computes to
`Empty` at that key, and `Empty` is a goal of decided arithmetic
(`proofs.md`, Goals: "A goal that is no goal form is computed, one call
at a time, until it is one"). A goal no procedure answers is the error
of the procedure it asks (Failure), so LUS3001, as
`concurrency.md`, Orders already says and the compiler already gives
(`orders_hole.lus` is marked LUS3002 against both).

## Where it stands

- Step 1: `168c822`, `46ca8d9`, asked of the queue.
- Step 2 and the library half of step 3: built, the three rows pass
  (`tests/concurrency/`). The model's lemmas are owed.

## Rows

- a5.28: `atomic_invariant.lus`, into `tests/concurrency/`.
- a5.29: a `.Sequential(cells)` invariant using a load of `atomic.lus`
  and a sequential load at an address not in `cells`, LUS4029.
- a5.35: `orders_hole.lus` against the library's `LoadOrder`, LUS3001.

## Shapes others call

- The engine and the `Analysis` hooks (`rules/replay.rs`): units 12 (what
  may not end), 19 (LUS4028), 40 (captures) and 44 add an analysis.
- `Known::Instruction`: unit 56's table of instructions.
- `Known::Opened`: unit 19's `NoMask` and `of_thread`.
