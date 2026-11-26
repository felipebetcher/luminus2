# What is left before the switch

The switch: the compiler runs the new elaborator, checker and engine
alone, and `luminus_kernel` and `luminus_elaborator` are deleted. The new
compiler is done where it accepts the programs `language/` says are right
and refuses the others with the error it says (`RUST.md`, What a change is
checked against). Done means: the net `core` passes every test program, or
each that fails has its test fixed by the language; every library block
stands; and `check.sh` passes with the old crates gone.

## Where it stands

The net `core` (`python3 -I compiler/core.py run [folder/]`) runs the new
pipeline alone against the tests' marks, and prints how many of the
library's blocks stand. It is the one measure of what is left; a wave
starts and ends with it, by `core.py count` and `core.py compare`. The
library is checked once for a build and kept, and the count of a commit
is kept for every worktree. `literals/computed.lus` alone passes 4 GB, so
a count runs it apart.

At b38c3a96 (`core.py count`): 18 of 389 programs pass, and 241 of the
library's 1,175 blocks stand. The head key, not yet landed, takes the
programs to 36.

## How the plan works

**Areas.** The work is split by area, below, each with its backlog. An
area owns its files, so sessions in different areas do not meet.

**Waves.** A wave is a fixed set of at most three tasks, chosen when it
starts and shown to the user. It ends when those tasks end; nothing is
added to it while it runs. At its end the net `core` is counted again,
each backlog is ranked by how many programs and library blocks its items
hold, and the next wave is chosen from the top.

**A task** is a closed brief: what to do, its check stated at the start,
and a new session for it. A session that ends takes on only the
continuation of its own task.

**What a session finds** goes, by its area, into that area's backlog
here. It does not become work at once, but where:
- it blocks the session's own task: the session handles it inside the
  task;
- it is grave, breaking the machine or the engine's guarantee for every
  program: it is fixed at once.

**Every task is checked the same way:**
- the net `core` and the library's blocks that stand, before and after:
  the kept count of the base and the count of the commit (`core.py
  compare`), once, when the task is done. While it is worked on, only
  the programs and the library's blocks it concerns are run (`core.py
  run PROGRAM`, `core.py run definition=NAME`); a fix is not followed by
  a count of the whole net;
- every moved verdict, either way, read against `language/`;
- the engine's two order checks on, with seeds 1 to 8 on the definitions
  concerned;
- the structure test, the unit tests, `fmt` and `clippy`;
- the limits of `RUST.md`, Checks.

## Wave 1, running

It ends when these land:
1. **Heads:** landing now. `fix/heads-hold-structure`, rebased on
   a6b4016b as 53f01b08: programs that pass go from 18 to 44, none that
   passed fails, and the library's blocks from 241 to 345. A hole's own
   head keeps a level site of its own (`theory.md`, Universes); `asks`
   ended once the rule of `tokens.md` was written: a premise whose goal
   is one before it on its path is LUS2001 (`repeats_a_goal`, goals
   compared with level facts set aside). A `Natural` literal is written
   at the `Natural`'s mention, so the engine reads it as successors:
   seven programs that failed before now reach the cap or their limit
   (`arithmetic/views`, `literals/{contradiction,
   float_keyed_precision, floats, numbers}`, `memory/no_layout`,
   `computation/numbers`). A literal as a leaf to the engine is a task
   of wave 2.
2. **Termination:** done (753b730b). Measures inferred moved to D: they
   wait on `Less` (E, row 16).
3. **Trait blocks:** the cause found and fixed, not landed. A term that
   mentions a hole in place was a second value of the hole, so their
   classes never joined (the model's law: a value whose shape is a hole
   is the hole's value); `World::solved` now stores it as the hole
   (44cb2ef4 on `fix/core-trait-blocks`; 368a3aa6 on the head key). The
   library goes from 241 to 279 blocks alone, from 345 to 470 on the
   head key, and no program moves between pass and fail. It lands after
   the head key, on it: wave 2, task 1. `Order` still reaches the step
   bound.
4. **Tools:** done (8a39cddd): the library checked once and kept, a count
   per commit kept for every worktree, `core.py`.

5. **A step's cost:** done (b38c3a96). On the library a step costs
   6.1×10^4 instructions where it cost 2.4×10^5, the steps the same; the
   library takes 1.1×10^11, and the cost per step grows 3.4× from the
   smallest runs to the largest, where it grew 15×. What is left is in H.

## The areas and their backlogs

### A. The engine and its model

- two runs of one `Decide` read a hole's settled value at one barrier
  (`concurrency/orders` `released`);
- `tokens/meetings` `read_back` ends by the order, at the base too;
- a choice taken at a barrier ahead of a read that would tell its hole
  (an early default): its barrier order in `Engine.v` and the search
  first. The comparison's case is fixed by its operand order (309ac4e8);
  the general case is not;
- the search's well-formedness broken where a hole is read settled beside
  a choice whose trial takes the block's tasks
  (`one_action_open_in_two_trials.program`);
- the engine orders two actions within one kind only, where the model's
  order is total;
- the index of readers files a task that reads a class under another
  class too, where a member names a hole whose value lies there; one key
  for each class moved a block of the library from 16,826 to 16,654
  steps. Whether the model means those keys is open;
- proofs stated and checked by the search, not proved:
  `closed_at_barrier`, `rises_at_barrier`, the case of `alike_steps_alike`
  for reads of a freeze; removed to be re-proved: `rises_head_of_holds`.

### B. Heads and equality (`luminus_checker/src/holes.rs`)

- names beside the type: `syntax.md` compares types up to the names of
  their fields, and the root `CLAUDE.md` keeps a name beside the
  structure; the head key keeps names, so types that differ only in names
  are refused (`pairs`, `first_down`, `on_functions`);
- a given default is still a part of a head (`syntax.md`: no part of the
  type);
- eta: a value of a type with one form (a tuple, a record of one
  constructor, a type of one value) needs a shape keyed by its type, as
  a proof already has; `eta.lus` lines 25 to 61 fail, and on the head key
  with the trait fix its guard panics there;
- `same_solutions` compares two heads only where they differ, so two
  alike heads written at two scopes of one depth are refused (`o1c`, one
  `cast` lambda as a field's default); `Order` meets it next;
- with the trait fix on the head key, a class may settle at a hole, which
  five unit tests of `luminus_elaboration` (their `told`) cannot read;

### C. The elaborator's mechanics: holes that stay open

- any local function in a body fails to settle (`TooDeep`: a hole's
  solution leads back to itself); it blocks local join points;
- a `ghost Type` function with a `match` ends stuck on two node holes in
  a branch (`prelude.lus` `AllFull`);
- a `match` on a decision (`match k < n {…}`) is `Malformed` with two
  typed operands, and `c = 0 < n; match c {…}` is `Hypothesis`;
- a block after a statement (`y = t; { y.b }`) is stuck;
- a left-out binder stuck in unification (`loops/carried` `read_after`);
- a written variable read at a loop's end after a write in its body;
- 49 programs report a LUS2001 no mark asks for, since the head key let
  them past the library: conversions the language accepts (`i: u64 =
  0` in `computation/pairs`, `loops/measure`, `memory/arrays`);
- `repeats_a_goal` compares a goal with those up its path, and waits on
  any hole they hold: a hole only the goal's own application tells would
  wait for ever. Believed to arise only in chains that never end, not
  shown;
- the families the net shows after the fixes above: `Mismatch`, refused
  at no member, past the step bound, `NewValueInside`. Traced from the
  net's count, not the census's.

### D. Termination and join points

- local join points (`self_of_a_local_function`, `nodes`, `order`), once
  C's `TooDeep` is fixed;
- measures inferred (`values.md`, How it ends, rule 2), after `Less` as
  a value and applied (E, row 16), `Order` (wave 1) and the machine
  numbers stand: every fuel is `Accessible(Less, n)`, which the core
  cannot write yet. The design the termination session proposes: a
  single recursion is a join point with a fuel binder whose type the
  roles write, each call passing `fuel.below(m', _)` with its proof a
  decided hole; a cycle gets members each the definition with a fuel;
  the measure is chosen among rule 2's candidates as a choice of the
  last stage, and LUS5005 comes once none goes down. A member calling
  one of its cycle that holds what may not end is said apart.

### E. Constructions not written

The census (`unwritten.md` on `origin/research/unwritten-forms`) gives
each row's files and a small case:
- tokens: one call's ordering, a path's other result fields, building,
  opening and moving a token, a token spent earlier in its own
  statement; a type's one value (stage 2), which `loaded` waits on;
- what reads memory (row 3), after tokens;
- the machine operators (row 8), once the word types stand: in place
  where nothing runs; bound in front of their statement where code runs
  needs a design first;
- rules of computation: the core's frame states none, so none is in
  force (`memory/address_laws.lus` line 3, `at_offset(a, 0, count = n)
  = a`), nor one of another module where its head is seen
  (`modules/rules`);
- `decide` (4) with the goal not decided (17);
- arrays (7) with `constant` values (9);
- a sort at a level no site writes (11) with what unification cannot
  write back (13);
- a `type` inside a term (12), a constructor read against its type (14),
  a function of an operation (16);
- a some-type (1), the or-pattern in a binding, a mark on `_` (18);
- loops: a jump to an outer loop, a call of a loop that comes back where
  nothing runs, a value a statement drops at an end that takes none;
- the forms no sample met, as the net shows them.

### F. Diagnostics and the tests

- a code for each fault the language gives one; the faults with none yet
  are listed by the net (`said.rs`, `code_of`);
- data fields in diagnostics, which marks name (`expected="…"`);
- places: LUS5003 at the definition's statement where the marks name the
  mention; LUS2001 at a binder's type where the mark names the line after
  (`termination/fuel.lus`), LUS5001 at the member where the mark names the
  mention, LUS2014 and LUS2006 at the enclosing definition, LUS2034 at
  the branch where the tests mark the `match`;
- a choice's refusal inside a nested trial is lost, and the block ends
  stuck, said at no member (`asks`);
- stuck holes said at no member where they have a node (LUS2002,
  `faults.rs` `refusal_of`);
- a binder resting on an instance whose type failed, said as unwritten
  where it rests on the library;
- annotations against `language/`: `elaboration/attribute_role.lus` line
  6 lacks LUS2017; `judgments/objective_errors.lus` line 13 and
  `judgments/splits_errors.lus` line 7 write `Array(Token(.Zero), 2)`,
  LUS2019 by `theory.md`, and should take a tuple of tokens; `memory.md`'s
  "the class of `T`" should say `free` or `linear`.

### G. The switch

- a literal is unary to the engine: `literals/computed.lus` passes 4 GB
  alone, and since the head key six more programs do or pass their
  limit (`memory/no_layout.lus` writes `Array(u64, 2^62)`, and the
  store's `reaches` walks its successors). `costs.md` has the plan: a
  literal a leaf to the engine, the successor view in the unifier
  alone, as Lean's offset rule; The rest of the net holds about
  1 GB in one process;
- what the core still does not state of its own blocks: `type`s nothing
  binds, the C symbols of externals (LUS6006);
- the CLI runs the new pipeline, blocks as the unit of its pool;
- `luminus_names` stops depending on `luminus_kernel`, and the old
  elaborator's table of operation roles goes;
- the six calls across the checker's features the structure test lists;
- `luminus_kernel` and `luminus_elaborator` deleted, `check.sh` whole on
  the new pipeline alone.

### H. Cost, after the switch

- the census reads the whole block at each step where no task can go
  on, about one in twenty on `Order` (63 tasks, 25 groups and 725
  equations each); kept up to date it would read the groups a step
  changed, which needs a hook at every write it reads and a check
  against the whole census;
- `waits_on` builds a class's members anew at each class it reads
  (`Store::class_members`), which the head key makes larger;
- the language's rules run in a step (`take_up`): 27% of the library;
- the checker's conversion in `equality/deep_rows.lus`: 4,715 steps of
  2.9×10^7 instructions each (`Comparing::plain_*`);

- a question that needs no wait as a call in its asker: about 11% of
  instructions; needs `Engine.v`'s `step_task` first;
- an explanation kept in the first run: 31 to 45% of steps;
- values interned as they are made.

### I. Tools

- a filter of the net is a prefix of names, so `traits/` also takes
  `zz_traits/`;
- the net `core` draws no order from a seed: every task's check runs
  seeds 1 to 8, and only the net `measure`, which runs the old compiler,
  takes them, so each session switches it in by hand;
- a push that carries a `.v` change builds the proofs in the hook, heavy
  beside other sessions.

## The waves after the first

Each wave is confirmed at the end of the one before by the count: a task
moves up or down with how much its backlog holds. The expected waves:

**Wave 2, holes that stay open, tokens and diagnostics.**
0. B: the trait fix landed on the head key, with eta, `same_solutions`
   and the five tests it leaves (B above); then `Order`.
1. C: holes that stay open, from the smallest case of each: local
   functions (`TooDeep`), `AllFull`, a `match` on a decision, a block
   after a statement, the left-out binder; then the families the count
   shows largest (`Mismatch`, refused at no member).
2. E: what is left of tokens and a type's one value, then what reads
   memory (row 3).
3. F: diagnostics and the annotations, so the net counts a right
   verdict as a pass.

**Wave 3, the deciders, numbers and the engine.**
1. E: `decide` (4) with the goal not decided (17).
2. E: arrays (7), `constant` values (9) and the machine operators (8).
3. A: the engine's order and the proofs left open.

**Wave 4, the rows left and names.**
1. E: a sort at a level no site writes (11) with what unification cannot
   write back (13); a `type` inside a term (12), a constructor read
   against its type (14), a function of an operation (16).
2. E: a some-type (1), the or-pattern, a mark on `_` (18), the loops
   left, a rule of another module, the forms no sample met.
3. B: names beside the type and a default out of the head; D: the local
   join points.

**Wave 5, the switch.**
1. G: the library within the cap, and what the core does not state yet.
2. G: the CLI on the new pipeline with blocks as the unit of its pool,
   `luminus_names` without the kernel, the six calls across features.
3. G, after 1 and 2: the old crates deleted and `check.sh` whole.

**After the switch:** H, I, the review, and the round closed.
