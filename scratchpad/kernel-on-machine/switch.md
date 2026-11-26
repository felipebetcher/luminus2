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
is kept for every worktree.

At 6ceac23d, the end of wave 1 (`core.py count`, kept as da861a27, the
same code): 44 of 389 programs pass, and 345 of the library's 1,175
blocks stand. At b38c3a96 it was 18 and 241. The programs that fail, each
counted once for each way (a program may fail several ways):

| Programs | Way | Area |
|---|---|---|
| 94, and 19 by the library | an operator whose trait is not played | B |
| 88, and 26 by the library | stopped: refused at no member | F, C |
| 67 | LUS2001 reported where no mark asks | C, E |
| 55 | LUS2001 marked and not reported | F |
| 33 | `Malformed` | C |
| 29 | LUS3001 marked and not reported | F |
| 27 by the library | a form whose role is not played | E |
| 23 | LUS2002 marked and not reported | F |
| 18 | a token with no candidate | E |
| 10 by the library | bounded | H |
| 8 | past the cap | G |

Failing one way alone: refused at no member 17, an operator not played
15, past the cap 8, an unasked LUS2001 8.

At db7ae771 (wave 2, task 3): 55 programs pass, the library as before.
The rules of computation in force are read by the core, and a default
decides only in its trial. 35 programs report a LUS2001 no mark asks
for; 22 of them miss a marked one, almost all the same error said at the
signature (F, places). The rest are in C (a hole a `match` refines) and E
(casts along an `Equal`, a word read by its view).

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
- the engine's two order checks on, and the programs and the library's
  blocks concerned in seeds 1 to 8 (`core.py run PROGRAM
  definition=NAME seeds=1,2,3,4,5,6,7,8`): every order says what the
  engine's says;
- the structure test, the unit tests, `fmt` and `clippy`;
- the limits of `RUST.md`, Checks.

## Wave 2, running

Chosen from the count at 6ceac23d; each a new session.
1. **B, the traits on the head key.** The trait fix (44cb2ef4 on
   `fix/core-trait-blocks`, 368a3aa6 on the head key: a term that
   mentions a hole in place is the hole, the model's law) landed on the
   head key, with what it leaves in B: eta, `same_solutions`, the five
   unit tests; then `Order`. On the head key it takes the library from
   345 blocks to 470, and moves no program alone: 94 programs and 19
   library ways wait on an operator whose trait is not played.
2. **F and C, every refusal said at the member it refuses.** 88 programs
   and 26 library ways end stuck and refused at no member; 17 fail so
   alone. From the smallest case of each kind, the lost refusal of a
   nested trial (`asks`) among them.
3. **C and E, the LUS2001 no mark asks for.** 67 programs; in those read,
   the language accepts the conversion (`i: u64 = 0`, `not(not(not(b)))`
   against `not(b)`). To test: whether the core states and applies the
   rules of computation the language gives (`memory/address_laws.lus`
   line 3, E), or the conversion lacks another view.

Task 1 landed at fd1258c4: the trait fix (d6f63702), a value of a type
with eta or one value compared whole (d86543c0), the equation over two
scopes of one depth (2e239eaf), and a function inside a term that checks
its signature as a type (aefab788). `Order` and every trait of an
operator stand: 67 of 389 programs pass (56 at fb4a1c2e), and 529 blocks
stand (345). The 94 programs and the library's ways that waited on an
operator not played now wait on an instance whose type failed: 77, and
12 by the library. What stops the instances is in E (one constructor)
and C (a refined match), below.

Task 2 landed at 2ba8494f: every root of a refused block is said as a
fault of a member, so no block ends refused at no member; 45 of 389
programs pass and 345 blocks stand. What those programs show now is in
C, and the refusal a nested trial loses in A and F.

Wave 1 landed: the head key (6ceac23d), termination (753b730b), the
tools (8a39cddd, a6b4016b) and a step's cost (b38c3a96); the trait fix
waits as task 1 above.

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
- `actions/function_values.lus` panics in seeds 6 and 8, where the
  engine's order does not: "block 0 ends apart running and explaining:
  its verdict reads the order" (`core.py run actions/function_values.lus
  seeds=6`);
- a trial that failed hands no conflict to the group above it
  (`Engine.v`, `own_step`: `is_failed h` ends it `TakenBack` before the
  branch that meets `Unanswered a` there), and a conflict met in a trial
  is not kept (`met_conflict`, `explained`): a choice's refusal two trials
  down reaches no root, and the block is said stuck on the outer hole
  (F, `traits/instance_errors.lus` `asks`). A trial's `Unanswered` and a
  stuck group also come with no place (`[]`, `after_conflicts`); the
  world reads one off what met (`faults.rs`), and off no action;
- the guard of the head key (`check_refused_at_once`) takes an
  equation's task that ended for one that accepted, where it ended
  refused at a member and not at the group (`eta.lus` `of_chain`, which
  ends `Malformed`);
- a wait added to the reference of a variable (a read of its binder's
  decided type) makes `congruence_with`, `part_of_valid_is_valid` and
  `update` refuse (`TakenBack`) in the engine's order alone; the run that
  explains and eight drawn orders stand. The early default above is the
  likely cause, not shown;
- proofs stated and checked by the search, not proved:
  `closed_at_barrier`, `rises_at_barrier`, the case of `alike_steps_alike`
  for reads of a freeze; removed to be re-proved: `rises_head_of_holds`;
- a trial is kept once its run answers (`stability.rs`, own step 4), with
  the work it posted that waits on a read only a barrier answers: what
  that work meets is met in the frame, where a refusal is the block's. A
  choice that compares a hole with what it would tell posts a `Unify`
  that may wait so. The defaults read the hole's settled value in their
  own run first, so the `Unify` reads it frozen in the trial
  (`read_at_the_barrier`); the table's choice (`FromTable`,
  `require(converts)`) does not yet. Whether the model should keep such a
  trial only once its barrier reads are answered is open.

### B. Heads and equality (`luminus_checker/src/holes.rs`)

- names beside the type: `syntax.md` compares types up to the names of
  their fields, and the root `CLAUDE.md` keeps a name beside the
  structure; the head key keeps names, so types that differ only in names
  are refused (`pairs`, `first_down`, `on_functions`);
- a given default is still a part of a head (`syntax.md`: no part of the
  type);
- eta, two values of a type of one value that are no constructor's
  (`a`, `b: Unit`, `eta.lus` lines 41, 42 and 44): two heads of two keys,
  which the language takes as one, so the guard panics. Only the
  variable's type says so, and in a scope it is a decided hole. A
  reference that reads its binder's written type through the decided
  holes tells the variable whole and passes them, but its waits move the
  engine's order: `congruence_with`, `part_of_valid_is_valid` and
  `update` then refuse in that order alone (A). A tuple, a constructor of
  a record with eta, a call of a member of such a type and an argument at
  a binder of one are compared whole already (d86543c0);
- `eta.lus` `of_pattern` (line 36): `.(x, y) = p` then `IsPoint(.(x, y))`
  against `IsPoint(p)` is refused (LUS2001), at the base too;
- two values of a record that holds itself (`Chain`, `eta.lus` lines 60
  and 61) end `Malformed`, where the language says LUS2001; the guard
  takes the equation's task that ended so for one that accepted (A);
- `operators/not_not_word.lus` line 3 panics in the engine's check of the
  head key: in the `.No` branch of `match a != b` on two `u8`, a variable
  and `natural(_, b)` are two heads the equation takes as one. Reached
  since a literal's default no longer fails first;

### C. The elaborator's mechanics: holes that stay open

- any local function in a body fails to settle (`TooDeep`: a hole's
  solution leads back to itself); it blocks local join points;
- a `ghost Type` function with a `match` ends stuck on two node holes in
  a branch (`prelude.lus` `AllFull`);
- a `match` on a decision (`match k < n {…}`) is `Malformed` with two
  typed operands, and `c = 0 < n; match c {…}` is `Hypothesis`;
- a block after a statement (`y = t; { y.b }`) is stuck;
- a lambda given as a default with a binder of no type
  (`function (f: function (a: Natural) -> Natural = function (a) { a })`):
  the binder's type is never told from the type expected, and the block
  ends stuck on it;
- a call of the definition in work in a branch, at the type its result
  converts with under the branch's refinement:
  `step(a1, b1, self(a1, b1))` in `.Successor(b1)` of `match b`, inside
  `.Successor(a1)` of `match a`, against `Comparison(Lt(a, b), a == b,
  Lt(b, a))`, is LUS2001. One of what stops `decide_order_of_natural`,
  and so `order_of_natural`;
- a left-out binder stuck in unification (`loops/carried` `read_after`);
- a written variable read at a loop's end after a write in its body;
- a mismatch with a hole a `match` on an index refines, in the branch
  (`found=.Successor(…)`, `expected=` the hole): `inductive/indices`,
  `inductive/index_problems`, `termination/self_left_out`,
  `loops/may_not_end` line 83, `equality/default_branch`,
  `matching/refinement_errors` line 13; LUS2001 no mark asks for;
- a block that answers and freezes nothing (`levels/lowest.lus` line 23,
  a binder `k: Keep(T)` of a `lowest` sort over a `T: tracked Type` of
  the block), and a `linear` record read by its fields in a branch, stuck
  (`memory/records_branch.lus` line 5): each reached since a literal's
  default no longer fails first;
- `repeats_a_goal` compares a goal with those up its path, and waits on
  any hole they hold: a hole only the goal's own application tells would
  wait for ever. Believed to arise only in chains that never end, not
  shown;
- the families the net shows after the fixes above: `Mismatch`, past the
  step bound, `NewValueInside`. Traced from the net's count, not the
  census's;
- what the programs once refused at no member show, each said at its
  place since 2ba8494f (112 lines of the count):
  - LUS2002 where no mark asks, 43 programs: a block as a value after
    statements (`elaboration/bindings` 46, `checked_only_parts`); a
    `function (C) { … }` with a binder of no type, as a field or an
    argument (`elaboration/function_fields` 25, `propositions/irrelevance`
    39); the result of a constructor of an indexed type (`Self(.On)` in
    `tokens/build_indexed` 7, `equality/casts_of_constructors` 5); a part of
    a tuple after `.Reflexivity` (`matching/pattern_after_woken` 8,
    `meetings/recursion_through_unknowns` 23);
  - LUS2002 in the library, 24 programs: the `match` of `contents`,
    `content_at` and `replicate`, and the `.Nil` branch of `AllFull`, each
    a recursive function with `T: Type = _`
    (`core.py run definition=contents`);
  - a binder left out that unification leaves open, 37 programs and 2 by
    the library: among them a function defined by `match` that
    unification does not invert (`elaboration/unify_inverts` 7), a cast's
    `Family` (`equality/casts_between_sorts` 12), a lambda's binders
    (`tokens/open_arguments` 25);
  - a `_` that unification leaves open, 15: a goal decided by cases on an
    array's cells (`memory/array_cases` 8) and the other deciders (E);
  - a block with no value at a type of no one value, 4.

### D. Termination and join points

- local join points (`self_of_a_local_function`, `nodes`, `order`), once
  C's `TooDeep` is fixed;
- measures inferred (`values.md`, How it ends, rule 2), after `Less` as
  a value and applied (E, row 16), `Order` (wave 2) and the machine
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
- the decisions of a hole by its type (`proofs.md`, Decided holes): **one
  value** and **one constructor**, a hole whose type is a `type` of one
  constructor being that constructor with each field a hole. A left-out
  proof whose type computes to `Unit` stays stuck (`.Less` at
  `NaturalLess(.Zero, .Successor(b1))`). With C's refined call it stops
  `decide_order_of_natural`, so `order_of_natural` fails and every `<`
  and `<=` at a `Natural` is an instance whose type failed. The
  instances of the library that fail at fd1258c4: the orders, additions,
  subtractions, multiplications and divisions of fixed integers, floats,
  parts and rationals; `order_of_natural`, `order_of_integer`;
  `plain_of_*`, `no_mask_of_*`, `splits_of_*`, `view_of_fixed_integer`,
  `objective_of_allocation`, `array_of_plain_is_plain`;
- what reads memory (row 3), after tokens;
- the machine operators (row 8), once the word types stand: in place
  where nothing runs; bound in front of their statement where code runs
  needs a design first;
- the casts the checker writes along an `Equal` in scope
  (`proofs.md`, Equal types): `Vector(T, n)` where `Vector(T, m)` is
  asked with `same: Equal(n, m)` is LUS2001 (`equality/casts_*`,
  `equality/equal_types`, `equality/decided_at_its_type`);
- a word read by its view: an `Equal` of two words converts with the
  `Equal` of their numbers (`theory.md`, the row of `Equal`), and a word
  stands where its number is asked (`values.md`, Propositions over
  numbers): `equality/integers`, `operators/nothing_runs`,
  `operators/propositions` lines 46 to 50, LUS2001;
- a rule of computation with a condition, read by the decided procedures
  alone: the names give the core only the rules conversion reads;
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
- a root that is two values of two keys the store refused at once
  (`Met::Unequal` with no refusal) is said `Malformed` (`faults.rs`),
  where the language says LUS2001: `eta.lus` `two_points`,
  `equality/casts_dependent` lines 9 and 14 (`n` against `k`);
- places: LUS5003 at the definition's statement where the marks name the
  mention; LUS2001 at the signature's type, or a binder's, where a body
  does not check against it and the mark names the body (`errors.md`: the
  first error the definition's steps meet in the order of the source):
  a `Unify`'s conflict stands at the hole at its heads first in the
  source (`unify.rs`, `met_at`), the signature's. It is 19 of the 23
  programs that report a LUS2001 and miss a marked one (`computation/order`,
  `termination/fuel`, `matching/waiting_errors`, …); LUS5001 at the member where the mark names the
  mention, LUS2014 and LUS2006 at the enclosing definition, LUS2034 at
  the branch where the tests mark the `match`;
- a choice's refusal inside a nested trial is lost: the block ends stuck
  on the hole the outer choice was for, said as that hole left open
  (`traits/instance_errors.lus` `asks`, LUS2001 marked: the inner
  `FromTable` refuses `GoalRepeated`). The engine's part is in A;
- two different numbers met in one class (`Equal(T = Natural, 7, 8) =
  .Reflexivity`, at the top level or in a body) are `Malformed` at no
  member, where the language gives LUS2001 (`faults.rs`, `refusal_of`):
  `equality/integers_errors.lus` line 10, which a literal's default
  wrongly refused with LUS2001 before;
- a binder resting on an instance whose type failed, said as unwritten
  where it rests on the library;
- annotations against `language/`: `elaboration/attribute_role.lus` line
  6 lacks LUS2017; `judgments/objective_errors.lus` line 13 and
  `judgments/splits_errors.lus` line 7 write `Array(Token(.Zero), 2)`,
  LUS2019 by `theory.md`, and should take a tuple of tokens; `memory.md`'s
  "the class of `T`" should say `free` or `linear`.

### G. The switch

- a literal is unary to the engine: `literals/computed.lus` passes 4 GB
  alone, and since the head key seven more programs do or pass their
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
- the rules of computation in force are read from the old kernel's
  table (`Rules::lemmas_on`, through `Names::rules_on`, c9a874b4): the
  table of rules moves out of `luminus_kernel` before it goes;
- the six calls across the checker's features the structure test lists;
- `luminus_kernel` and `luminus_elaborator` deleted, `check.sh` whole on
  the new pipeline alone.

### H. Cost, after the switch

- checking the library took 356×10⁹ instructions with 470 blocks standing
  and 762×10⁹ with 529 (fd1258c4); which blocks the difference is in is
  not read yet;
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
- a push that carries a `.v` change builds the proofs in the hook, heavy
  beside other sessions.
- a program near its limit is counted `past the cap` or `past its
  limit` by the machine's load (`computation/numbers`,
  `literals/contradiction`, `literals/float_keyed_precision` moved so
  between f842e02b and 2ba8494f, with no change of theirs).

## The waves after the first

Each wave is confirmed at the end of the one before by the count: a task
moves up or down with how much its backlog holds. The expected waves:

**Wave 3, the literal as a leaf, holes that stay open, tokens.**
1. G: a literal a leaf to the engine, the successor view in the unifier
   alone (`costs.md`): the 8 programs past the cap.
2. C: holes that stay open, from the smallest case of each: local
   functions (`TooDeep`), `AllFull`, a `match` on a decision, a block
   after a statement, the left-out binder; `Malformed` (33).
3. E: what is left of tokens and a type's one value (18 with no
   candidate), then what reads memory (row 3); F: the marks not reported
   (LUS2001 55, LUS3001 29, LUS2002 23) and the annotations.

**Then: the deciders, numbers and the engine.**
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
