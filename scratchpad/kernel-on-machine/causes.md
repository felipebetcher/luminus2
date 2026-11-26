# What fails under the net `core`, by cause

Read at cbd904b7, where 97 of 389 programs pass and 651 of the library's
1,175 blocks stand. Each cause below was found by running the program,
shrinking it to the least that fails the same way, and reading the code
that decides it. Nothing here is fixed.

## How it was read

- Every failing program was run at cbd904b7. A scratch build added three
  traces and changed no verdict (still 651 blocks): the name of the
  instance in "an instance whose type failed", the role in "a form whose
  role is not played", and, for every library block that fails, its own
  errors and the blocks it rests on (`luminus_cli` `check.rs`, beside
  `reached_failures`). The library's graph of failures was walked to its
  roots: a block that fails on an instance or a role is taken to rest on
  that instance or role's block.
- Each failed library block rests on exactly one root. "Blocks" below is
  the failed blocks a cause's roots hold, of 535 entries of the dump (the
  524 blocks that fail, and a few names bound to paths it does not tell
  apart).
- "Programs" is the failing programs in which the cause stops at least
  one line. A program may hold several causes. "Pass alone" is the
  programs whose every failing line is the cause's: they pass once it is
  fixed, unless what it stops hides a later failure. "Likely" says a
  judgment, not a run.
- Every smallest program below was run at cbd904b7 and fails as quoted.
  The library's public names are in scope in each.

## The causes, ranked

| # | Cause | Programs | Pass alone | Blocks | Class | Area |
|---|---|---|---|---|---|---|
| 1 | The decider of an order on `Integer` panics in the head key's guard | 41 | 7, likely 12 | 105 | b or d, open | B |
| 2 | A `match` on a local that has a definition is `Hypothesis` | 39 | 7, likely 10 | 173 | b | C |
| 3 | The instance table answers "rests on" where no instance is at the slot | 19 | 5 | 0 | b, and e | E (table) |
| 4 | Casts along an `Equal` in scope are not written | 13 | 1, likely 8 | 0 | a | E |
| 5 | A given-up hypothesis trial's mismatch is said in place of the decider's code | 11 | likely 1 | 6 | e | A, F |
| 6 | A word is not read as its number outside a comparison | 11 | 2 | 64 | a | E |
| 7 | A binding with no written type whose value's type is still open | 10 | 1, likely 5 | 4 | a | C |
| 8 | A hole left open is counted apart where LUS2002 is due | 10 | 4 | 0 | e | F |
| 9 | A value of a `Content` type at a `Content(T)` binder is wrapped in `.Initialized` | 7 | not shown | 15 | b | C |
| 10 | Names and marks in the head key | 6 | 2 | likely 4 | b | B |
| 11 | A `_` as a block's value after a statement is `Malformed` | 5 | 0 | 33 | a or b, open | C |
| 12 | An entry that waits is not taken up when a later entry tells its hole | 5 | not shown | 0 | b or d, open | C |
| 13 | The engine stops: refused and explained to the bound, or bounded | 0 | — | 42 | d | A, H |
| 14 | Smaller causes, one to six programs each (below) | 51 | — | 32 | — | — |

The four largest ways of the count, read against these causes:

- **An instance whose type failed (58).** Not one cause, and not what the
  run says. Every line is told it rests on `order_of_integer` (cause 3's
  defect names the first failed instance of the trait's module). 34 rest
  on cause 1 alone, 15 should find no instance at all (cause 3), 4 rest
  on cause 2 (parts and rationals), and 7 on several. `+ - * / %` at a
  word or a float never reach the table: they stop earlier at "an
  operator of the machine" (E, row 8). So no program reaches `Fits`,
  `Is` or `length_below` through an instance.
- **LUS2001 reported where no mark asks (46).** Sixteen causes. The
  largest: the casts (4), a given-up hypothesis trial (5), a word by its
  view (6), names in the head key (10). The "decided hole's `_` whose goal
  is an order of `Natural`" that `switch.md` E names does not exist as
  such: it is cause 5, and orders play no part in it.
- **Through the library, a form whose role is not played (29).** One
  cause: cause 2 stops `part_fraction`, so `PartFraction` is not played,
  so `Access` (`part: Part = 1`) fails.
- **A binder left out, or a `_`, that unification leaves open (33).** The
  hole the message names is the first in the source among those a stuck
  group waited on (`faults.rs`, `refusal_of`), often not what stopped the
  group. Under it: 10 lines are wrong programs where LUS2002 is right
  (cause 8), 5 programs are cause 12, and the rest are deciders not
  written (14.g) and small causes of C.

## 1. The decider of an order on `Integer` panics in the head key's guard

- **Holds.** `decide_order_of_integer` (prelude 1552) and
  `decide_integer_equal` (1347) end "stopped: panicked: the language
  gives two values its equation takes as one two keys". Through
  `order_of_integer`, `order_of_fixed_integer`,
  `decidable_order_of_fixed_integer`, `order_of_rational` and
  `FixedIntegerLess`, 105 blocks rest on them. 41 programs: every `<`,
  `<=` and `match a < b` at `Integer` or at a word, and `Order(Rational)`.
- **Pass alone.** `constants/checked_convert_literal`,
  `literals/computed`, `loops/runs`, `loops/written_at_depth`,
  `meetings/contradictions`, `meetings/used_once`, `memory/niche`.
  Likely too: `arithmetic/integers`, `arithmetic/quotients` (their LUS3001
  mark is on the line the table stops), `constants/key_cycle`,
  `elaboration/tuple_fields_holding_one_local`,
  `memory/records_dependent`.
- **What fails.** A `match` on a call (not a variable) whose type is a
  former applied to an argument that mentions a variable, of two
  constructors or more, so its branches keep the equation as a hypothesis
  with no name; and in a branch a `_` of a proposition. The hypothesis
  stage (`luminus_elaboration/src/hypothesis.rs`, `from_hypothesis`, then
  `taken`) tries that hypothesis as a candidate, and checking it at the
  hole's type makes the run's one refused-at-once meeting
  (`luminus_machine/src/tasks.rs`, `Plan::Tell`, then `store.tell`,
  `meet_one`). `check_refused_at_once` (`luminus_machine/src/checks.rs`)
  replays the equation alone, which accepts, and panics. Roles, defaults,
  names, marks and eta were each ruled out by a variant. Which two values
  meet is not read: the machine's values are opaque to a debugger. The
  leading guess, not shown: one variable read at two depths keys as two
  heads (`luminus_checker/src/holes.rs`, `solution_shape`,
  `variable_shape` key a variable by index and depth).
- **Class.** A rule written wrong (b) in the head key if the guess holds;
  the engine (d) if the guard is wrong. `switch.md` B does not list it.
- **Smallest.**
  ```
  Box = free type (k: Natural) { public A, public B };
  external hold: ghost function (a: Natural) -> Box(a);
  minimal = ghost function (m: Natural) -> Unit {
      match hold(m) {
          .A { p: Natural == Natural = _; .() }
          .B { .() }
      }
  };
  ```
  says `line 3: stopped: panicked: the language gives two values its
  equation takes as one two keys`. It passes with a parameter as the
  scrutinee, a type of one constructor, a closed argument
  (`Box(Natural.Zero)`), a hole of `Unit` or `Natural`, or the proof
  written out.
- **The trace that names the pair.** In `check_refused_at_once`, before
  the `assert!`, print `at` and, for `one` and `other`, the language's
  `shape` with its parts and, for a head, the checker's `HeadOfSolution`
  (its term's form and depth). In `tasks.rs` at `Plan::Tell`, print the
  hole, the value and the task's origin where `refused_at_once` grew.
- **Touches.** The head key (`holes.rs`, `World::head_key`, `own_head`),
  or the guard. Once the panic is gone, `decide_order_of_integer` may
  still not stand: the `.Equal` proof `x == y` follows only by
  antisymmetry from `at_most` and `back`, which no hypothesis gives.

## 2. A `match` on a local that has a definition is `Hypothesis`

- **Holds.** `part_fraction` (memory 183), `above_of` (memory 167) and
  floats' `length_below` (445) each `match` on a local bound to a call.
  Without `part_fraction` no declaration plays `PartFraction`, so the
  literal `1` at `Part` in `Access` (memory 861, `part: Part = 1`) is "a
  form whose role is not played" (`forms/roles.rs`, `fraction_parts`;
  `forms/names.rs`, `missing_role`). 173 blocks: everything over
  `Access`, the part and rational instances, `no_mask_of_*`,
  `splits_of_*`, `objective_of_allocation`, and the float instances. 39
  programs: 33 through the library (the 29 of "a form whose role is not
  played" among them), `literals/float_operations` through
  `length_below`, `literals/number_systems` through the part instances,
  and directly `constants/writes` 25, `matching/refinement` 48 (the
  language's own "a name bound to a value is that value"),
  `propositions/hypotheses` 68 and, as an opening, `elaboration/tuples`
  26.
- **Pass alone.** `arithmetic/in_a_signature`,
  `constants/key_at_erased_call`, `memory/allocator`,
  `memory/index_record`, `memory/mend_named`, `tokens/one_answers`,
  `tokens/record_and_field`. Likely too: `tokens/building`,
  `tokens/part_went`, `modules/tokens`, whose only other way is a marked
  code in a definition that rests on `Access`.
- **What fails.** `language/syntax.md`, `match`, Unification: a local
  with a definition is no variable unification solves, so the scrutinee's
  equation with the constructor is left, and the branch has it as a
  hypothesis with no name; a name is refined as it stands. The elaborator
  asks the checker how many hypotheses each branch states
  (`forms/patterns.rs`, `branching`, then `stated`), and the checker
  refuses the branch at `luminus_checker/src/features/taking_apart.rs`
  line 213 (`hypotheses`: `stated.len() != entered.equations.len()`),
  found by a breakpoint. So the elaborator states fewer hypotheses than
  the checker's `enter` leaves. The reading that fits, not traced: where
  the elaborator asks, the local reads as a variable with no definition
  and unification solves it; where the checker checks the `match` in the
  sequence (`sequences.rs`, `Kept::Defined`), it reads as `g(a, b)` and
  leaves the equation. Opening a local bound earlier, `pair = both(n);
  (low, high) = pair; high`, is LUS2002 the same way (`elaboration/tuples`
  26): likely the same split, not shown.
- **Class.** A rule written wrong (b): two readings of one scope.
  `switch.md` C lists one shape of it ("`c = 0 < n; match c {…}` is
  `Hypothesis`") without its cause or its reach.
- **Smallest.**
  ```
  N = type { Zero, Successor(predecessor: Self) };
  g = function (a: N, b: N) -> N { match b { .Zero { a } .Successor(d) { d } } };
  f = function (top: N, bottom: N) -> N {
      left = g(top, bottom);
      match left {
          .Zero { top }
          .Successor(r) { bottom }
      }
  };
  ```
  says `line 5: uncoded: Hypothesis`. With `match g(top, bottom)` inline,
  or with `g` the identity, it passes.
- **Touches.** `forms/patterns.rs` (`branching`, `stated`, `opened`) and
  the checker's `taking_apart.rs` (`enter`, `hypotheses`) and
  `sequences.rs`. Once `part_fraction` stands, the blocks over `Access`
  are checked for the first time; what they hide is not known.

## 3. The instance table answers "rests on" where no instance is at the slot

- **Holds.** 19 programs, no block of its own. 15 find no instance at
  the slot they ask and should get `Absent`; 4 more have such a line
  beside others (`operators/parts` 32, `loops/measure` 38,
  `operators/nothing_runs` 6 and 9, `operators/propositions` 54, 55,
  58). It also names the wrong instance on every line of the 58 programs
  of "an instance whose type failed".
- **Pass alone.** `elaboration/main_effects`, `elaboration/main_result`,
  `matching/refined_call`, `tokens/facts`, `traits/instance_errors`. The
  last three depend on what then answers (a fallback, a fact search),
  which was not run.
- **What fails.** `Names::instance_at` (`luminus_names/src/lib.rs`, about
  line 727): where no instance is declared at a slot, it answers the
  first failed instance of the trait's or the former's module whose slot
  is none or the asked one. An instance whose block failed before it was
  elaborated keeps no slot, so it matches every slot. Three readings meet
  there:
  - `tokens.md`, Traits and instances: an instance whose type stood and
    whose body failed keeps its slot, is assumed, and nothing more is
    said. The core keeps no slot, and says "rests on" (`traits/instance_errors`
    30).
  - The prelude declares no `DecidableOrder` or `DecidableEquality` at
    `Natural`, so `match 0 < n` or `a == b` at `Natural` where code runs
    should reach the fallback of `forms/operators.rs` `comparison`
    (`decide_less`, `decide_equal` of `Order(Natural)`); it never does
    (`concurrency/orders` and `sequential_region` through `atomic.lus`
    151, `matching/refined_call`).
  - `slot_of` (`luminus_checker/src/features/typing.rs`) takes any former
    as a slot's trait: `List(Event)` (`main_effects`, `main_result`,
    `main_self`), `Option(Natural)` (`equality/written_back` 32),
    `Equal(token, …)` (`propositions/hypotheses` 54, 60), `Frozen` at a
    word (`tokens/facts` 22), `List(Tok)` (`usage/tracked_ghost_type`).
  - Seven marked lines in five programs hide behind it and want another
    code: `operators/propositions_errors` 6 (LUS2001) and 13 (LUS2002),
    `operators/nothing_runs_errors` 4 (LUS2002), `traits/errors` 9
    (LUS2002), `traits/operators` 14 (LUS2016) and 18 (LUS2001),
    `operators/parts` 32 (LUS2001).
- **Class.** A rule written wrong (b); where a code is marked, an error
  said with the wrong cause (e). Not in `switch.md`.
- **Smallest.**
  ```
  pick = function (n: Natural) -> Natural { match 0 < n { .No { 0 } .Yes { 1 } } };
  ```
  says `line 1: unwritten: an instance whose type failed`, resting on
  `order_of_integer`, though `order_of_natural` stands. And `Colour = type
  { Red, Green }; ordered = function (a: Colour, b: Colour, proof: a < b)
  -> Unit { .() }; //~ ERROR LUS2001` misses its mark the same way.
- **Touches.** `instance_at` and how a failed instance is filed
  (`luminus_names`); `slot_of`; the fallback in `comparison`. Once the
  table says `Absent`, `traits/errors` 9 still ends "a binder left out"
  where LUS2002 is marked (cause 8).

## 4. Casts along an `Equal` in scope are not written

- **Holds.** 13 programs: `arithmetic/equal_types`,
  `equality/casts_along_any_function`, `casts_decided`,
  `casts_dependent`, `casts_of_constructors`, `casts_of_one_type`,
  `casts_waiting`, `casts_where_code_runs`, `equality/equal_types`,
  `equality/casts` (after cause 10), `computation/conditional` 10,
  `literals/number_systems` 17, `computation/errors` 105.
- **Pass alone.** `computation/errors`. Likely: `arithmetic/equal_types`,
  `casts_along_any_function`, `casts_decided`, `casts_dependent`,
  `casts_of_constructors`, `casts_where_code_runs`,
  `equality/equal_types`.
- **What fails.** `proofs.md`, Equal types, and `theory.md`, Cast. Nothing
  in `luminus_elaboration` writes `Form::Cast`. Where both types are
  rigid, `F(n)` against `F(m)` is refused by `unify_rigid`
  (`luminus_checker/src/features/conversion.rs`) as `Mismatch`; where the
  argument that differs passes through a hole, the hole's class meets two
  heads, `ValuesApart`. And a `match` on a proof of `Equal(a, b)` is never
  read as a cast: `evaluate.rs`, `match_value`, leaves it a `Waits` node,
  so `Reader::cast` (`equality.rs`) is never reached (`equality/casts`).
  Where the cast's `Family` is a binder left out it ends "a binder left
  out" instead (`computation/errors` 105).
- **Class.** A construction not written (a). `switch.md` E lists the
  casts; the `match` on an `Equal` not read as a cast is not listed.
- **Smallest.**
  ```
  external Grid: function (rows: Natural) -> free Type;
  along = ghost function (n: Natural, m: Natural, same: Equal(n, m), g: Grid(n)) -> Grid(m) {
      g
  };
  ```
  says LUS2001 `Mismatch` at `g`.
- **Touches.** A step of the elaboration where both types are known: each
  argument that differs proved equal (hypothesis, arithmetic, closure)
  and the cast written; `match_value` for the `match` on an `Equal`.

## 5. A given-up hypothesis trial's mismatch is said in place of the decider's code

- **Holds.** 11 programs: `arithmetic/in_a_loop` 7, 12, 18,
  `arithmetic/of_the_closure` 23, 26, 35, 37, `arithmetic/orders` 18,
  `computation/conditional` 7, 12, 14, `equality/decided` 49, 76, 116,
  124, 131, `equality/default_branch` 86, 112, `propositions/hypotheses`
  16, 28, 39, `propositions/proposition_with_an_unknown` 9, 11,
  `propositions/contradiction` 12, `equality/shared_by_cases` 6, 10,
  `equality/inversion` 6. Six library blocks:
  `counting_division_keeps_invariant` (prelude 1213) and
  `natural_positive_factor_cancels_from_less_or_equal` (1185), where a
  hypothesis read through a branch's refinement is not read (E, listed:
  `arithmetic/hypotheses` `cancels`) and the trial's mismatch is said.
- **Pass alone.** Likely `arithmetic/orders`. The others then end at the
  decider's gap the mismatch hides (E): LUS3001 or LUS3002 at the `_`,
  right on some lines, wrong on others.
- **What fails.** Where no decider proves a `_` and a proposition is in
  scope, `from_hypothesis` (`luminus_elaboration/src/hypothesis.rs`) tries
  each hypothesis in a trial. The trial that does not fit is given up and
  keeps its cause (`luminus_machine/src/explanation.rs`, `met_conflict`);
  `groups.rs` `refuse_stuck` and `causes_of` fold it into the block's
  conflicts, where `Unequal` outranks `Stuck` and `Unanswered`. So the
  block's error is LUS2001 at the part of the hypothesis's type that
  differs, not the decider's code at the `_`. `syntax.md`, A proposition
  left out, only passes over a candidate that does not fit. A second
  shape: a candidate taken is not given up when a later proposition has
  no answer (`propositions/proposition_with_an_unknown` 9); the
  `HOLDS_TO_END` retry does not give the next candidate.
- **Class.** An error said with the wrong data (e), in the engine's
  choice of root (A) and the faults (F). `switch.md` puts these lines
  under E, "a decided hole's `_` whose goal is an order of `Natural`".
- **Smallest.**
  ```
  external Holds: function (n: Natural) -> proposition Type;
  f7 = function (a: Natural, b: Natural, h: Holds(a)) -> a < b { _ };
  ```
  says LUS2001 `Mismatch`; without `h` it says LUS3001 at the `_`.
- **Touches.** Which given-up trial's cause may be a root
  (`explanation.rs`, `groups.rs`, `faults.rs` `member_errors`):
  `trials.md` names `trial_failure_is_its_own` and
  `stuck_rests_on_given_up`, not stated yet.

## 6. A word is not read as its number outside a comparison

- **Holds.** 64 blocks: fixed_integers `pattern` (218), `Is` (256),
  `Fits` (274), `integer_natural` (89), `integer_of_unsigned`, `Under`,
  `shift`, `ShiftedRight`, `Complement`, `Minimum`, `Maximum`; memory
  `Aligned` (2144), `address_offset`, `with_address`; bytes
  `address_rep`, `retyped_address_is_bounded`. They hold every
  `addition_of_fixed_integer` and the like. 11 programs:
  `equality/integers`, `operators/nothing_runs` 12–15,
  `operators/propositions` 46–48, 50, `arithmetic/literals`,
  `arithmetic/midpoint`, `arithmetic/views`, `constants/meetings`,
  `loops/after_a_jump`, `memory/aligned`, `operators/machine` through the
  library, and `arithmetic/view_of_a_type` 29, 30 (the `Equal` of two
  values with a view).
- **Pass alone.** `equality/integers`, `memory/aligned`.
- **What fails.** `values.md`, Numbers: a word where a `Natural` or an
  `Integer` is expected is read by `natural` or `integer`, wherever it
  stands. Only `forms/operators.rs` `viewed` writes that view, and only
  for the two operands of a comparison; an argument, a field, a body's
  value go to conversion and are LUS2001. An arithmetic operator over a
  word and a `Natural` inside a proposition is taken as the machine's
  operator, "an operator of the machine, bound in front of its
  statement", where `values.md` (Propositions over numbers) has it meet
  at `Natural` (7 of the blocks). The checker's `Equal` row of a view
  (`equality.rs`, `row`, `of_view`, `of_numbers`) does not give the row
  even with `T` written on both sides; which step returns none is not
  traced.
- **Class.** A construction not written (a). `switch.md` E lists "a word
  read by its view" with three programs; the library's 64 blocks are not
  in it.
- **Smallest.**
  ```
  take = function (n: Natural) -> Natural { n };
  f = function (x: u64) -> Natural { take(x) };
  ```
  says LUS2001 `Mismatch` at `x`.
- **Touches.** Where the elaborator meets a word at a number's type; the
  `Equal` row in `equality.rs`. The operator in a proposition is the same
  family: once a word is a number there, `a + n` meets at `Natural`.

## 7. A binding with no written type whose value's type is still open

- **Holds.** 10 programs: `elaboration/bindings` 46,
  `elaboration/checked_only_parts` 10, 15, 20,
  `constants/closed_in_front` 11, 21, 32, `equality/quotients_waiting`
  10, `matching/refinement` 66, `operators/orders_waiting` 8, 15,
  `propositions/rule_four` 47, `propositions/rule_four_errors` 41,
  `tokens/meetings` 126, and with a `loop` after it `loops/names` 31.
  4 blocks: floats `rounded` and `fused_outcome`.
- **Pass alone.** `elaboration/bindings`. Likely:
  `elaboration/checked_only_parts`, `equality/quotients_waiting`,
  `propositions/rule_four`, `operators/orders_waiting`.
- **What fails.** `syntax.md`, Blocks and The motive: a binding with no
  type takes its value's type; a `match` with none has an unknown a
  branch solves. When the value's type is still a hole, it is compared
  with the binding's own type hole by `Fits`, and `rename.rs`
  (`shaped_as`, then `solve`, `widened_at`) waits on the other hole, the
  binding's, which nothing else tells; `check_by_type`
  (`luminus_checker/src/features/typing.rs`) waits on it too. Inferred
  from the runs and the code, not traced.
- **Class.** A construction not written (a), or a unification written
  wrong (b). `switch.md` C lists two of its shapes ("a block after a
  statement", "a block as a value after statements") but not the
  general case.
- **Smallest.**
  ```
  Flag = free type { Yes, No };
  poly = function (T: free Type = _, v: T) -> T { v };
  k2 = function (n: Flag) -> Flag { x = poly(v = n); n };
  ```
  says LUS2002 at `poly(v = n)`; with `x: Flag` it passes.
- **Touches.** `unify.rs` and `rename.rs` (what waits under `Fits`);
  `forms/joins.rs` for the `loop` shape.

## 8. A hole left open is counted apart where LUS2002 is due

- **Holds.** 10 programs, each a wrong program whose marked LUS2002 is
  right: `elaboration/call_errors` 29, `elaboration/errors` 18, 24,
  `elaboration/order` 67, 71, `elaboration/sequence_errors` 63,
  `elaboration/signatures` 56, `elaboration/waiting` 51,
  `propositions/proposition_of_its_call` 12, `usage/kinds` 76; and "a
  lambda with no type expected" said apart where LUS2002 is marked
  (`elaboration/lambda_without_type` 4, 7, `modules/failed_reached`).
- **Pass alone.** `elaboration/lambda_without_type`,
  `modules/failed_reached`. `elaboration/order` and `elaboration/waiting`
  pass once causes 12, 14.a and 14.e are fixed too.
- **What fails.** `faults.rs`, `refusal_of`: a stuck group whose first
  hole is a binder or `_` the source leaves out is `Unwritten` (`left_open`),
  counted apart, while the stages after unification are not all written;
  `forms/functions.rs` `lambda` says `Unwritten("a lambda with no type
  expected")`.
- **Class.** An error said with the wrong data (e). `switch.md` F lists
  it.
- **Smallest.** The test lines.
- **Touches.** Saying LUS2002 there needs the stages it waits for
  (one value, one constructor, the deciders) to be written first, or
  right programs that need them would say LUS2002.

## 9. A value of a `Content` type at a `Content(T)` binder is wrapped in `.Initialized`

- **Holds.** `update` (prelude 2874) and the 15 blocks over it. 7
  programs: `computation/lists`, `memory/arrays`, `memory/cells`,
  `memory/content_cases`, `memory/filled`, `memory/full` through the
  library, and `memory/contents` 10 (the other side of the rule: a `T`
  where a `Content(T)` is expected, as a body's value, is not wrapped).
- **What fails.** `memory.md`, Cells: a `T` where a `Content(T)` is
  expected is its `.Initialized`. `content_argument`
  (`luminus_elaboration/src/forms/entries.rs`) reads a name given at a
  binder written `Content(T)` by its type, and wraps it where that type
  "stands as a hole" (`hole_as_it_stands`): a variable's type is read
  while it still stands as a hole, so a value already of `Content(U)` is
  wrapped, and `Content(Content(U))` meets `Content(U)`. And the rule is
  written only at a call's binder, not where a block's value is expected
  (`memory/contents` 10).
- **Class.** A rule written wrong (b). `switch.md` F says `update` ends
  past the step bound and C files `memory/contents` under "two heads of
  two keys"; neither is the cause.
- **Smallest.**
  ```
  id = function (T: Type = _, v: Content(T)) -> Content(T) { v };
  f = function (value: Content(Natural)) -> Content(Natural) { id(value) };
  ```
  says LUS2001 `ValuesApart` at line 2. With a type of the program in
  place of `Content` it passes.
- **Touches.** `content_argument` (wait for the variable's type, or read
  its binder's written type); a `T` at a `Content(T)` wherever a value
  is expected.

## 10. Names and marks in the head key

- **Holds.** 6 programs: `equality/casts_open` 26, 34, 48 (not the
  casts), `equality/casts` 51, 61, 73, 81 (then cause 4),
  `arithmetic/lexicographic` 6, 11, 16, 17, `equality/marks` 5 (names)
  and 7 (a mark), `propositions/disjunction` 4,
  `matching/refined_then_lifted` 32 (said at 32 where the lambda is at
  34). Likely the library's `either_no_gives_both_no` (prelude 3164, 4
  blocks): a positional tuple as a branch's value ends LUS2002 where the
  named one passes, as `matching/pattern_after_woken` 8 and
  `meetings/recursion_through_unknowns` 23 do; not shown to be names.
- **Pass alone.** `equality/casts_open`, `matching/refined_then_lifted`
  (each passes with its binders renamed).
- **What fails.** `World::head_key` and `binders_apart`
  (`luminus_checker/src/holes.rs`) keep binder names and marks in the
  key, so a lambda whose binder is named otherwise than the expected
  type's is two heads of two keys. `theory.md` compares no binder names.
- **Class.** A rule written wrong (b). `switch.md` B lists it, and the
  reason a name cannot just leave the key (every reader of names must
  read them where the type is written).
- **Smallest.**
  ```
  apply = function (F: function (x: Natural) -> Type, n: Natural) -> Type { F(n) };
  k_named = apply(F = function (k: Natural) -> Type { Natural }, n = 0);
  ```
  says LUS2001 `ValuesApart` at line 2; with `x` in place of `k` it
  passes.
- **Touches.** As `switch.md` B says.

## 11. A `_` as a block's value after a statement is `Malformed`

- **Holds.** 33 blocks: prelude `product_by_successor_adds_factor`
  (1099, 12), `natural_product_keeps_less_or_equal` (1163, 8, which holds
  `order_of_part`), `natural_product_distributes_over_left_sum`,
  `rep_objective`, `ones_are_at_most_width`; memory
  `part_top_is_positive`, `part_bottom_is_positive`; logical
  `option_join_is_commutative`, `option_join_is_associative`. Possibly 15
  more: five logical roots that end "a binder left out" have the same
  shape (not shown). 5 programs: `arithmetic/waits_before_cases` through
  the library, `arithmetic/of_the_closure` 56, `equality/decided` 158,
  `termination/decided_over_calls` 10, `levels/stated_reads` 170, 190.
- **What fails.** A block whose value is `_` after any statement is
  `Malformed`, whatever the goal; `.Reflexivity` in place of `_`, `p: … =
  _; p`, or no statement before it passes. The fault is a member's, with
  no node. The site is in `luminus_elaboration`: `decided.rs`
  (`decided`, `mention`) or `holes.rs` (`hole_read`, `alone_typed`); which
  one is not traced. A breakpoint on `World::member_fault` with
  `Wrong::Malformed` would tell.
- **Class.** Not settled between (a) and (b). Not in `switch.md`.
- **Smallest.**
  ```
  f = function (a: Natural) -> a == a {
      rest = 3;
      _
  };
  ```
  says `line 1: uncoded: Malformed`.

## 12. An entry that waits is not taken up when a later entry tells its hole

- **Holds.** 5 programs: `elaboration/entries_in_order` 29,
  `elaboration/order` 28, 29, 32, 35, 46, 83, 95,
  `equality/casts_between_sorts` 12, 23, `equality/written_back` 17, 51,
  70, `traits/table` 22.
- **What fails.** `elaboration/order`'s own header: a part that reads a
  type not known yet waits and is taken up when a later entry gives it.
  With a binder whose type is a sort hole (`T: Type = _`), it is not:
  each pair that differs only in the order of the entries passes one way
  and fails the other. With a hole that is no sort the same shape passes.
  The mechanism is not traced: `rename.rs` `widened_at` under
  `Comparison::Fits` waits only on the hole at the value's head, and
  `blocked.rs` holds that the hole solved "unblocks nothing".
- **Class.** A rule written wrong (b) or the engine (d), open. Not in
  `switch.md`.
- **Smallest.**
  ```
  smaller = function (T: Type = _, a: T, b: T) -> Unit { .() };
  later = function (a: Natural) -> Unit { smaller(a = .Zero, b = a) };
  ```
  ends "a binder left out that unification leaves open";
  `smaller(a = a, b = .Zero)` passes.
- **Trace.** In the `unify.rs` loop, each pair's comparison, the
  flexible hole chosen and what it is blocked on.

## 13. The engine stops

- **Holds.** 42 blocks whose own end is "refused, explanation stopped"
  or "bounded": prelude `integer_product_expands_by_parts` (5),
  `integer_product_swaps_middle_factors`, `natural_product_swaps_middle_factors`,
  `append_*`, `contents_hold_initialized_elements`,
  `take_keeps_contents_below_count`, `drop_of_take_is_take_of_drop`;
  bytes `exact_windows_join` (4), `value_reads_from_its_window`,
  `value_is_exact_window`, and five more; logical
  `agreed_join_is_associative` (4), `tree_join_with_itself_is_itself`.
  No program reaches them alone.
- **What fails.** Two were measured. `integer_product_expands_by_parts`
  is refused at step 2,779 and its explanation runs to 131,072 steps
  (36×10⁹ instructions), so its error is never said (H, listed).
  `agreed_join_is_associative` is bounded at 3,323 trials (A, listed: a
  refused trial taken again until the bound). The first cause of each is
  hidden by the stop.
- **Class.** The engine (d). `switch.md` A and H list both.

## 14. Smaller causes

Each was run as given; "listed" says `switch.md` names it.

| | Cause | Programs (lines) | Blocks | Class, area | Smallest, files |
|---|---|---|---|---|---|
| a | Two stuck calls of one function are never unified argument by argument (`syntax.md`, Unification, last step) | `elaboration/default_after_open_field` 36, `elaboration/waiting` 42, `memory/address_laws`, `memory/paths` | 3 (`at_cell`) | a, C; not listed | `P = function (a: Natural) -> proposition Type { match a { .Zero { Empty } .Successor(k) { Unit } } }; take = function (a: Natural = _, p: P(a)) -> Unit { .() }; use = function (a: Natural, p: P(a)) -> Unit { take(p) };` ends "a binder left out"; nothing in `luminus_elaboration` |
| b | A goal is not decided by its one constructor | `propositions/one_constructor` (pass alone), `memory/full`, `memory/in_hand`, `memory/valid` | — | a, E; listed | `parameter = function (a: u64) -> u64 { f: Full(.Initialized(a)) = _; 0 };` ends "a `_` left open" |
| c | The `Filled` and `Solid` decider | `memory/filled`, `memory/full`, `memory/in_hand` | — | a, E; not listed as such | `Filled` of an array in hand, a `Solid(T)` fact |
| d | A name standing unapplied whose binders include left-out ones (`values.md`) | `termination/order_in_signature` 7, `termination/written_fuel` 3, `traits/operations` 19, 20; through the library `loops/after_a_jump`, `loops/in_an_expression` | 10 (`bits_of_natural`, likely `every_natural_*_accessible`) | a, D or E; listed narrowly (`Less` as a value) | `P = function (T: Type = _, a: T, b: T) -> ghost Type { Equal(a, b) }; f = function (m: Natural) -> ghost Type { Accessible(P, m) };` says LUS2001 |
| e | A tuple given where a binder's type is a hole never gets its own type (`tuples.rs`, `OwnType`) | `elaboration/order` 51, `equality/decided` 146, `equality/shared_with_arithmetic` 4, `matching/two_paths` 17, 30, 42 | — | b, C; not listed | `Same = function (T: Type = _, value: T) -> proposition Type { Unit }; tup = function (a: Natural, c: Natural) -> Same((a, c)) { .() };` |
| f | A positional tuple as a branch's value at a named tuple type of proofs | `matching/pattern_after_woken` 8, `meetings/recursion_through_unknowns` 23 (each pass alone) | 4, likely (`either_no_gives_both_no`) | b, B or C; listed as "a part of a tuple after `.Reflexivity`", which plays no part | `s4 = function (a: Flag, b: Flag, h: b == .Yes) -> (left: b == .Yes, right: b == .Yes) { match a { .Yes { (h, h) } .No { (h, h) } } };` says LUS2002; `forms/entries.rs` `arguments`, `builds_erased` |
| g | Deciders not written: disjunction (`propositions/disjunction` 8, 9, `Or`), cases on a stuck call to a proposition (`constants/key_passes_proposition` 14, 15; `closure.rs` `waited_on`), cases on an arithmetic goal (`propositions/cases` 8, 36), under parameters (`judgments/capture` 56), a contradiction deciding only propositions (`matching/unreached` 55; `decided.rs`), erased record fields as facts for `Capturable` (`uses.rs` `facts_in`), `Plain` of words | 6 | 11 (`algebra` 5, `plain_of_*` 6) | a and c, E; partly listed | `Mode = ghost type { Relaxed, Acquire }; Ordered = function (order: Mode) -> proposition Type { match order { .Relaxed { Unit } .Acquire { Unit } } }; by_cases = function (order: Mode) -> Ordered(order) { _ };` ends "a `_` left open"; written by hand, the `match` passes |
| h | `#[unfolds_only_when_closed]` is read and never stated (`attributes.rs`; only `luminus_elaborator` calls `state_only_when_closed`) | `arithmetic/unfolds_only_when_closed`, `computation/unfolds_only_when_closed` (each pass alone) | — | a; not listed | the test programs |
| i | A literal in code that runs takes the `Natural` default where `values.md` says LUS2002 (`forms/roles.rs`, `number`) | `literals/numbers_errors` 23, `operators/numbers_errors` 16, and under cause 3 `nothing_runs_errors`, `propositions_errors` | — | b; not listed | `r1 = function () -> u8 { count = 5; 7 };` is accepted |
| j | A local bound in a branch reaching a hole outside it is a conflict, not "cannot infer" (`rename.rs`, `Unrenamed::Escapes`) | `elaboration/unknowns` 77, 78 | — | b, C; not listed | `escapes = function (o: One) -> Natural { ignore(_, match o { .Only(value) { Sized(value).Make } }) };` says LUS2001 |
| k | A variable a branch refines read at the scope its value was written in (`holes.rs`, `solution_shape`, `root_scope`) | `matching/refinement` 77 | — | b, C; listed as "cause not read" | `inside` with `identity(Vector.Nil)` in the `.Nil` branch |
| l | A `match` on a call whose branches are types of two sorts | `matching/written_under_refinement` 23 | 4 (`Did`) | b or d, B or C; listed as "cause not read" | `f = function (b: Bool) -> ghost Type { match flip(b) { .No { Natural } .Yes { Unit } } };` says LUS2001 |
| m | A marked type as an argument whose sort has a class (`forms/functions.rs`, `marked_value`, not traced) | `usage/marks_inside` 8, 9, 12, 14, 15, `usage/class_errors` 46 | — | b; `switch.md` B claims them, refuted | `W = free type { A }; f = function (o: Option(free W)) -> u64 { 0 };` says LUS2001 |
| n | A comparison of two constructors with no type leaves `Equal`'s `T` open | `arithmetic/hypothesis_of_branch` 30 | — | b, E; not listed | `f = function (h: Natural) -> Unit { c: .Successor(h) == .Successor(h) = _; .() };` |
| o | The hypothesis stage asks for the sort `proposition` where the language asks for the class `ghost` (`hypothesis.rs`, `is_proposition`) | `propositions/proposition_of_its_call` 5, 8 | — | b; not listed | an `IsZero(n)` of a `ghost type` in scope |
| p | `_` in a signature as a new binder | `elaboration/signatures` 18, 21, 27 | — | a; not listed | `any = function (sized: Sized(_)) -> Natural { 0 };` |
| q | A lambda against a function type whose result is `_` | `tokens/open_arguments` 25, `usage/kinds` 58, 64 | — | C; listed | `f: function (w: Natural) -> _ = function (w: Natural) { w };` |
| r | Tokens: a request whose head is a projection of a key record, a token of a tuple type not built from its fields, a result token with no name | `tokens/heads` 17, 24, `tokens/meetings` 119 | — | a, E; listed in part | the test lines |
| s | Errors at the wrong place or under the wrong code: LUS2023 not written (`said.rs`), LUS2027 not written, the binder count checked before the key rule (`functions.rs`), a place lost through a given default, rows reached on two paths | `elaboration/tuple_type_and_value_out_of_place` (pass alone), `usage/no_value` 23, `constants/keys_errors` 35, `elaboration/signatures` 65, `matching/rows_errors` 54, 69 | — | e, F; rows listed | `tt: u64 = (a: u64, b: u64);` says LUS2001 |
| t | Opening a `linear` record by its fields in a branch (`memory/records_branch` 7); a `match` on a quotient class with a data motive accepted (`equality/quotients_errors` 26, 37); `climb` (`levels/structures` 41); LUS9002 not said (`elaboration/leaving_a_scope` 23); a literal where `Natural` plays no role, LUS1004 due (`modules/no_roles` 6, 7) | 5 | — | C, F; partly listed | not reduced further |

## What else the count shows

- **The library.** 61 of the 535 entries rest on roots not traced here,
  each holding one to three blocks: five logical roots that end "a
  binder left out" (likely cause 11), `lexicographic_accessible` (LUS4020:
  a fact searched before the call fixes its type), the machine's
  operators in front of a statement (E, row 8), `checker_heap` and
  `static` ("a value the checker computes"), and single LUS2001s.
- **Programs not traced: 108.** They fail none of the ways read here, or
  fail them only beside others: a marked LUS2001 not reported (8), a
  marked LUS4001 (6), LUS1015 (5), "a sort at a level no site writes"
  (5), `NewValueInside` (4), "a value the checker computes" (4), `Type`
  (4), an or-pattern in a binding (4), "a name of the value a `match`
  takes apart" (3), an inferred measure (3), "stopped: froze no block"
  (3), and ways of one or two programs. Each program's line in the count
  of cbd904b7 names its ways.
- **Not settled here,** each with the trace that would settle it: which
  two values meet in cause 1; which check is `Malformed` in cause 11; the
  mechanism of causes 7 and 12; which step of the `Equal` row of a view
  returns none (cause 6).
