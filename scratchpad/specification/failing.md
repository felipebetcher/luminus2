# Failing programs

Each entry: the program, the passage of `language/`, the verdict it gives,
what the compiler says, and where the defect is judged to be. Run one with
`cargo test -p luminus_cli --test programs -- net=programs PATH`.

## The checker, `luminus_checker`

**What fails for the order of the checker** (`scratchpad/health/faults.md`,
What fails now: the class order).

- `memory/path_read_not_full.lus` closed: a read presses what it left
  open, the hole that its content is full among it, before it takes its
  equation apart (`luminus_checker/places.rs`, `known_read`).
- `elaboration/errors_apart.lus`, `usage/class_errors.lus` and
  `actions/local_with_an_address.lus` are not of waiting: a definition
  stops at its first error, and an error said first is not one the others
  rest on. They lack errors gathered by what each rests on.
- `constants/checker_function_local.lus` and `traits/instances.lus` are
  where a thing is written, not when: a cycle closed after the replay
  reads it, a key premise written where the statement stands.
- A step that waits where code runs is now kept with a place in front of
  its statement, where it is written once taken up
  (`luminus_checker_tokens`, `waiting.rs`, `reserve_place`), and a step
  that ends its path writes in front of itself (`luminus_checker`,
  `steps.rs`, `in_its_place`). Closed by it: `constant` in a part read
  late (`constants/read_after_its_statement.lus`), the call of a loop
  taken up after its front closed (`loops/call_taken_up_late.lus`), and
  a token cast in front at the end of an inner meeting under the branch
  rewrites (`tokens/a_request_pressed.lus`, `meet`, six lines out of
  `tests/meetings/waits.txt`).
- A request where nothing runs whose token is chosen now waits
  (`tokens/a_request_fixed_later.lus`, `where_nothing_runs`): its moves
  have a place wherever a move is bound in front, outside a type, and
  elsewhere it is kept at its binder with no place (`waiting.rs`,
  `deferred_here`). It was LUS2002 where the text says LUS4021.
- The write that starts a cell, blocked by the claim of an earlier
  request on a cell not proved apart yet, now waits: its token is the
  first name of a place in front of it (`luminus_checker_tokens`,
  `found`), and the rest of the statement reads that name
  (`tokens/an_address_fixed_later.lus`, `started`). A request whose
  address a decision cannot place yet, because a hypothesis holds an
  unknown, waits the same, where it was LUS4008 (`later`), but inside a
  loop whose head waits, where the search reads as it stands and a wait
  is read as not known (`address.rs`, `Undecided::waited`).
- A move's proof now waits (`tokens/a_move_proof_fixed_later.lus`): the
  fact of a record mended is a hole the stages decide where its statement
  ends (`luminus_checker_tokens`, `owed_proof`), and `Valid` of bytes read
  as a cell, which the rest of the request reads, refuses for what it
  waits on, so the request's moves are taken back and kept in a place
  (`find_among`). A content compared that waits does the same.
- What a place leaves is read once its first field took the step's
  term, on the path to the end of its block (`waiting.rs`,
  `left_in_place`); before, a token the term held under another name was
  left twice (LUS4001 at a read of bytes that waited).
- A place inside a loop: a step woken inside the loop is taken up only
  where the statement of the loop ends, after the loop's head is decided,
  which then reads the place's second name with no type: LUS2002 "nothing
  fixes the type this reads" (`tokens/a_request_fixed_later.lus`,
  `later`, written in `loop l { l.break({ ... }) }`). So inside a loop
  whose head waits, a decision of the search that waits is read as not
  known where it reads an address, a contradiction or a fact
  (`luminus_checker_tokens`, `request.rs`, `not_known_inside_a_loop`,
  listed in `WAITS` of `luminus_cli/tests/structure.rs`): LUS4008 at an
  address in doubt (`loops/address_and_part.lus`, `started`), a fact not
  taken (`loops/opened_parts.lus`). A move's proof inside such a loop
  waits (`tokens/a_move_proof_fixed_later.lus` under `through-loop`). Passed up, the request waits there and is
  refused at the loop's head, LUS2002. The step must be taken up where it
  woke, inside the loop; then that exception goes.
- A wait of the checker is one value, `Stop::Waits`, which `?` passes up
  (`luminus_checker_state`, `checker.rs`, `Stop`); each place that names
  one instead, and each enum that carries one of its own, is listed with
  why (`WAITS`, `WAITING_ENUMS`). Places that answer a wait where the text
  has them answer and no program shows it: a path reached where its
  contradiction waits (`contradicts_where_paths_meet`), a part opened where
  its comparison waits (`same_part`), a claim that blocks where its address
  waits (`blocking`), a request whose count of candidates waits answered in
  turn with the rest (`search_call`), the stage of the one value and of
  the table giving way where the type waits (`one_value`, `from_table`).
  No program of the text was written for them.
- Forcing takes a `Boundary` (`luminus_checker_tokens`, `stages.rs`), made
  only where the text names one (`BOUNDARIES`). The inferred measure is
  decided where its loop's paths meet, over its calls, and where a
  definition that calls itself ends; what a column waits on is pressed
  there. No program shows a measure whose column waits.
- A read presses what it left open before it takes its equation apart
  (`luminus_checker/places.rs`, `known_read`): the read is bound in front,
  a statement of its own (`language/syntax.md`, Blocks), and what it
  presses are its own unknowns, the stages its statement's end runs. It
  is the end of a statement, as the text has it.
- `no_room` (LUS2002, 26 places in `luminus_checker_tokens`) and the
  LUS9004 of `front::no_statement_takes` are now reached only where a
  step taken up has no place: one that stood where nothing runs, whose
  moves are values where it stands. Whether a program reaches them now
  is not read.
- A request in an entry of a tuple whose type a later argument fixes,
  whose move splits a token, was said to leave the next request nothing
  (LUS4018), the place taken up several times. Not reproduced: written
  as said, `first_of(T = _, v = (a = kept(at = at, p = 1/3), b = 0), w =
  pair)` with `pair` the later argument, it is accepted, at the start of
  this round too. A step kept is taken out of its table once
  (`Tokens::take_step`, `Walking::take_walk`), and no step woken is taken
  up inside an attempt (`luminus_checker_state`, `unknowns.rs`, `Floor`),
  so a place is written once. The tokens a place left were read leaving
  out the step's own name, which left twice a token the term held under
  another name (above); that is closed.

- `elaboration/errors_apart.lus`, `two` and `kept`. errors.md, What a run
  reports: every error that rests on no other is reported; a binding
  written with a type that failed keeps its type. Two wrong bindings of one
  body are two LUS2001, and `b: u64 = a` after a failed `a: Word = n` is a
  second LUS2001. The compiler stops at the first error of a definition
  (`luminus_checker/definition.rs`: "a definition that fails gives one error"); usage and
  action errors are already gathered, type errors are not.
- `usage/class_errors.lus`, `l`. errors.md, What a run reports (the
  binders of a call are checked in the order of the declaration, and one
  whose type reads a binder that failed is not): `once(T = Token, value =
  token)` is LUS2019 at `T`, and the compiler also says LUS4001 of
  `value`, whose type reads `T`. And `kept_ahead`, a value used once
  declared ahead of its definition, is marked LUS2031 at the definition;
  the compiler says it at the declaration, line 63.
- `memory/mend_of_a_cell_half_written.lus`. memory.md, The mend: an
  empty access is cut into empty accesses, and a record asked whole with
  a field in the program not written holds no record, LUS4005 (`half`).
  The compiler faults, LUS9003, "the checker wrote a term its own rules
  refuse: Cut", as at `opened_not_full`: the search cuts a content the
  rules do not cut (`luminus_typing`, `cells.rs`, `cut_pieces`).
- `traits/operators_through_an_instance_where_nothing_runs.lus`.
  values.md, Where an operator stands: wherever nothing runs the
  operation is erased, and only a type the table gives no instance of
  the trait is LUS2001, so `one + one` at a type with an instance of
  `Addition` stands in a `ghost` binding, a tracked function, a
  `constant`, the top level and a function the checker runs. The
  compiler says LUS2001, "takes two numbers", at each: where nothing
  runs, an operator at a type that is no number of the table is refused
  whatever the table gives it (`luminus_checker`, `operators.rs`,
  `arithmetic`), where it should be the field of the instance, as the
  fix of LUS2016 writes it where code runs.
- `tokens/opened_not_full.lus`. tokens.md, Cutting and mending: a step
  inside a cell whose content is a variable is opened where `Full` of it
  holds (`known`, accepted) and is LUS4005 where nothing says so
  (`unknown`). The compiler faults at both, LUS9003, "the checker wrote a
  term its own rules refuse: Cut".
- `actions/local_with_an_address.lus`, `in_a_type`. theory.md, Rules 6: a
  definition whose body binds a local with an address is an action, and a
  call of it in a type is LUS4021. The rules refuse it: the call is no
  term (the body's call of `cell` gives tokens), and where nothing runs
  the count logs LUS4021 (`log.rs`, `called`); `g: ghost u64 = f(x = 1)`
  and `Equal(f(x = 1), f(x = 1))` are LUS4021. Here the hole `_` of the
  same statement is decided first and fails, LUS3001, which stops the
  definition before its faults are said, though it rests on them.
  Defect: the checker (`luminus_checker`, `definition.rs`): a statement that stops
  says the faults the count logged in it first, and an error that came
  after one of them rests on it (errors.md, What a run reports).
- `elaboration/nothing_fixes.lus`, `inner`. syntax.md, Tuple types, A
  loop's type: the one exit names `k`, a field a `match` binds inside the
  loop, which has no value, so LUS2002. The compiler faults, LUS9003,
  "this reads what is not known yet". The rules are not reached: the
  type of a loop with no expected type is what the checker takes from an
  exit (`luminus_checker`, `loops.rs`, `loop_`, and `meetings.rs`,
  `decide`). The checker must take it from the first exit whose type
  names no local bound inside the loop with no value, and say LUS2002
  where every exit names one; a local with a value is its value there
  (`valued`, accepted). Read with no `match`, `k = f()` of a call that is
  no term, the compiler accepts and gives the loop a type that reads `k`
  out of its scope.
- `inductive/self_under_a_stuck_match.lus`, `Bad`. syntax.md, Inductive
  types, Under a `match` that does not reduce: `Bad` is LUS5004, which
  the compiler says, and then LUS2019 at the branch `Self` too. The
  checker walks a type written with no type expected (`luminus_checker`,
  `expression.rs`, `written_type` and `type_form`), so a `match` there
  takes the sort of its first branch (`Unit`, `proposition Type`) for
  its type, and a branch of another sort does not fit it. The text
  expects a sort where a type is written, and a `match` checked against
  a sort takes each branch against it (theory.md, The class): the
  checker must walk a type written at the unmarked sort, `Type` at a
  level to find, where the rules check it (`matching.rs`, a constant
  motive). `function (x: ghost match pick(n) { .A { Unit } .B { u64 } })`
  is refused the same way.
- `operators/unapplied_with_a_proposition.lus`, `summed`. values.md, A name
  standing unapplied: a proposition among the binders that nothing fills is
  LUS2001. The compiler asks `fits` as a hole at the lambda's binders and
  says LUS3001.
- `memory/uninitialized_as_a_value.lus`, `empty`. values.md, Lists and
  arrays, and memory.md, A cell and its content: `[.Uninitialized; n]` is
  allowed, and is nothing at run time (compilation.md, Values). The
  compiler says LUS2024 at `.Uninitialized`: where code runs the checker
  writes `[e; n]` at an array as the rules' array of items, each a `T`
  (`luminus_checker/arrays.rs`, `repeated`, `Check::array`), which is right of
  values. An item that is a content, `.Uninitialized`, is a list of
  cells seen as the array (`sized`), as the checker writes it where
  nothing runs. Defect: the checker, which must take that path for an
  item of `Content(T)`; the rules hold both.
- `meetings/quotients.lus`, `ordered`. A `match` on a class in a function
  with a binder `Less(...)`: accepted by syntax.md, A `match` on a
  quotient. The compiler gives LUS9003, "the checker wrote a term its own
  rules refuse: HypothesisType".
- `traits/operator_before_its_instance.lus`. tokens.md, From where an
  instance counts: `addition_of_fixed = Addition(Fixed).(sum = ...)` is an
  instance, and `a + b` at `Fixed` after it is its `sum`. The compiler
  gives LUS9003 ("Malformed") at the instance, and LUS2001 at `after`,
  which an instance that failed should not change (it keeps its slot).
- `computation/rules_of_a_goal.lus`, `merged`. theory.md, Rules of a goal:
  a hole of `Sorted(merge(x, y))`, `Sorted` a former of the file with a
  rule of a goal there, is proved by the rule, its conditions hypotheses
  in scope. The compiler says LUS2002: the driver of goals reads rules only
  at a head that has a decider.
- `traits/declared_ahead.lus`, `used_early`. tokens.md, From where an
  instance counts: an instance declared ahead counts from its
  declaration. The checker reads the attributes of a declaration now, as
  the definition's (`luminus_checker`, `definition.rs`, the arm of
  `StatementForm::Declaration`), and states the instance there, so `used`
  and the instance written twice say what the text says. `used_early`,
  between the declaration and the definition, reads the table through
  `display` and names neither, so it is a block of its own, which ends
  before the block of the declaration and its definition and is checked
  first (`luminus_names`, `blocks.rs`, The order): the instance is not in
  the table yet, LUS2002. The text says a block reads the instances of
  the blocks that stand before it, and that a definition that reads an
  instance before its body is written is a cycle; which of the two
  governs a block that reads it without naming it is for the text to say.
  Where the first, the program is wrong; where the second, the order of
  blocks must stand the block of an instance declared ahead at its
  declaration.

- `loops/trace_at_an_exit.lus`. syntax.md, Where paths meet, Logs: a loop
  whose turns do effects and whose exit gives the result of the function
  around it is accepted. The compiler says LUS2001 at the call of the
  loop: the exit, a step that cannot wait, reads the trace through the
  one door (`luminus_checker_asking`, `heads.rs`, `where_it_stands`),
  which keeps every part of the head the reading met unsolved, the parts
  a probe that failed met included: taking `done` off
  `.Prepend(.Put(..), join(done, part))` first compares the whole with
  `done` (`log_entries.rs`, `layer`), meets the part, and keeps it at
  its value at the entry, though the join then takes `done` off with the
  part open; and a cast of the token met (`proof_casts.rs`,
  `cast_where_equal`) does the same. Defect: the door keeps what a
  reading met, not what its answer rests on. A reading whose answer holds
  with every part left open (`Stands::AsItStands`) needs none kept; the
  door must try that first and keep only where it fails, which asks each
  of its readers (some hundred, by `where_it_stands` and
  `converts_where_it_stands`) to say how it reads as it stands. The
  place of a step that waits does not close it: the exit is read where
  it stands, and nothing is written in front of it that is missing.
- `loops/trace_after_a_call.lus`. syntax.md, Where paths meet, Logs: a
  turn that puts, then calls a function whose trace is not known, is
  accepted. The compiler says LUS2001 at the call of the loop, with no
  types named; it is so for an `unbounded` loop, and was before the
  server loop. The trace at the call is `append(d, .Prepend(.Put, t))`,
  whose taking off regroups by the law of associativity, and the cast it
  writes is refused. Where the put comes after the call, as
  `.Prepend(.Put, append(d, t))`, no law is read and the loop passes
  (`loops/server_break.lus`, `again`). Not read further.
- `loops/server_after_calls.lus`. values.md, How it ends, 4: a turn that
  calls two functions whose traces are not known, then puts, holds the put
  in its `did`, and the loop is a server loop. The compiler says LUS5005:
  taking the trace at the head off the trace at the call regroups the two
  calls by the law of associativity, and the checker reads a turn as a
  server turn only where no law is read (`luminus_checker`, `servers.rs`).
  Casting the token along the taking off before `progressed`, and back
  after, was tried: the rules refuse the first cast as a mismatch, though
  the head's casts of the same law pass, and why was not found. The same
  turn in an `unbounded` loop passes.
- `memory/field_address_after_the_tag.lus`, `after`. memory.md, A variant
  in a cell: `p.guest.pointer` names the field of `.Taken` whatever the
  cell holds, and a read through it needs an access cut at `.Taken`
  (LUS4018 where none is). After `mutable p.dereference = .Empty;` the
  whole access states `.Empty`, and the read faults, LUS9003 "the checker
  wrote a term its own rules refuse: Malformed": the search for tokens
  proposes the cut of the access at `.Taken` though its content is
  another constructor, and the rules answer that no rule writes it.
  Defect: the checker (`luminus_checker_tokens`, where a request at the
  address of a field cuts the access to its variant), which must cut
  only at the constructor the content states and say LUS4018 otherwise.

- `memory/padding_read.lus`. tokens.md, Bytes, and proofs.md, The bytes of
  a value: the bytes of a `Packed` cell read whole and read back at its
  type are its value again, `v` (accepted); the bytes of a `Padded` cell
  hold padding, `.Uninitialized`, so reading them is LUS4005. The compiler
  reads `whole` back as the record of the numbers of its bytes, not `v`
  (LUS2001), and faults at `padded` (LUS9003, "a value whose argument is
  not of the type of its binder": `Array(Byte, 8)` against
  `List(Content(Byte))`).

- `constants/checker_function_local.lus`, `given`, under the rewrite
  `declared-ahead`. values.md, Functions the checker runs: a local
  function the checker runs is a definition of its own, decided at its
  end, and `c = g(a = 4)` is the value form `4`. Where its definition is
  declared ahead the call stays stuck, `_(4)`, and the rules judge it as
  every value the checker computes for the program (`luminus_count`,
  `constant.rs`, One gate), LUS2029. The member the checker lifts out of
  the body (`luminus_checker/src/local.rs`) is not closed as a cycle of
  its own before the replay of the statement that binds it reads the
  call: its cycle must close where its body is given, since it names no
  local and no member of the open cycle (`luminus_checker_state`,
  `termination.rs`). Held in `tests/meetings/waits.txt`.

- `traits/instances.lus`, `shows_pair`, under the rewrites
  `under-waiting-match`, `under-default`, `under-or-pattern` and
  `binding-with-else`. tokens.md, The table of instances: a premise of an
  instance that is a key, `inner: constant Shown(T)`, is filled by the
  table in turn, wherever the call stands. Under a branch the compiler
  says LUS2034, a constant written on a path it does not decide, and
  LUS4021: the key premise is written as a constant where the statement
  stands and not where its branch does. Defect: the checker
  (`luminus_checker_asking/src/instances.rs`, `from_table`, and the
  writes of constants of `luminus_checker`). Held in
  `tests/meetings/waits.txt`.

- `equality/decided_errors.lus`, `held_apart` and `told_apart`.
  proofs.md, Decided equality, Constructors, and theory.md, Equality:
  `Equal` at a proposition is `Unit`, so the equality of two proofs says
  nothing of their fields and no contradiction; the holes fail, LUS3002
  and LUS3001. The search of decided equality takes the constructors of a
  proposition apart and tells them apart as data's, and proposes a
  certificate the rules refuse: LUS2008 (the row of the equality has no
  field to read) and LUS2014 (unification drops an equation of two
  proofs, so the `match` with no branch owes `.Reflexivity`). Sound, as
  the rules decide; the codes are wrong. Defect: the checker
  (`luminus_checker_search/src/equality.rs`, injectivity and disjointness
  of constructors), which must read first whether the type is a
  proposition, as `values_of.rs` is read for a quotient.
  `propositions/two_constructors.lus` marks today's code, LUS2014, at its
  `told_apart`, so that a contradiction accepted is seen; whoever closes
  this entry changes that mark too.

- No program of the suite: a hole for a field of the row of an equality
  at a constructor, where the field's type reads a field before it:

  ```
  Q = type { (x: Natural, small: x < 10) };
  q_hole = function (a: Q, b: Q, sx: a.x == b.x) -> a == b { (sx, _) };
  ```

  theory.md, Equality: the row is the tuple of the equalities of the
  fields, the second at a proposition, `Unit`, so the hole is decided
  (proofs.md, Decided holes, One value); accepted, as `(sx, Unit.())` is.
  It is LUS2001, "type mismatch", at `dcf228872` too. The type of the
  second field is `Equal(b.x < 10, cast(a.x < 10, b.x < 10, a.small),
  b.small)`, whose cast the row writes with no proof
  (`luminus_conversion/src/equality.rs`, `fields_row`, `cast_value`), and
  the hole's type, written back, cannot say it (`luminus_typing/src/quote.rs`,
  "a cast a rule made on the way holds no proof", `Escape::OutOfScope`).
  Leaving the proof uncast in the row is no fix: the goal is then built
  by the rule of a call, which refuses `a.small` at `b.x < 10`. Defect:
  the rules, quote of a cast that holds no proof, between propositions
  its value (theory.md, Cast).

- `termination/measure_with_a_part_left_out.lus`. syntax.md, Termination,
  A measure: a function whose calls go down by an inferred measure is
  accepted. Where a binder's type leaves a part out, `Access(at, _)`, the
  type has one more binder than the function writes, and the walk again
  with a fuel names the binders by place (`luminus_checker`, `measure.rs`,
  `binder_names`): `n` is read as another binder, the test `0 < n` is
  LUS2016, and the compiler faults, LUS9003, "a definition walked again
  with a fuel is refused where its first walk was not". Defect: the
  checker, the second walk, which `refactor/no-second-pass` takes out.

- The counterexample of a goal at `Part`, no program of its own:

  ```
  (Part) = std.memory;
  below_one = function (a: Part) -> a < 1 { _ };
  two_parts = function (a: Part, b: Part) -> a < b { _ };
  ```

  proofs.md, Decided arithmetic, Outcomes: refused, LUS3001, with `m/n`
  in lowest terms for each atom of the rational sort. Both are LUS3001,
  but the first gives "where a = _", no number, and the second "where a
  = 1/2, b = 1/2, std.memory.part_top(a) = 0, std.memory.part_bottom(a)
  = 0, ...": the atoms the cross products read are given values the laws
  of `Part` refuse, a top and a bottom of 0. The verdict is right; the
  values shown are not. Not judged yet: where the values of the rational
  sort are written into the error, and why the atoms of the cross
  products carry no fact from the laws.

## The library and the examples, checked whole

Every file of `library/` and `examples/` is a program of the suite
(`tests/CLAUDE.md`, The library and the examples), named by its folder,
`library/mutex.lus`; an example is built. Of 49, 22 fail. A program also
says the errors of a module it reaches: the 16 of `logical.lus` at `arc`,
`arc_shared` and `slots`, and those of `rounding.lus` at `error`. Each error was read
against its passage, and each the files said against the text is fixed:
the order of the binders of a thread's run in three examples, the entries
of `system.lus` with no name, `May` without its thread in `stream.lus`
and the default of an invariant there, a `Family` stated into `ghost
Type`, a proof of `bytes.lus` that asked the closure to compute, and
`.Some` and `.None` of the `Result` `checked_convert` gives in
`widths.lus`.
What is left is the compiler's, by class, largest first; "at a read"
marks an error judged from its line and the class's program, not reduced
on its own. A class names the program that shows it alone.

- **16. The certificate of a congruence of two calls captures what it
  does not change.** `logical.lus` 1243, 1409, 1415, 1421, 1427, 1433,
  1439, 1445, 1472, 1482, 1493, 1503, 1514, 1525, 1537, 1903 at a read:
  holes of `Equal` at a type variable, LUS4028. The program writes no
  lambda (proofs.md, Decided equality). `equality/
  congruence_at_a_type_variable.lus`, `calls`; its `nodes`, of a
  constructor, is accepted, since the congruence of two values of one
  constructor is the row of their equality and holds no lambda.
  `luminus_checker_search`, `equality.rs`: the certificate of two calls
  of a member is `congruence` of a lambda over the other arguments,
  which the rule of capture refuses at a type no judgment decides; it
  must take them as `held` of `congruence_with`, or be checked as the
  family of an `ap`, a type position.
- **6. A budget passed, LUS9002.** `rounding.lus` 2478; `system.lus`
  360; `stream.lus` 312, `splits` at the call of a loop, behind LUS9004;
  `floating.lus` 180; `lanes.lus` 124, 278. Each runs out the default
  budget, about a minute of checking, so these files, and `error.lus`,
  `stream.lus` and `loops/server_read.lus`, which reach them, are kept
  out of every run
  (`tests/CLAUDE.md`, Kept out). What each was read to cost is below.
- **2. A name standing unapplied at a state used once.** `arc_shared.lus`
  79, `flag.lus` 156 (LUS2001, `Mask(_, .Top)`): a run given to
  `threads.start` or `spawn` by its name, whose binders write no default.
  `mutex_counter.lus` and `concurrency/lock_two_threads.lus` write them
  with defaults, as `concurrency/spawned.lus` does, and pass. values.md, A name standing
  unapplied: the lambda calls it with every argument.
  `operators/unapplied_with_a_linear_state.lus`. `luminus_checker`,
  `expression.rs`, `unapplied`: the name does not fit as it stands where
  the state is used once, and the lambda then passes only the binders of
  the type expected that write no default, by position.
- **A fact in a field of a record in scope does not answer
  `Capturable`.** `law.plain` answers for `S` (proofs.md, `Objective`,
  written in this round). `judgments/objective_in_a_field.lus`.
  `luminus_checker_search`, `judgment.rs`: a part not decided is asked of
  the binders in scope, not of the hypotheses a hole reads.
  `linked_list.lus` binds `A.objective_instance` to a local for this, and
  `algebra` and `step` of `logical.lus` bind `law.plain` so.
- **4. A comparison in a `tracked` function is read as one that runs.**
  `arc.lus` 796, 1094, and 1103, 1126 at a read, LUS4001, "erased, and
  used where a value must exist". values.md, `loop`, In erased or tracked code.
  `usage/comparison_in_a_tracked_function.lus`. `luminus_checker`,
  `operators.rs`: the operator is written as the call that runs, and the
  count asks a value of its operands.
- **4. An index through a field whose type names a field before it.**
  `array_list.lus` 160, 431, 599 (LUS2011), and 484 (LUS4018) at a read:
  `vector.buffer[index]`, the buffer an `Array(T, capacity)`. memory.md,
  Paths. `memory/index_through_a_dependent_field.lus`. `luminus_checker`,
  `places.rs`: the type of the field is not read under the fields of the
  record in the cell, so the index meets no array.
- **4. An array's content as a list of cells** (`memory/
  uninitialized_as_a_value.lus`, above): `table.lus` 38, LUS9003, the
  invariant `[0; 8]` of a loop given the content a write left, `List(Content(u64))`
  where `Array(u64, 8)` is the binder's type; and 43 (LUS2029), 48 and 60
  (LUS4005), which rest on it and are said all the same
  (`elaboration/errors_apart.lus`, above).
- **2. The content of an invariant from what `fill` finds.** `flag.lus`
  74, `arc.lus` 667, LUS4018: `fill = function () { }`. `mutex.lus`
  builds its contents and names the binders of `fill`.
  syntax.md, Functions, A lambda's environment.
  `concurrency/content_found_by_fill.lus`. `luminus_checker_tokens`, the
  `Kept` of a call: it is not made of the tokens the body's result finds.
- **2. A field `Filled` of a field before it.** `stream.lus` 30, 142,
  LUS9003 "Malformed" at the declaration of `Stream` and `Held`.
  `memory/filled_in_a_field.lus`. `luminus_checker`, the declaration of a
  `type`: the walk of a field's type writes `Filled` of an erased array
  the rules refuse.
- **2. A lambda read before the unknown its type names is fixed.**
  `rounding.lus` 3737, 5057, LUS2024: `function (k) { k *
  .NonNegative(..) }` given to `congruence`, whose `A` the next entry
  fixes at `Integer`. syntax.md, Application, Lambdas.
  `elaboration/lambda_waits_for_its_binder.lus`. `luminus_checker`, the
  check of an entry that is a lambda: it is read at once, and its operator
  meets in `Natural`. The place does not close it: the lambda does not
  wait, since its binder's type is known at its head; it is the reading
  of `k * .NonNegative(..)` that must wait on `A`.
- **2. The trace at an exit of a loop** (`loops/trace_at_an_exit.lus`,
  above): `system.lus` 1675, 1713, LUS2001 at `poll()`.
- **2. The call of a loop taken up after its front closed** wrote no
  move, LUS2002: closed by the place (above,
  `loops/call_taken_up_late.lus`); `stream.lus` 254 and 387 are behind
  `stream.lus` 312, kept out for its budget, and not run again.
- **1. A local with an address, of a type not `free`, read by name.**
  `arc_shared.lus` 37 at a read (LUS2001 at the end of the body: its cell
  still holds the handle). memory.md, A local with an address: the read
  is `move_out`. `memory/linear_local_with_an_address.lus` (LUS4001: the
  value written into the cell where it is bound is not counted).
  `luminus_checker`, `cells.rs`.
- **1. A fact of a branch is not read in a lambda.** `memory.lus` 2341,
  LUS3001: `past` of `.Yes(proof = past)` is not among the hypotheses of
  the hole in `function (meet) { absurd() }`. proofs.md, Hypotheses.
  `arithmetic/branch_fact_in_a_lambda.lus`. `luminus_checker_search`,
  the hypotheses of a hole under a lambda.
- **1. The copy of `array_list.new` at its keys.** `heap.lus` 15, LUS2029,
  stuck at `_`. values.md, Constants and keys.
  `constants/key_copy_of_a_library_call.lus`. `luminus_rules`,
  `copies.rs`, not read further.
- **1. The bound of an address in hand.** `tagged.lus` 41, LUS4005:
  `at = cell.pointer` is in hand (memory.md, Arrays), and the checker says
  `held_bounded` stands on a value in hand alone. Not reduced.

**Written around in `mutex.lus`, each refused where the text accepts,
not reduced to a program of `tests/`:**

- A loop with a measure whose body opens one invariant inside another:
  LUS2002 "nothing fixes the type this reads" at the loop. One open
  passes, and so do two outside a loop. The smallest:
  `loop turn { (inside = x) = open(handle = outer); (inside = y) =
  open(handle = inner); close(handle = inner, inside = y); close(handle =
  outer, inside = x); .Yes = left > 0 else { .No { } }; mutable left =
  left - 1; turn() }`. `mutex.lus` writes the step of a turn as a
  function of its own, `look_at_turn`, which the loop calls.
- A token in a result whose type is a `match` on a decision the same call
  that runs gives, taken apart in the branches of a `match` on that
  decision: LUS4001, "used by one branch and not by another", at the
  call. Passed through a tracked function first it is accepted:
  `what_the_turn_gave`.
- `mutable word.dereference = 0` after `sequential_unshare` in `cancel`:
  LUS2002 "nothing fixes the value of this `_`". In a function of its
  own, `zero_the_word`, it is accepted.
- A binding with a pattern that names some fields of a call's result and
  leaves the rest: a token left out may not be found after it, or a
  hole of the call stays open (LUS2002). `make`, `lock` and the steps
  name every result they use after.

**Faults, each its own, not reduced** (LUS9003): "reads what is not
known yet" at a binding with `else` whose branch is a `match` with no
branch, `arc.lus` 414, `linked_list.lus` 498, 643 (the message of
`elaboration/nothing_fixes.lus`), at `halves.lus` 96, the `match` on
what `spawn` made, read now that the thread's state checks; "Malformed", `array_list.lus` 671 (the
mend of `clear`) and `lanes.lus` 260; "an unknown given a value it may
not hold", `system.lus` 477, 1538; "a value whose argument is not of the
type of its binder", `array_list.lus` 797, and `stream.lus` 462 at the
exit of a loop, behind LUS9004; "a certificate that does not
refute what it reads", `error.lus` 83.

**Not read to one cause.** `arc.lus` 723 (LUS4001, a token used twice
by the path `arc.block.value`), 757 and 762 (LUS4001 of `guards` in the
step of `at_step`), 948 (LUS2001, "a type is expected" at `some: ghost
{ 0 < natural(guess) }` of a loop), each behind what the search now
answers, 1253 (LUS3001,
`count_rule_is_never_held`, which proofs.md, Cases, decides by the cases
of `phase_of`; a small program with the rule known passes);
`chain.lus` 162 (LUS4018 at the function of a loop: a binder with
no name of type `A.State(instance)`, whose class is not known where
the call is read, is left out and asked of the search, which finds no
token; were it found, the rules would refuse it where it runs,
LUS2008); `linked_list.lus` 236 (LUS4023), 340, 391 (LUS2002,
`tail` and `front`, which the token found for `more` fixes: tokens.md,
Where the search runs; a small program passes), 420 (LUS4001, `nodes`
left out of a pattern), 608 (LUS4020); `logical.lus` 2162 (LUS2001: after
`.Reflexivity` on `Equal(keys.at(key), at)`, `at` is solved and the
expected type reads `keys.at(key)`, syntax.md, `match`, Unification).
Behind LUS4008: `binary_search.lus` 161 (LUS3001 at the last `.Step` of
`Sorted(Less, ...)`), `lend.lus` 39 (LUS4018 at `trade.use()`), and
`widths.lus` 167 (LUS4018 at the last `puts`, its `Effects` said to have
gone to a `puts` in a branch at 101).

**What each budget passed was read to cost.** The budget passed is
`space` at `rounding.lus` 2478, `splits` at `lanes.lus` 124, `steps` at
every other. What was read of each, in counts. Every other place of
`rounding.lus` ends now: the whole file checks in some 60 million steps
where it passed four budgets of 2^28 each, in 21 seconds where it took
258.

- `rounding.lus` 2368, 6143, 6202, 6261, 6321 (`steps`) and 497, 4492
  (`operations`), closed. Four causes, read in counts.
  - Each hole read every hypothesis again, and the closure asked the
    arithmetic of each pair of numbers as a whole question: a question
    now holds one problem (`luminus_checker_search`, `held.rs`), each
    pair looked at in a solution of it first (`luminus_cli/tests/
    depth.rs`, the pairs). Under a branch where `precision` is closed,
    `2^23 * x` unfolded 2^23 times: a call waits on the operand its
    equations take apart (`luminus_values`, `numbers.rs`, `taken_apart`).
  - Each atom new to a reading was compared by conversion with each atom
    of its sort before it, 200 to 370 of them: in 6143, 392,000
    comparisons in the readings of decided arithmetic. An atom now has a
    key, which two atoms that convert share, and is compared with the
    atoms of its key alone (`luminus_conversion`, `atom_keys.rs`): 372
    in the same definition, to the same point, for its problems of 48
    to 65 unknowns.
    Conversion's own readings, 1.3 million comparisons, each the
    abstraction of a `match`'s scrutinee comparing a sum with it, now
    read the two sums of coefficients first and compare no atom where
    they differ (`reading.rs`, Two forms that differ by their sums).
  - The search of the arithmetic took both branches of every split,
    chronologically: at 6143 a problem of 48 unknowns and 34 guarded
    facts spent the question's 2^26 operations, and the cases that
    followed, each with none left, spent the steps. It now goes back to
    the split a conflict read (`luminus_decide`, `search.rs`): the same
    problem is refuted in 29 million operations.
  - A pivot found each term it added by a walk of the row: 58 of the 67
    million operations of the search at 6261, and of each at 497 and
    4492. Each row added to is now read once into the place of each
    term (`simplex.rs`, `places`): 11.7 million at 6261.
- `rounding.lus` 2478 (`space`): the facts of products of a goal of 47
  unknowns are a problem of 470 unknowns and 719 facts, and the values
  it finds are not whole with none bounded above, so branch and bound
  asks the reduction's cone (`luminus_decide`, `bounded.rs`) over its
  1,069 bounds. Each round of the cone finds a direction that shows a
  few of them no equality, at 100,000 to 1.2 million operations a
  round, and the question's 2^26 operations are spent in about 170
  rounds of the first cone. The cases split after it, each with no
  operation left, and the values their abstraction makes fill the bytes
  of the check. A wrong algorithm: the implicit equalities of the cone
  found a few at a time, over a tableau made anew at each node. Owed:
  the equalities of the cone found in fewer rounds, or kept from one
  node of the search to the next.
- `floating.lus` 180 (`steps`): `widened: f64 = constant
  to_precision(precision = .Double, x = narrowed).result`, `narrowed`
  the `constant` of `tenth` narrowed. The constant stays as written
  (`luminus_count`, `constant.rs`, The part stays as written), so its
  bits are the declared call read by its equation (`luminus_conversion`,
  `equation.rs`); evaluation alone does not open that call, so each use
  of the bits in `value_top` and the functions under it is a value that
  waits, and the functions computed in binary on it fall to their
  definitions, in unary: `natural_product(c, x)` with `c` closed and `x`
  waiting unfolds `c` times, each `natural_sum` opening its second
  operand though it goes down on the first, which waits; with that
  operand not opened, `quotient_count` still runs in unary, some 58,000
  turns of each of two loops in 2^24 steps. Cut: `x: f32` the constant
  of an `f64`, then `value_top(.Single, bits_of(x)) == ... = _`, which
  runs out where `x: f32 = 0.1` takes 2 seconds and a narrowed value
  whose bits are `2` takes 4. Of class (a): what is computed once is
  computed again at each use, in unary.
- `lanes.lus` 124 (`splits`): `load_lanes` after `store_lanes` asks
  `Filled(take(4, drop(4, append(take(4, cells), append(written,
  drop(8, cells))))))`. The rule of the goal on `drop` is tried before
  the goal is read at what it computes to, `append(written, drop(8,
  cells))`, and its condition comes back to a goal that converts with
  the goal asked (`conditional.rs`, `asked_under`), which then fails and
  is split by cases on `written`, again under each rule tried: some 130
  questions of cases where the proof needs none. A goal that is the
  goal of a rule being decided further out, under the same hypotheses,
  failed at once (the variant check of tabled resolution) brings it to
  between 64 and 100. Owed: that check, and the rules of a goal matched
  at what the goal computes to before the rule of the call as written.
- `system.lus` 360 and `lanes.lus` 278 (`steps`): not read.

## The library, and what stays unverified

The library now says what the text says: `threads.lus` has `Level`,
`Signal`, `Obligations`, `Below`, `make_signal`, `set_signal` and
`level_of`, `spawn` splits what the parent owes and gives the child its end
to owe, `join` asks `Below` of the level of that end, and `Blocking` is
gone from `effects.lus`, `threads.lus`, `system.lus`, `mutex.lus` and the
examples, which hold the `Obligations` their `unbounded` loops and their
waits on the outside world ask. `effects.lus` has `Observable`, a role. What the
checker does not ask yet, and so stays unverified:

- No declaration carries `#[role(...)]` for `Below`, `make_signal` or
  `set_signal`: library.md lists them as roles, and a role
  the checker does not know is LUS1015 (library.md, Roles). Defect: the
  checker's table of roles (`luminus_names`, `role_table.rs`).
- `examples/flag.lus`, built: `main` holds its `Mask` and `Obligations`
  now, and the loop of `wait` carries them. Two refusals stand, neither
  of the text, each a class of The library and the examples, above:
  `fill = function () { }` of `start`, and `run = set` of
  `threads.start`.
- A server loop (values.md, How it ends, 4) over a read of the library
  does no event the checker sees: `read` and `recv` of `system.lus`, which
  put a `.Read` on the trace only where bytes came, are private, and every
  public function over them gives `Effects(append(_, done))`, whose `did`
  no turn reads (`tests/loops/server_read.lus`). A server whose turns count
  their reads needs a public read that writes its events.
- `Below` at a wait is a hole the arithmetic decides as written; `join`
  asks it, and `lock` of `mutex.lus` asks `Clear`, from which its turns
  show it.
- The externals added (`Obligations`, `make_signal`, `set_signal`,
  `level_of`) have no lemma in `model/` yet (README.md, What is trusted).
- library.md, `main`: the body of `main` is entered under the `Device` of
  each declared value of type `Pointer(T)`. The checker proposes those of
  the root module alone (`luminus_checker`, `root_module.rs`,
  `declared_addresses`); a register declared in a module it reaches gets
  none, and no program shows it yet.

## Codes the text gives no condition for

LUS6011, LUS6014 and LUS9005 are deleted from the table
(`luminus_diagnostics`): nothing gave them, and the text accepts the two
crossings and makes every budget passed LUS9002.

- LUS2016 for "no statement stands here to bind it in front"
  (`luminus_checker`: `luminus_checker/operators.rs`, `luminus_checker/places.rs`,
  `luminus_checker/records.rs`, `luminus_checker/cells.rs`): values.md names no such position,
  since every expression that runs is in a statement (Hoisting). No
  program reaching it was found.

## Sections whose codes no program is refused by for that section

`sections_have_refusals` lists 30 pairs of a section and a code it names.
Each was read. Four the text restated from another section (LUS2006 in
concurrency.md, LUS1005, LUS1003 and LUS2016 in tokens.md, LUS3001 in
proofs.md, `Valid`): the text now refers to the section that states them,
and the table no longer cites the section. Programs were written for the
others that lacked one. What is left:

**The refusal is written, and the diagnostic names another section.**
Each is a maker in `luminus_checker` that names the section after the
arrow; the text states the rule in the section before it.

- concurrency.md#atomics LUS3001, `concurrency/orders.lus` → proofs.md#decided-arithmetic (`luminus_checker_search/decided.rs`).
- memory.md#a-variant-in-a-cell LUS3002, `memory/variant_mend.lus` → tokens.md#the-search-for-tokens (`luminus_checker_tokens`).
- memory.md#the-length-of-a-content LUS3001, `memory/length_of_a_list.lus` → proofs.md#decided-arithmetic (`luminus_checker_search/decided.rs`).
- memory.md#a-cell-and-its-content LUS2024, `memory/uninitialized_as_a_value.lus`, `listed` → syntax.md#application (`luminus_checker/constructors.rs`).
- proofs.md#valid LUS3002, `memory/bytes.lus`, `keep_empty` → proofs.md#decided-equality (`luminus_checker_search`).
- proofs.md#the-classical-module LUS2029, `propositions/classical_module.lus` → values.md#constants-and-keys (`luminus_checker/expression.rs`).
- syntax.md#definitions LUS2001, `elaboration/declared_type_converts.lus`; syntax.md#blocks LUS2001, `elaboration/rebound_local.lus`; theory.md#where-marks-are-written LUS2001, `usage/kind_marks.lus` → theory.md#conversion-and-equality (`luminus_checker/definition.rs`, `luminus_checker/expression.rs`, `luminus_checker_report/blame.rs`).
- values.md#loop LUS2001, `loops/kept_and_written.lus` → proofs.md#equal-types (`luminus_checker_search/deciders.rs`), and `loops/telescope.lus` → theory.md#conversion-and-equality.
- values.md#loop LUS2012, `loops/break_with_no_value.lus` → syntax.md#blocks (`luminus_checker/statements.rs`).
- syntax.md#inductive-types LUS2018, `inductive/free_type_used_once.lus` → theory.md#where-marks-are-written (`luminus_checker_report/usage.rs`, `section`).
- theory.md#where-marks-are-written LUS2019, `usage/class_errors.lus` → theory.md#the-class (`luminus_checker_report/usage.rs`, `section`).
- syntax.md#functions LUS2014, `elaboration/lambda_patterns.lus` → syntax.md#match (`luminus_checker/rows.rs`).
- syntax.md#tuple-types LUS2059, `elaboration/entries_of_tuples.lus` → syntax.md#application (`luminus_checker/call.rs`, `Entries::section`: a tuple value is read as `Values`).
- tokens.md#the-search-for-tokens LUS2002, `tokens/a_request_waits.lus`, `never` → syntax.md#application (`luminus_checker`).
- library.md#the-stack LUS4006 and LUS4019, `memory/alloca.lus` and
  `memory/alloca_scope.lus` → memory.md and tokens.md#the-search-for-tokens
  (`luminus_checker_tokens`, `moves.rs`, `cannot_die` and `part_short`):
  the end of the array is the end of any cell of the frame.
- LUS4001 of library.md#main (`memory/main_token_left`), syntax.md#functions and syntax.md#match (`usage/count_errors.lus`, `matching/default.lus`), syntax.md#where-paths-meet, theory.md#where-marks-are-written, values.md#literals (`literals/repeated.lus`) and values.md#loop (`loops/carried_on_a_turn.lus`) → theory.md#classes: `luminus_checker_report/usage.rs`, `section`, names Classes for every count that fails, whatever rule the count was asked by.

**The refusal is written, and the compiler does not give it** (each is an
entry above): tokens.md#the-search-for-tokens LUS4005 (`tokens/opened_not_full.lus`: the compiler faults, LUS9003 "Cut", on the
cut of an access whose content is a variable).


## Rules with no accepting program

`rules_have_programs` lists eight: `compilation.md` (its intro, Values,
Symbols, Atomics), which need a program that runs; `concurrency.md#waits`
and its three lead-ins, which need a turn that waits read.
