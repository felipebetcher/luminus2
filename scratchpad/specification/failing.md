# Failing programs

Each entry: the program, the passage of `language/`, the verdict it gives,
what the compiler says, and where the defect is judged to be. Run one with
`cargo test -p luminus_cli --test programs -- net=programs PATH`.

## The checker, `luminus_checker`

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
- `memory/static_cells` and `memory/static_linear`. values.md,
  `memory.static`, and library.md, `main`: `static` as the whole value of a
  top-level definition makes a cell, written through its address in `main`;
  anywhere else it is LUS2029; a linear content left at `main`'s `}` is
  LUS4006. The compiler is stuck at `static` at the top level (LUS2029),
  refuses the write as one to a top-level definition (LUS2040). `static`
  is not built: the whole value of a definition is computed to the
  call, stuck, where it must be a cell of its own whose name does not
  unfold. The rules refuse every other mention once (`luminus_count`,
  `log.rs`, `static_mentioned`, and `definition_computed` for the name
  alone as the whole value), but a binding with no type of a name to it,
  `f = static;`, is an alias the checker binds with no term
  (`luminus_checker`, `statements.rs`, `module_bound`), so no mention
  reaches the rules: the checker must write such a binding of a member
  as a mention, as May not end counts one.
- `memory/alloca.lus`. library.md, The stack: a call of `alloca` is the
  cell of a local with an address of type `Array(T, natural(count))`, so
  `buffer[0]` indexes it, and the cell ends full of `Coin`s at the end of a
  turn, LUS4006. The compiler binds the result tuple of the `external`
  (`at`, `access`), and the index is LUS2011. Defect: the checker, which
  does not write the call as a cell, or `memory.lus`, whose declaration
  says otherwise.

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
  `converts_where_it_stands`) to say how it reads as it stands.
- `memory/path_read_not_full.lus`, `by_path`. memory.md, A cell and its
  content: reading a content that is not full is LUS4005, which a call of
  `read_at` says (`called`). A path, `x = at[3]`, says LUS2001, "no value
  of this type is of the constructor the pattern names": the checker binds
  the read in front and takes its equation `same` apart at once
  (`luminus_checker/places.rs`, `taken_apart` after `read_at`), and
  `.Initialized(got) == .Uninitialized` has no `.Reflexivity`, before the
  hole `full` is decided. The checker must decide the holes the read owes
  before it takes `same` apart, or say the hole that fails.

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

## The library and the examples, checked whole

Every file of `library/` and `examples/` is a program of the suite
(`tests/CLAUDE.md`, The library and the examples), named by its folder,
`library/mutex.lus`; an example is built. Of 49, 29 fail: 125 errors and
warnings stand in their own files, 33 in 19 examples and 92 in 10 files
of the library. A program also says the errors of a module it reaches:
the 20 of `logical.lus` at `arc`, `mutex`, `arc_shared`, `mutex_counter`
and `slots`, and those of `rounding.lus` at `error`. Each error was read
against its passage, and each the files said against the text is fixed:
the order of the binders of a thread's run in three examples, the entries
of `system.lus` with no name, `May` without its thread in `stream.lus`
and the default of an invariant there, a `Family` stated into `ghost
Type`, and a proof of `bytes.lus` that asked the closure to compute.
What is left is the compiler's, by class, largest first; "at a read"
marks an error judged from its line and the class's program, not reduced
on its own. A class names the program that shows it alone.

- **17. The certificate of a congruence captures what it does not
  change.** `logical.lus` 1239, 1405, 1411, 1417, 1423, 1429, 1435, 1441,
  1468, 1478, 1489, 1499, 1510, 1521, 1533, 1899, and `linked_list.lus` 254
  at a read: holes of `Equal` at a type variable, LUS4028. The program
  writes no lambda (proofs.md, Decided equality). `equality/
  congruence_at_a_type_variable.lus`. `luminus_checker_search`,
  `equality.rs`: the certificate is `congruence` of a lambda over the
  other arguments, which the rule of capture refuses at a type no
  judgment decides; it must take them as `held` of `congruence_with`, or
  be checked as the family of an `ap`, a type position.
- **12. A budget passed, LUS9002.** `rounding.lus` 497, 2368, 2478, 4492,
  6143, 6202, 6261, 6321; `system.lus` 360; `floating.lus` 180;
  `lanes.lus` 124, 278. Each runs out the default budget, about a minute
  of checking, so these files, and `error.lus` and `stream.lus`, which
  reach them, are kept out of a run but the closing run (`tests/CLAUDE.md`,
  Kept out). What each was read to cost is below.
- **11. A token whose type is a stuck call is not searched, LUS9004.**
  `system.lus` 518, 549, 1471, 1569, 1730, 1745; `stream.lus` 105, 290,
  327, 375, 451: `May(waits, thread)`, a `match` on `waits`. A request
  converts with the token in scope (tokens.md, The search for tokens).
  `tokens/a_token_of_a_stuck_type.lus`. `luminus_checker_tokens`: the
  search says it does not build a request whose former is no declared
  one.
- **8. `alloca` is not built** (`memory/alloca.lus`, above): `system.lus`
  660, 664, 766, 771, 772, 773, 1366, 1389, LUS4001 of the access the
  `external` gives, a token the paths do not agree on.
- **7. Two allocations of two types are not apart, LUS4008.**
  `binary_search.lus` 174, `bits.lus` 174, `exposed.lus` 35, `lend.lus`
  29, `table.lus` 76, `widths.lus` 92, and `words.lus` 32 at a read: a
  string literal read by `puts` beside a cell of the frame. memory.md,
  Addresses: two cells with a size, of two allocations, are at two
  addresses. `memory/allocations_of_two_types.lus`.
  `luminus_checker_tokens`, `request.rs`, `decided`: apartness is read
  only from `Not(Equal(p, q))`, which two types cannot state, and never
  from the allocations the two addresses are of.
- **5. A request that waited cannot write its move, LUS2002.**
  `halves.lus` 81, `slots.lus` 406, `arc.lus` 766, `mutex.lus` 246,
  `stream.lus` 254: "found only by a move the checker cannot write here".
  tokens.md, A request that waits: its moves stand in front of its
  statement, whatever was written after it. No program alone yet.
  `luminus_checker_tokens` (`cases.rs`, `address.rs`, `facts.rs`,
  `divided.rs`, each at `no_room`): a request answered after its
  statement closed finds no statement to write the cut, the case, the
  cast or the division in front of.
- **5. A name standing unapplied at a state used once.** `arc_shared.lus`
  79, `flag.lus` 156, `mutex_counter.lus` 93 (LUS2001, `ThreadId`, found
  `Signal`), `halves.lus` 87 (LUS7001) and 93 (LUS2057): a run given to
  `threads.start` or `spawn` by its name. values.md, A name standing
  unapplied: the lambda calls it with every argument.
  `operators/unapplied_with_a_linear_state.lus`. `luminus_checker`,
  `expression.rs`, `unapplied`: the name does not fit as it stands where
  the state is used once, and the lambda then passes only the binders of
  the type expected that write no default, by position.
- **5. What the end of a path writes is not written at an exit by
  `else`.** `files.lus` 37, 38, `system.lus` 836, 838, 1317, LUS4001: a
  binding with `else` whose branch gives a tuple with a token found, where
  a string thawed for the call is frozen again after it, or where the
  cell of a local ends. syntax.md, Blocks, Bindings; tokens.md, `Frozen`;
  memory.md, A local with an address. `tokens/moves_at_an_exit_by_else.lus`.
  `luminus_checker` (`refreezing.rs`, and the end of a cell where a jump
  leaves its scope): the path of the `else` is closed without them.
- **4. A fact in a field of a record in scope does not answer
  `Capturable`.** `logical.lus` 225, 226, 266 (2), LUS4028: `law.plain`
  answers for `S` (proofs.md, `Objective`, written in this round).
  `judgments/objective_in_a_field.lus`. `luminus_checker_search`,
  `judgment.rs`: a part not decided is asked of the binders in scope, not
  of the hypotheses a hole reads. `linked_list.lus` binds
  `A.objective_instance` to a local for this.
- **4. A comparison in a `tracked` function is read as one that runs.**
  `arc.lus` 796, 1094, and 1103, 1126 at a read, LUS4001, "erased, and
  used where a value must exist". values.md, `loop`, Where nothing runs.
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
- **3. The content of an invariant from what `fill` finds.** `flag.lus`
  74, `mutex.lus` 161, `arc.lus` 667, LUS4018: `fill = function () { }`.
  syntax.md, Functions, A lambda's environment.
  `concurrency/content_found_by_fill.lus`. `luminus_checker_tokens`, the
  `Kept` of a call: it is not made of the tokens the body's result finds.
- **3. `static` is not built** (`memory/static_cells`, above): `counter.lus`
  20, 29, 33.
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
  meets in `Natural`.
- **2. The trace at an exit of a loop** (`loops/trace_at_an_exit.lus`,
  above): `system.lus` 1675, 1713, LUS2001 at `poll()`.
- **2. A `match` with no branch at the end of a branch leaves a token.**
  `mutex.lus` 497, `arc.lus` 1090, LUS4001: syntax.md, `match`, a `match`
  with no branches agrees with any tokens. The small programs written
  pass; not reduced.
- **1. A local with an address, of a type not `free`, read by name.**
  `arc_shared.lus` 37 at a read (LUS2001 at the end of the body: its cell
  still holds the handle). memory.md, A local with an address: the read
  is `move_out`. `memory/linear_local_with_an_address.lus` (LUS4001: the
  value written into the cell where it is bound is not counted).
  `luminus_checker`, `cells.rs`.
- **1. A fact of a branch is not read in a lambda.** `memory.lus` 2330,
  LUS3001: `past` of `.Yes(proof = past)` is not among the hypotheses of
  the hole in `function (meet) { absurd() }`. proofs.md, Hypotheses.
  `arithmetic/branch_fact_in_a_lambda.lus`. `luminus_checker_search`,
  the hypotheses of a hole under a lambda.
- **1. The copy of `array_list.new` at its keys.** `heap.lus` 15, LUS2029,
  stuck at `_`. values.md, Constants and keys.
  `constants/key_copy_of_a_library_call.lus`. `luminus_rules`,
  `copies.rs`, not read further.
- **1. `lock` spins `unbounded`** (A turn that waits, below):
  `mutex_counter.lus` 61, LUS4018.
- **1. The bound of an address in hand.** `tagged.lus` 41, LUS4005:
  `at = cell.pointer` is in hand (memory.md, Arrays), and the checker says
  `held_bounded` stands on a value in hand alone. Not reduced.

**Faults, each its own, not reduced** (LUS9003): "reads what is not
known yet" at a binding with `else` whose branch is a `match` with no
branch, `arc.lus` 414, `linked_list.lus` 498, 643 (the message of
`elaboration/nothing_fixes.lus`); "Malformed", `array_list.lus` 671 (the
mend of `clear`) and `lanes.lus` 260; "an unknown given a value it may
not hold", `system.lus` 477, 1538; "a value whose argument is not of the
type of its binder", `array_list.lus` 797; "a certificate that does not
refute what it reads", `error.lus` 83.

**Not read to one cause.** `arc.lus` 723 (LUS4001, a token used twice
by the path `arc.block.value`), 906, 939 (LUS4008 at
`read_under_handle_is_positive`), 1253 (LUS3001,
`count_rule_is_never_held`, which proofs.md, Cases, decides by the cases
of `phase_of`; a small program with the rule known passes);
`chain.lus` 162 (LUS2008, a binder that runs with no name in the
function of a loop); `linked_list.lus` 236 (LUS4023), 340, 391 (LUS2002,
`tail` and `front`, which the token found for `more` fixes: tokens.md,
Where the search runs; a small program passes), 420 (LUS4001, `nodes`
left out of a pattern), 608 (LUS4020); `logical.lus` 2158 (LUS2001: after
`.Reflexivity` on `Equal(keys.at(key), at)`, `at` is solved and the
expected type reads `keys.at(key)`, syntax.md, `match`, Unification).

**What each budget passed was read to cost.** The budget passed is
`unfoldings` at `rounding.lus` 497 and 4492, `splits` at `lanes.lus`
124, `steps` at every other. What was read of each, in counts; none is
closed yet.

- `rounding.lus` 2368, 2478, 6143, 6202, 6261, 6321 (`steps`): the
  arithmetic reads the same hypotheses again and again, and each reading
  compares each atom it meets with every atom met before it by
  conversion (`luminus_conversion`, `reading.rs`, the end of
  `read_number_once`, and `convert.rs`, `atoms_compared`). At 2^24
  steps, the definition of 6143 makes 499 readings, 527 of the
  definition around it, which spend 11.3 million of its 16.8 million
  steps, 11.2 million of them in the questions the closure asks the
  arithmetic of two numbers (`equality.rs`, `numbers_equal` and
  `numbers_apart`, each a whole question from every hypothesis); its
  readings compare 356,000 pairs of atoms, of 6,524 pairs, each pair
  some 55 times. Conversion keeps a pair found one (`memos.rs`,
  `pairs`) and nothing of a pair found apart, and an attempt given up
  takes back what it kept, so no reading reuses another's comparisons;
  and the hypotheses of the 527 readings are 211 lists, every
  hypothesis read again for each goal. A memo of the pairs found apart,
  kept across attempts, brings the comparisons' steps from 11.4 to 5.3
  million and does not end the definition: the comparisons are
  quadratic in the atoms of each reading. The definition does not end
  within 2^32 steps either. What is owed: one reading of the hypotheses
  of a scope, shared by the goals asked of it (the closure's pairs among
  them, asked of one problem as an incremental SMT solver asks its
  theory), and atoms found one by an index, not by a comparison with
  each atom before them.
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
- `rounding.lus` 497, 4492 (`unfoldings`), `system.lus` 360 and
  `lanes.lus` 278 (`steps`): not read.

## The library, and what stays unverified

The library now says what the text says: `threads.lus` has `Level`,
`Signal`, `Obligations`, `Below`, `make_signal`, `set_signal` and
`level_of`, `spawn` splits what the parent owes and gives the child its end
to owe, `join` asks `Below` of the level of that end, and `Blocking` is
gone from `effects.lus`, `threads.lus`, `system.lus`, `mutex.lus` and the
examples, which hold the `Obligations` their `unbounded` loops and their
waits on the outside world ask. `effects.lus` has `Observable`. What the
checker does not ask yet, and so stays unverified:

- No declaration carries `#[role(...)]` for `Signal`,
  `Below`, `make_signal`, `set_signal`, `Observable` or the signals a loop
  waits on: library.md lists them as roles, and a role the checker does
  not know is LUS1015 (library.md, Roles). Defect: the checker's table of
  roles (`luminus_names`, `role_table.rs`).
- `examples/flag.lus`, built: `main` holds its `Mask` and `Obligations`
  now, and the loop of `wait` carries them. Two refusals stand, neither
  of the text, each a class of The library and the examples, above:
  `fill = function () { }` of `start`, and `run = set` of
  `threads.start`.
- A turn that waits (values.md, How it ends, 3) and a server loop (4) are
  not read: `loops/server.lus`, `serve`, is LUS5005 where the text accepts
  it. Neither has a verdict in the rules: a join point ends by an order of
  its binders or is `unbounded` (`luminus_typing`, `join.rs`,
  `InAttempt<JoinFunction>::ends`, `JoinEnds` of `luminus_terms`). What a
  server loop asks of each call, that the turn's `did` holds an event
  `Observable` holds of, is a fact of two traces, the one at the head of
  the turn and the one the call passes, and the call's arguments name only
  the second: a binder of the join point cannot name the caller's. The
  rule must read it at each call, as `goes_down` reads a structural
  descent, from evidence the checker states with the block (a proof of
  progress for each call, over the head's binder and the call's argument
  of the trace, whose type names the role `Observable`, which no
  declaration plays yet), and its ending kind is a third `JoinEnds`, which
  carries the `Obligations` as `unbounded` does and makes nothing around
  it one that may not end. A turn that waits asks the same of a signal
  observed unset in the atomic step that read the turn's decision, and a
  measure bounded by the entry's. Not written in this round, and so
  `library/mutex.lus`'s `lock` still spins `unbounded`.
- `Below` at a wait is a hole the arithmetic decides as written; whether
  `join` is the only wait that asks it is not checked of `mutex.lus`.
- `examples/mutex_counter.lus`: a thread `spawn` makes owes its end until
  it ends, so it cannot take a mutex whose loop is `unbounded`, and the
  example is refused there (LUS4018). The text is sound here; `mutex.lus`
  must wait on a signal of the thread that holds it, as a turn that waits,
  rather than spin without a bound. Not written in this round.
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
- LUS4001 of library.md#main (`memory/main_token_left`), syntax.md#functions and syntax.md#match (`usage/count_errors.lus`, `matching/default.lus`), syntax.md#where-paths-meet, theory.md#where-marks-are-written, values.md#literals (`literals/repeated.lus`) and values.md#loop (`loops/carried_on_a_turn.lus`) → theory.md#classes: `luminus_checker_report/usage.rs`, `section`, names Classes for every count that fails, whatever rule the count was asked by.

**The refusal is written, and the compiler does not give it** (each is an
entry above): library.md#main LUS4006 and library.md#the-stack LUS4006
(`static` and `alloca` are not built),
tokens.md#the-search-for-tokens LUS4005 (`tokens/opened_not_full.lus`: the compiler faults, LUS9003 "Cut", on the
cut of an access whose content is a variable).

**No program.** library.md#the-stack LUS4019, which needs `alloca` built.

## Rules with no accepting program

`rules_have_programs` lists eight: `compilation.md` (its intro, Values,
Symbols, Atomics), which need a program that runs; `concurrency.md#waits`
and its three lead-ins, which need a turn that waits read.
