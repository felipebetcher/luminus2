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
  `value`, whose type reads `T`.
- `modules/tokens`, `vault_spent`. tokens.md, Opening: a value that holds
  tokens is opened for a request only where its constructor is visible;
  elsewhere the request is LUS4022. The compiler says LUS4018
  (`luminus_checker_tokens/errors.rs`).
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
- `traits/declared_ahead.lus`. syntax.md, Attributes: `#[instance]`
  before a forward declaration is the definition's, and counts from the
  declaration; one written before both is LUS1015. The parser now keeps
  the attributes of a declaration (`Statement::attributes`), and the
  checker reads none of them (`luminus_checker/definition.rs`, the arm of
  `StatementForm::Declaration`): `display` finds no instance (LUS2002).
- An `unbounded` loop entered where an `Obligations(_, .Nil)` answers.
  syntax.md, May not end: the loop carries the token, taken at its entry
  and at each call of its name. The rules refuse a loop whose function
  type carries none (`luminus_typing`, `join.rs`, `carries_obligations`,
  LUS4018), and the checker never writes one: `concurrency/waits.lus`,
  `spins`, is refused where the text accepts it, and so are the
  `unbounded` loops of `library/system.lus` (`wait_ever`),
  `library/mutex.lus` and `library/arc.lus`, which no program reaches.
  Defect: the checker, `luminus_checker`, `loops.rs`, `loop_`: for an
  `unbounded` loop the carried tokens must hold a request of
  `Obligations(_, .Nil)` (the known name of the role `Obligations`, at
  the empty list the rules recognize, `is_empty_list`), answered by the
  search at the entry as a binder taken is, so
  the join point's type has that binder and each call of its name passes
  it again; where the search finds none it writes the type without it
  and the rule's LUS4018 stands.
- `memory/device_in_main`. library.md, `main`: the whole `Device` of each
  declared `Pointer` is in scope in `main`, so `read(at = UART0)` finds it.
  The compiler says LUS4018: `main` is given no `Device`.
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
- `main` is given no `Obligations(first, .Nil)` (library.md, `main`), so
  the `unbounded` loop of `examples/flag.lus` cannot be entered from it.
  Defect: the checker.
- A turn that waits (values.md, How it ends, 3) and a server loop (4) are
  not read: `loops/server.lus`, `serve`, is LUS5005 where the text accepts
  it. Defect: the checker (`luminus_checker/loops.rs` and the measure).
- `Below` at a wait is a hole the arithmetic decides as written; whether
  `join` is the only wait that asks it is not checked of `mutex.lus`.
- `examples/mutex_counter.lus`: a thread `spawn` makes owes its end until
  it ends, so it cannot take a mutex whose loop is `unbounded`, and the
  example is refused there (LUS4018). The text is sound here; `mutex.lus`
  must wait on a signal of the thread that holds it, as a turn that waits,
  rather than spin without a bound. Not written in this round.
- The externals added (`Obligations`, `make_signal`, `set_signal`,
  `level_of`) have no lemma in `model/` yet (README.md, What is trusted).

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
tokens.md#the-search-for-tokens LUS4022 (`modules/tokens`, `vault_spent`:
the compiler says LUS4018 where a request would open a value whose
constructor it cannot see; `luminus_checker_tokens/errors.rs`) and LUS4005
(`tokens/opened_not_full.lus`: the compiler faults, LUS9003 "Cut", on the
cut of an access whose content is a variable).

**No program.** library.md#the-stack LUS4019, which needs `alloca` built.

## Rules with no accepting program

`rules_have_programs` lists nine: `compilation.md` (its intro, Values,
Symbols, Atomics), which need a program that runs; `concurrency.md#waits`
and its three lead-ins, and `syntax.md#termination/may-not-end`, which
need the checker to give an `unbounded` loop the `Obligations` of its
thread.
