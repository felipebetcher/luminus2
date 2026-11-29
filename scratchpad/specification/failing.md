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
  (`walk/definition.rs`: "a definition that fails gives one error"); usage and
  action errors are already gathered, type errors are not.
- `traits/errors.lus`, `smallest`. errors.md, What a run reports (the
  binders of a call are checked in the order of the declaration, and one
  whose type reads a binder that failed is not): `T = Natural` fails its
  sort `free Type`, LUS2019; `decidable_order` reads `T` and is not asked.
  The compiler says LUS2002 for `decidable_order` and nothing of `T`: the
  class of a binder found is asked after the instances of later binders.
  `usage/class_errors.lus`, `l`, is the same: `once(T = Token, value =
  token)` is LUS2019 at `T`, and the compiler also says LUS4001 of `value`,
  whose type reads `T`.
- `literals/nan_in_a_constant.lus`. memory.md, Floats: an operation on
  literals whose outcome is `.Nan` is stuck in a `constant`, LUS2029. The
  compiler says nothing. The replay is given the value of the `constant`
  (`brackets.rs`, `computed`), and its weak head is the call
  `float_quotient(p, 0.0, 0.0)`, which does not unfold, as the text asks.
  `stuck_only_at_constants` (`luminus_count`, `constant.rs`) then excuses
  it as computed in each copy, since every local it names is a constant:
  it names one, the binding of the precision key the operator found, of
  origin `Constant`, which the region holds as a variable with no value
  (`opened_local` gives none). A constant bound to a value form in the
  definition does not vary between copies; only a key or a binder chosen
  at compile time does. Defect: the rules, which must read a constant
  binding through its value (the sequence's `name_value` binds it as a
  variable) and excuse a call only where it names what varies.
- `modules/tokens`, `vault_spent`. tokens.md, Opening: a value that holds
  tokens is opened for a request only where its constructor is visible;
  elsewhere the request is LUS4022. The compiler says LUS4018
  (`tokens/errors.rs`).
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
  Defect: the checker (`walk/definition.rs`): a statement that stops
  says the faults the count logged in it first, and an error that came
  after one of them rests on it (errors.md, What a run reports).
- `termination/record_given_to_a_binder.lus`, `use` and `called`. theory.md,
  Rules 6, third kind (a call through a field of a binder whose type calls
  through it): `v = ops.forge(n = x)` gives that call, so `same` holds, and
  `waits` in the field given there is LUS5003. The compiler reads the call
  in the type as an atom apart from `v` (LUS3001 in `use`) and says nothing
  at `called`.
  Not reached in this round: the verdict of a call through a field of a
  binder its type calls through (`luminus_typing`, `verdict.rs`,
  `callee_verdict` and `known`), and what a record given there holds
  (`holds.rs`), are where to look.
- `elaboration/nothing_fixes.lus`, `inner`. syntax.md, Tuple types, A
  loop's type: every exit names `k`, bound inside the loop, so LUS2002.
  The compiler accepts: `k: u64 = 1` has a value, and the solution of the
  loop's type is written with it unfolded, `(same: Equal(1, 1))`, as a
  solution of any unknown may unfold a local with a value out of its
  scope (Lean's `checkAssignment` does the same). Whether "names" in A
  loop's type is read before that unfolding is for the text to say.
  With a local that has no value outside the loop the compiler accepts
  too, and wrongly: `k = make()` (a new value), `h: k == k = _;
  l.break((coin = k, same = h))` gives `v` a type that reads `k` out of
  its scope (`v.same` is then compared at a type of type `Coin`). And
  with an invariant `w` named in the exit's type the checker faults,
  LUS9003. Defect: where the type of a loop with no expected type is
  solved by an exit (`walk/loops.rs`, `loop_`, and `walk/meetings.rs`,
  `decide`): not found in this round.
- `inductive/self_under_a_stuck_match.lus`, `Bad`. syntax.md, Inductive
  types, Under a `match` that does not reduce: `Bad`, whose scrutinee
  `choose(Self)` holds `Self`, is LUS5004. The compiler says LUS2019 at
  the branch `Self`: a `match` in a field's type, where no sort is
  expected, is checked against the class of its first branch (`Unit`),
  so a branch of another class is refused before positivity is asked.
  syntax.md, `match` and The class: a `match` that does not reduce has
  the class its branches share, and counts as `linear` where they
  differ. Defect: the rules of a `match` whose type is a sort
  (`luminus_typing`, `matching.rs`), not positivity (`Fine` passes).
- `operators/unapplied_with_a_proposition.lus`, `summed`. values.md, A name
  standing unapplied: a proposition among the binders that nothing fills is
  LUS2001. The compiler asks `fits` as a hole at the lambda's binders and
  says LUS3001.
- `memory/uninitialized_as_a_value.lus`, `empty`. values.md, Lists and
  arrays, and memory.md, A cell and its content: `[.Uninitialized; n]` is
  allowed, and is nothing at run time (compilation.md, Values). The
  compiler says LUS2024 at `.Uninitialized`: where code runs the checker
  writes `[e; n]` at an array as the rules' array of items, each a `T`
  (`walk/arrays.rs`, `repeated`, `Check::array`), which is right of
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
- `memory/padding_read.lus`. tokens.md, Bytes, and proofs.md, The bytes of
  a value: the bytes of a `Packed` cell read whole and read back at its
  type are its value again, `v` (accepted); the bytes of a `Padded` cell
  hold padding, `.Uninitialized`, so reading them is LUS4005. The compiler
  reads `whole` back as the record of the numbers of its bytes, not `v`
  (LUS2001), and faults at `padded` (LUS9003, "a value whose argument is
  not of the type of its binder": `Array(Byte, 8)` against
  `List(Content(Byte))`).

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
  of the text: `fill = function () { }` of `start` (LUS4018, the content
  of the invariant built from what the lambda's environment holds), and
  `state = (at = done.pointer)` of `threads.start` (LUS2002, the halves
  of the Stake and the Seen cut by a move inside a tuple given as an
  entry). Not reached in this round.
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

## Codes the text gives no condition for

LUS6011, LUS6014 and LUS9005 are deleted from the table
(`luminus_diagnostics`): nothing gave them, and the text accepts the two
crossings and makes every budget passed LUS9002.

- LUS2016 for "no statement stands here to bind it in front"
  (`luminus_checker`: `walk/operators.rs`, `walk/places.rs`,
  `walk/records.rs`, `walk/cells.rs`): values.md names no such position,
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

- concurrency.md#atomics LUS3001, `concurrency/orders.lus` → proofs.md#decided-arithmetic (`search/decided.rs`).
- memory.md#a-variant-in-a-cell LUS3002, `memory/variant_mend.lus` → tokens.md#the-search-for-tokens (`tokens/`).
- memory.md#the-length-of-a-content LUS3001, `memory/length_of_a_list.lus` → proofs.md#decided-arithmetic (`search/decided.rs`).
- memory.md#a-cell-and-its-content LUS2024, `memory/uninitialized_as_a_value.lus`, `listed` → syntax.md#application (`walk/constructors.rs`).
- proofs.md#valid LUS3002, `memory/bytes.lus`, `keep_empty` → proofs.md#decided-equality (`search/`).
- proofs.md#the-classical-module LUS2029, `propositions/classical_module.lus` → values.md#constants-and-keys (`walk/expression.rs`).
- syntax.md#definitions LUS2001, `elaboration/declared_type_converts.lus`; syntax.md#blocks LUS2001, `elaboration/rebound_local.lus`; theory.md#where-marks-are-written LUS2001, `usage/kind_marks.lus` → theory.md#conversion-and-equality (`walk/definition.rs`, `walk/expression.rs`, `report/blame.rs`).
- values.md#loop LUS2001, `loops/kept_and_written.lus` → proofs.md#equal-types (`search/deciders.rs`), and `loops/telescope.lus` → theory.md#conversion-and-equality.
- values.md#loop LUS2012, `loops/break_with_no_value.lus` → syntax.md#blocks (`walk/statements.rs`).
- syntax.md#inductive-types LUS2018, `inductive/free_type_used_once.lus` → theory.md#where-marks-are-written (`report/usage.rs`, `section`).
- theory.md#where-marks-are-written LUS2019, `usage/class_errors.lus` → theory.md#the-class (`report/usage.rs`, `section`).
- syntax.md#functions LUS2014, `elaboration/lambda_patterns.lus` → syntax.md#match (`walk/rows.rs`).
- syntax.md#tuple-types LUS2059, `elaboration/entries_of_tuples.lus` → syntax.md#application (`walk/call.rs`, `Entries::section`: a tuple value is read as `Values`).
- tokens.md#the-search-for-tokens LUS2002, `tokens/a_request_waits.lus`, `never` → syntax.md#application (`walk/`).
- LUS4001 of library.md#main (`memory/main_token_left`), syntax.md#functions and syntax.md#match (`usage/count_errors.lus`, `matching/default.lus`), syntax.md#where-paths-meet, theory.md#where-marks-are-written, values.md#literals (`literals/repeated.lus`) and values.md#loop (`loops/carried_on_a_turn.lus`) → theory.md#classes: `report/usage.rs`, `section`, names Classes for every count that fails, whatever rule the count was asked by.

**The refusal is written, and the compiler does not give it** (each is an
entry above): library.md#main LUS4006 and library.md#the-stack LUS4006
(`static` and `alloca` are not built), memory.md#floats LUS2029 (`literals/nan_in_a_constant.lus`: the
compiler computes `0.0 / 0.0` in a `constant`; `luminus_values`),
tokens.md#the-search-for-tokens LUS4022 (`modules/tokens`, `vault_spent`:
the compiler says LUS4018 where a request would open a value whose
constructor it cannot see; `tokens/errors.rs`) and LUS4005
(`tokens/opened_not_full.lus`: the compiler faults, LUS9003 "Cut", on the
cut of an access whose content is a variable).

**No program.** library.md#the-stack LUS4019, which needs `alloca` built.

## Rules with no accepting program

`rules_have_programs` lists eight: `compilation.md` (its intro, Values,
Symbols, Atomics), which need a program that runs; `concurrency.md#waits`
and its three lead-ins, which need a turn that waits read.
