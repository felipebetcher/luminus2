# Unit 9: constants and keys

Branch `unit/9-cb0ik2`. Rows: a3.53, a3.54, a3.49, a3.46, a3.44, a3.40,
a3.56, a3.7, and #965's `type_argument_of_erased_call.lus`.

## What each row is, and its cause

- **a3.53, a call of a function the checker runs on a path it does not
  decide (LUS2034).** The replay of the count (`count.rs`) has no notion
  of the path it stands on. LUS2034 is derived only from values: a
  constant whose value stops at a `match` on a variable of the program
  (`StuckAt::Path`), asked where the constant is read. A call of a
  function the checker runs gives a value form, so nothing is stuck and
  nothing is asked. The same cause accepts a constant written in such a
  branch and never read after (a program below).
  Change: the replay keeps whether the path in work is decided. A `match`
  logs its subject on `Event::Branches`; its branches are undecided where
  the subject was not closed (`Replay::closed`). The function of a loop
  is undecided; a label's body is the rest of its sequence and inherits.
  A function that is no join point starts a decided path, and nothing is
  undecided in a function the checker runs or a constant standing. A
  call of a function the checker runs logs `Event::Call` with its kind,
  and on an undecided path it is `UndecidedPath`.
- **a3.54, a local function the checker runs names a local of the scope
  (LUS2018).** `local.rs`, `has_key`, reads a binder written `constant`
  as a key. In a function the checker runs it is no key (values.md,
  Functions the checker runs), so the function is lifted as a keyed one,
  each local it names becoming a binder, a key staying a key. Change:
  what makes a local function a member of its own is what is chosen at
  compile time (a key, or a result `constant U`), read once; lifting a
  function the checker runs closes over no local, and a local it names is
  LUS2018 at the mention.
- **a3.49, a binder in the program whose type holds a function type with
  a key (LUS2018).** Only a function value with a key not at the whole
  value of a definition is refused (`KeyOutOfPlace`); a type is never
  asked whether it holds one. "Holds, at any depth" is a question about
  every part of a type, so it is a property of the walk (`walk.rs`):
  `HoldsChosen`, true at a function type that runs with a key or a binder
  chosen at compile time, entered through strict parts not held `ghost`.
  The rule of a function type that runs asks it of each binder in the
  program that is not a key, and of its result.
- **#965, a key's argument at a call that is not compiled.** The rule of
  a call (`typing.rs`, `argument_begins`) assembles "compiled" from the
  counters of erased positions and of functions the checker runs, and
  reads neither a tracked callee nor a tracked function around. Change:
  one question, `Check::compiled_here`, over the position and the
  callee's kind; values.md, Keys, says "a callee that runs" where it says
  "a counted callee" (a tracked function is counted and emits no code).
- **a3.44, a name a pattern binds out of a key.** The pieces of an opened
  key are closed for the count (`Slot::closed` reads the whole), but
  `stuck_at` asks `is_constant`, which reads `Origin::Constant` alone: two
  accounts of one fact. Change: a piece of a constant is a constant
  (`is_constant` follows `Origin::Field` to its whole), so a `match` on
  one is decided in each copy too.
- **a3.46, LUS2029 is the one error.** A hole made where the checker
  computes fails at the end of its statement (LUS3001) before any replay.
  Change: a hole whose unknown was made in a constant standing reports
  its failure as the constant stuck at the operation that owed it
  (LUS2029, "whose result does not fit"), in the one function every stage
  of holes reports through.
- **a3.40, a string at the top level.** `text_address` and
  `constant_address` are externals with no equation, so a top-level
  value (and `.pointer` there, same cause) is stuck. No type can state
  their value: it is a symbol the linker resolves. Change: a new
  `Known::StaticAddress`, stated of both by `state_known`, whose shape
  admission checks (every binder a key or erased, the result a
  `Pointer`); a call of one at value forms is a value form (`stuck_at`).
  This adds one name to unit 17's registry.
- **a3.56, `checked_convert` on literals.** It is not in `tests/std`, and
  its result `Option(...)` names no value: `.None` carries no refutation,
  so the rule that reads the type alone cannot choose it. Change: in
  `library/fixed_integers.lus` (and `tests/std`) its result becomes
  `Result((to, same), ConvertMisses(...))`, as the other checked forms
  are; values.md says `.Ok` or `.Error`; the uses in `system.lus` follow.
  `equation.rs` reads it as it reads `checked_sum`.
- **a3.7, the bytes of a string without the zero.** `literals.rs`,
  `string`, stops appending the zero; `text_of` and `text_frozen` of
  `memory.lus` and `tests/std` say the bytes as written; the model's
  `text_spec` stores the bytes and then a zero and drops the premise
  `0 ∈ bs`, and its row in `model/README.md` says "same". Rocq is not in
  this container: the lemma is written here and built on the Mac.

## Mechanisms on `main` it stands on

`count.rs` (the replay, `Event`, `FaultKind`), `constant.rs` (`stuck_at`,
`is_constant`), `walk.rs` (`Property`), `typing.rs` (`argument_begins`,
`binders`), `known.rs` (`stated_known`), `equation.rs`, elab `local.rs`,
`literals.rs`, `decided.rs`, `definition.rs` (`state_known`).

## What it adds that others call

- `Check::compiled_here()`: whether a call here is compiled.
- `Check::holds_chosen(type) -> bool`: the walk's `HoldsChosen`.
- `Known::StaticAddress`.
