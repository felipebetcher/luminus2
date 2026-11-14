# The elaborator outside memory: a review of its structure

Scope: `luminus_elaborator` (expression, definition, elaboration, unify,
rows, equality, operators, literals, decided, measure, termination, names,
resolve, front, blocks, call, walk, library), with `luminus_decide`,
`luminus_syntax`, `luminus_diagnostics` and `luminus_cli/src`. Read
against `language/`, `compiler/architecture.md`, the crate documents and
the phases still owed (`scratchpad/foundation/phases.md`, 24d to 33).

The programs that settle a question are in `probe/` beside this file,
each checked with the built compiler
(`luminus check --root std=tests/std FILE`).

Most of this part is built on the right structure, and section 8 says
what should stay. Four findings are structural, and each is paid again
by mechanisms still to come. They are ordered by how much they simplify
or unblock. Findings 5 to 7 are smaller.

---

## 1. A role of a library member is its spelling, written in Rust; the library should declare it

**What is there.**

- `library.rs:53-361`: 295 variants of `Name`, each with the spelling of
  a library member.
- `definition.rs:847-1264`, `state_known`: about 420 lines that map a
  spelling to a kernel `Known`, find its companions by spelling, and end
  in a 200-line `=> None` arm that lists every other name, since the
  match has no catch-all.
- `definition.rs:778-824`, `judged_former`: what `Objective`, `Splits`,
  `depth` and the backend's layout table read of 23 formers, matched on
  their names. This is trusted: the kernel's `Known::Former` says its
  declaration "is the trust boundary" (`luminus_terms/src/form.rs`).
- `operators.rs:298-612`: three tables keyed by `Domain`. `row` gives
  the operation, `instance` the instance of a trait, and `decision` the
  function that decides a comparison.
- Nine lookups, each scoped its own way: `library_name`,
  `library_member`, `library_member_in` (the module of a type's former)
  and `library_member_of` (`LibraryModule::Memory`/`Bytes`) in
  `library.rs`; `member_for` and `library_in` in `operators.rs`;
  `literals::library`; `known_name`, `knows` and `equal_in_file` in
  `expression.rs:1222-3020`.
- `luminus_cli/src/sources.rs:37-63`: the paths `std.prelude`,
  `std.fixed_integers`, `std.memory` and `std.bytes`. At line 363,
  `knows` is true for every module of the root `std`.
- `blocks.rs:683`, `writes_cells`: a scan of the syntax that guesses
  whether a file needs `std.memory`.

**What is wrong.**

1. **The spelling is the role, in every file of `std`.** `library_name`
   reads the file's own names first wherever `header.knows` holds. In
   the code that is every `std` module (`sources.rs:363`); the doc of
   `Header::knows` (`names.rs:184`) says only the prelude and
   `fixed_integers`. The library already declares names that collide
   with roles: `drop` in `arc.lus`, `update` and `forget` in
   `logical.lus`, `read` and `write` in `device.lus` and `system.lus`,
   `Text` in `effects.lus`. Inside those files, a role looked up through
   `library_member_of` (`tokens.rs:484`, `1453`, `pieces.rs:35`) or
   `library_member` (`contents.rs` for `Drop` and `Update`) resolves to
   the local definition. `read` and `write` are safe only because
   `cells.rs` and `loops.rs` happen to look in the module of `Pointer`
   (`library_member_in`). So whether a role can be captured depends on
   which of the nine lookups a call site picked. The library can never
   name a private helper `length` or `take`.
2. **The run has to guess which modules hold roles.** A role whose
   module was not loaded is LUS1004, so `writes_cells` scans the syntax
   for `.dereference`, `.pointer`, `[i]`, a string, or a local whose
   written type names `Array`. The scan misses what only the types show.
   `probe/alias2.lus` (`Pair2 = Array(u64, 2); a: Pair2 = [5, 6]; a`) is
   refused with LUS1004 at the local. `probe/alias2_direct.lus`, the
   same program with `Array(u64, 2)` written out, is accepted. A valid
   program is refused.
3. **A wrong shape is silent.** `definition.rs:1259-1262` takes the
   statement back when `stated_known` refuses it. A library declaration
   of the wrong shape becomes an ordinary type, and the error shows up
   at whoever uses the role.
4. **Most roles have no stated type.** The lemmas and functions the
   elaborator writes into terms are not checked anywhere when they are
   bound: the contents and `Valid` lemmas, `symmetry`, `transitivity`,
   `congruence`, the instances, `cell`, `forget`. A change to one
   lemma's binders makes the elaborator write terms that do not type.
   The error then lands on a user's program (LUS7001, or an error of
   the elaborator), far from its cause.
5. **What is trusted sits in the compiler.** `judged_former` says that
   `Stake` is objective and `Frozen` is not, by name. The specification
   lists the same formers by name (`proofs.md:916-962`) and already
   holds more than the table: `Permanent`, `Wrote`, `Turn`, `Device`,
   `Effects`. Each one added is an edit to the specification, to `Name`,
   to `judged_former` and to `state_known`.
6. **Every phase pays it again.** A new member read by name costs a row
   in `names!`, a line in the exhaustive arm of `state_known`, maybe
   `judged_former` and the operator tables, and the specification text.
   The phases still owed add dozens:
   - 24d: `cut`, `mend`, `as_cell`, `spread`, `gather`,
     `offset_of_offset`, and others;
   - 24f: `Plain`, `array_of_plain_is_plain`, `tag_after`;
   - 25: `Exited` ("nothing in the compiler names `Exited`"), `NoMask`,
     `Trade`, and the trace lemmas `library.md` names
     (`append_with_empty_left_is_itself`, `prepend_same`, and others);
   - 27: the layout table.

**The better structure.** The library declares each role on the
declaration that plays it, and the compiler keeps only the list of roles
it reads.

- **One attribute for every role.** `attributes.rs` already reads
  `tagged(W)`. Add one attribute, for example `#[known(equal)]` and
  `#[known(former, objective = always, splits = by_class, table =
  address)]`. Only a file of `std` may write it, which keeps the trust
  boundary `knows` draws today.
- **One registry.** `Program` holds a map from role to `(block,
  member)`, filled as each block is admitted and frozen with the modules.
  It replaces the nine lookups with one, and `before`, `home` and
  `LibraryModule` go.
- **A check where the role is declared.** A kernel role is checked by
  `stated_known`, as now. Any other role carries its expected type,
  written once beside its variant, and the kernel types the declaration
  against it. A wrong shape, a role declared twice and a role declared
  nowhere are each an error at the declaration.
- **The modules that declare roles are always in the run,** as the
  prelude is. Then `writes_cells`, `MEMORY` and `BYTES` go.
- **The operator tables.** An attribute `#[instance]` on
  `addition_of_natural` and its kind fills the table of instances, keyed
  by trait and former. The table stays fixed (`values.md:316`): only
  `std` declares into it. `row` stops being a second table of the same
  fact, since the operation at a number is the field of its instance, a
  constant record. What differs by domain should be read off the type
  of the row: whether it gives a tuple with its equation, and whether it
  is a proposition or a decision.
- **The specification** names roles and rules, not spellings: "a
  declared former states how the judgments read it, and what it states
  is trusted as its declaration is". The list of objective formers then
  lives on the formers in `library/`.

Established systems agree. Agda binds `{-# BUILTIN NATURAL Nat #-}` in
the library and checks its shape when it reads the pragma. Rust's
operators are lang items (`#[lang = "add"]`), and the auto traits `Send`
and `Sync` are judged by structure, with the positive and negative impls
(`unsafe impl`, `impl !Send`) written in `core` beside the type. That is
`judged_former`'s job, done by the library. Rocq binds a library
constant to a role with `Register ... as ...`. Lean hard-codes names in
its elaborator, which is the design here, and it is the one with the
collision and coupling problems listed above. The kernel half here is
already Agda's: a block states its known members, and the kernel checks
their shape (`known.rs`). Only the half that makes the statement is
wrong.

**What it touches.**

- Mechanical: `library.rs` (the spellings go, the variants stay), the
  ~790 uses of `Name::` in 18 files (the same variants, one lookup),
  and ~295 attributes in `library/` and `tests/std`.
- Rewritten: `definition.rs` (`state_known` and `judged_former`, ~600
  lines, become the reading of one attribute, ~100), `attributes.rs`,
  `names.rs` (`Program`), `operators.rs` (`row`, `instance`, `member_for`,
  `library_in`), and `sources.rs` (`BARE`, `MEMORY`, `BYTES`, the call
  of `writes_cells`).
- The specification sections that name formers.

Medium-large, mostly mechanical.

**What it makes easier.** Every remaining phase that reads a member of
the library becomes one attribute and one variant: arrays by range,
`Valid` and bytes, the trace, `main`, invariants, atomics, the layout
table of phase 27. The day the runner's root becomes `library/` and
`tests/std` goes (`tests/CLAUDE.md`), no spelling stands between them.

---

## 2. There is no place: reading, writing and taking an address are three case trees over the shapes of steps

**What is there.**

- `expression.rs:1262-1630`, `operand`, 370 lines. Seven special
  prefixes each walk the steps after them in a loop of their own: a
  `.dereference` first (1287-1312), a path head, `Self`, a local with an
  address, an indexed local, a field already written (1405-1446), and
  `.pointer` of a constant (1449-1477). Then a general loop decides at
  each step by looking ahead (`ends_in_pointer`).
- `loops.rs:2072-2110`, `write`: a second case tree on the shape of the
  steps.
- The parser has a `Path` node for a write alone (`tree.rs`).
- The refusals as not read: "a field of a cell" (1306), "this after a
  cell" (1309), "this after a field written" (1444), "a step after the
  address of a constant" (1468), "the address of a field of a local"
  (1597), "an index after a field or a call" (1619), and "a write
  through a field or an index" (`loops.rs:2103`).

**What is wrong.** `memory.md:118-140` defines one thing, a path: a
variable followed by steps (field, index, `.dereference`), where a step
goes through any number of `Pointer`s. The code has no such thing. Each
combination of steps is a case, and a combination nobody wrote is
refused or misread:

- `probe/places.lus`: `at.dereference.left` is LUS9003, "a field of a
  cell". The specification says `p.dereference.x` is `p.x`.
- `probe/write.lus`: `h.items[i]`, where `items` is a `Pointer` to an
  array, is LUS9003, "an index after a field or a call". It is the
  specification's own example, `vector.buffer[i]`.
- `probe/write.lus`: `mutable w.pair.left = 5;` on a local with no
  address gets LUS2011 "`.dereference` names the cell an address points
  to, and this is no `Pointer`". The program is valid
  (`memory.md:171-189`, a field at any depth), and the error names a
  step the program never wrote. The two-field write falls into
  `written_through`, which assumes an address.

**The better structure.** A path is walked once into a `Place`:

- a root: a local, a local with a cell, an address value, a constant;
- the steps: `Field(n)`, `Index(i)`, `Deref`, each typed as it is read,
  each marked where it goes through a `Pointer`.

Each use is then one consumer of a place:

- a read: the address part loaded once, then projections on the value;
- a write, `mutable place = e`: a cell write, or the field of a record
  (`records.rs`);
- an address, `.pointer`;
- an erased projection, where `x[i].pointer` is `at_cell` (`memory.md`).

The primitives exist already: `cells::field_address`, `cells::element`,
`read_at`, and `records::field_written`. Only their composition is case
by case. This is rustc's MIR place (`Place { local, projection: [Deref,
Field, Index] }`), and C's lvalue. Whether a step touches memory is
answered by the step, not by looking ahead. The read and write sides
then share one text, as `call.rs` gave the entries of calls, tuples and
patterns one text.

**What it touches.** `expression.rs`, `operand`: a place builder of
about 200 lines and three short consumers. `loops.rs`, `write`: the
case tree goes. `cells.rs` and `records.rs` keep their primitives. The
boundary is shared with the review of memory.

**What it makes easier.**

- 24d: arrays by range and by cell are steps of an address.
- 24e: `mutable p.dereference = .D(...)`.
- 25: `mutable name.dereference = e;` of a top-level name. Today it is
  LUS2040, because `written_through` reads a local alone.
- Every place the specification already allows and the probes refuse.

---

## 3. The end of a statement chains its deciders by hand, with three result types, and only some of them wait

**What is there.**

- `unify.rs:474-640`, `settle`. The stages run in this order: one value,
  the table of instances, a hypothesis, `decided`, `contents::full`,
  `valid::valid`, `valid::kept`, then the default. At the end of the
  definition (`at_last`) only `decided` is tried (lines 520-530).
- `decided.rs:111-177`: a second chain inside `decided`, of
  `judgment`, `lexicographic`, `equality` and the arithmetic.
- Three result enums for one idea: `decided::Decided {Filled, NotAGoal,
  Fails}`, `contents::Decided {Other, Full, NotFull}` and `valid::Decided
  {Other, Valid, Fails}`.
- Only `decided` waits on an unknown and is asked again
  (`Waits::Decision`, `kept_decisions`). A goal of `Full`, `Valid` or
  `Kept` whose type waits is not taken up at the end of the definition.
- The pair `stand_under(refined)` and restore is written out six times
  in `settle`.

**What is wrong.** The specification lists more decided holes
(`proofs.md:15-25`): `NoSize`, `NoMask` (phase 25) and `Plain` (24f),
"and a function type to one of those, decided under its parameters as
hypotheses". As it stands, each one adds:

- a branch in `settle`;
- a result enum;
- its own choice of whether it waits;
- its own handling of the function type around the goal. `equality.rs`
  already handles `Not(Equal(..))` on its own.

The order and the waiting are facts of the driver, but each decider
holds them for itself.

**The better structure.** One interface, `decide(check, own, goal) ->
Proved | Fails(Code, Message) | NotMine | Waits(Unknown)`. Deciders are
chosen by the head of the goal, which is the role of its former, so this
pairs with finding 1. The driver does once, for every decider:

- the stand under the refinement;
- `in_own_scope`;
- the wait and the asking again;
- the pass at the end of the definition;
- the function type: open its binders as hypotheses, decide the result,
  wrap it in a lambda.

The order of the stages (one value, table, hypothesis, deciders by head,
default) is written once. Lean dispatches its automation by the head of
the goal (discrimination trees for `simp` and instances), and Agda
blocks every postponed problem on a meta the same way. The wait lists
here (`walk.rs`, `unify.rs`) are that mechanism already, used by one
decider only.

**What it touches.** `settle`, ~170 lines down to ~60; the entry of
`decided.rs`; and a thin adapter in `contents.rs`, `valid.rs`,
`judgment.rs` and `equality.rs`. Small to medium.

**What it makes easier.** `NoSize`, `NoMask`, `Plain` and `depth`:
each is one decider, with waiting and the function type at no cost.

---

## 4. `Elaboration` is one struct of about 90 fields; its rollback covers a fifth of them

**What is there.** `elaboration.rs:340-562`. Nearly every field is
`pub(crate)`, written by a dozen modules, and the fields mix five
lifetimes:

- **the run:** `names`, `program`;
- **the block:** `writer`, `reasons`, `decided`, `cycles`,
  `diagnostics`, `places`, `lifted`, `known_owed`;
- **the statement:** `unsettled`, `fronts`, `held_late`,
  `reservations_open`;
- **the lexical context:** `scope`, five `self_*` fields, and about
  twelve parallel stacks: `loops`, `selves`, `ends`, `meetings`,
  `fuels`, `block_types`, `sequences_ended`, `statements_open`,
  `closed`, `local_members`, and others;
- **memory state:** `cells`, `thawed`, `written_fields`,
  `address_taken`, `calls`.

An `Attempt` takes back unknowns, settled steps, kinds, wakes and made
unknowns, with the kernel's checkpoint (`Undo`, line 305). `measure.rs`
tries its candidates under attempts, and `equality.rs` probes under
them.

**What is wrong.**

- Whatever an attempt appends outside the trail stays when the attempt
  is given up: a diagnostic, a reason, a lean, a cell. That it never
  happens rests on each attempt knowing it, not on the types.
- The parallel stacks must stay aligned by hand: 20 pushes and pops
  across `expression.rs`, `loops.rs`, `front.rs` and `rows.rs`, plus 14
  manual saves of the `self_*` fields.
- Phase 24g names the need itself: "every log the elaboration appends
  to held in one value a round is given empty and that is absorbed by a
  function naming each field, so a log added later does not compile
  until it says how it is kept". That cannot be written over this
  struct as it is.

**The better structure.** Split by lifetime:

- a `Context`: one stack of `Frame`s, an enum of `Block`,
  `Function { self.. }`, `Loop`, `Label`, `Branch` and `Match`, in place
  of the parallel stacks;
- the `Unknowns` with their trail;
- a `Logs` value with an exhaustive `absorb` and `truncate`, which is
  what 24g asks;
- the results of the block.

An attempt then saves and restores `Logs` and `Unknowns` together. Lean
4 separates `Term.Context` (read only) from `Term.State`, and backtracks
by saving and restoring the whole state (`saveState`/`restoreState`,
over persistent maps). rustc keeps a `FnCtxt` per body over an
`InferCtxt` that has snapshots.

**What it touches.** Many files, mechanically. Best done with 24g,
which needs it.

---

## 5. `expression.rs` holds eight subjects in 4,911 lines

- casts and equal types (4298-4760: `transport`, `cast_over`,
  `family_of`, `equation_in_scope`, `decided_equation`, `differing`,
  `cast_where_equal`);
- blocks and statements (3268-3940);
- functions and lambdas (3940-4300);
- signatures and the holes of their arguments (2405-2700);
- tuples (2699-2995);
- constructors (2062-2380);
- calls (1825-2060);
- operands and places (1262-1630).

Nearly every new form touches the file. Split it by subject, after
finding 2 turns `operand` into a `place.rs`. One misplaced comment
shows the drift: the doc above `equal_in_file` (line 2993) is the doc
of `operand`. Small, low risk.

## 6. LUS9003 means three things

- `code.rs:165` defines it as "an error inside the compiler, or the
  budget of facts of an arithmetic passed".
- `not_read` (`expression.rs:89`) uses it for a form that is simply not
  built yet, and so does `meetings.rs:1071`.
- `proofs.md:239` makes passing the budget of facts LUS9003, while
  `errors.md:93` makes passing any budget LUS9002.
- The test of meetings counts LUS9003 as a fault of the compiler.

A known gap, a budget and a fault should be three codes: one for "not
read yet" with its phase, LUS9002 for every budget, and LUS9003 for
faults alone. Small.

## 7. Documents that copy each other drift

- `luminus_elaborator/CLAUDE.md` is 584 lines, and restates in prose
  each module's header.
- The header of `literals.rs` still says floats, parts, strings and
  arrays are not read. The crate document (lines 61-85) says they are,
  and the probes agree.
- `names.rs:184` says `knows` is the prelude and `fixed_integers`. The
  code makes it every `std` module (finding 1.1).

The crate document should say what the crate is for and give one line
per module, and leave the rest to the headers (`CLAUDE.md`, "each thing
lives next to the code it is about"). Small.

---

## 8. What should stay as it is

- **Rules in the kernel, drivers outside.** One text per rule, run by
  `Check<R>`, with `Typed` and `Expected` made only by rules. A rule the
  elaborator needs changes in the kernel. This is what lets the kernel
  be an oracle; nothing here argues against it.
- **Unknowns.** Scoped and applied to nothing, solved by Miller's
  pattern rule with pruning and inversion (`unify.rs`). Waits hang on
  the unknown, as an attributed variable's goals do. A walk that waits
  is kept and taken up where it stood, never walked again, as Agda's
  postponed problems are and Lean's re-elaboration is not (`walk.rs`).
  The scope is a rerooted persistent structure (`elaboration.rs`). Each
  costs what it touches. Only five steps can wait, which is the right
  size.
- **Rows** (`rows.rs`): Maranget's decision trees with the default
  matrix, the leaves counted exactly before writing, and a shared body
  as a join point. A `match` costs its rows, not its type.
- **Termination:** strongly connected parts and Bulwahn's columns
  (`termination.rs`), with `join_order` shared with loops and measures
  (`measure.rs:641`, `loops.rs:1073`), and the measure after Lean's
  `GuessLex`. The specification's choice of no inferred measure at the
  top level (`values.md:797-806`) keeps a body read once, and the
  program can be written another way at no cost.
- **Blocks and modules.** Strongly connected parts of mentions, ordered
  by Kahn with a heap (`blocks.rs`). The graph of modules is read from
  syntax (`reaches`), which is sound because a root is hidden only by
  syntax. A module is never a term, a field is one lookup, and the
  prelude is the last scope, as in rustc. `writes_cells` is the one
  exception (finding 1.2).
- **The calls:** one reading of entries for calls, constructors,
  tuples, lambdas and patterns (`call.rs`).
- **Statements in front:** a new value is named in front of its
  statement (`front.rs`), so a body stays one flat sequence.
- **`luminus_syntax`:** nodes in preorder in flat arrays, places
  counted from their statement (Zig, Carbon), and forms read on demand.
  An edit before a statement moves nothing inside it.
- **`luminus_decide`:** the simplex of Dutertre and de Moura with
  certificates the kernel checks by arithmetic. The congruence closure
  is trusted for nothing, and its explanation is written as a term the
  kernel types. `equality.rs` gives the reason it is no step
  certificate: the rows of `Equal` already state injectivity, so a step
  checker would state it twice.
- **`luminus_diagnostics`:** a message is a template with named values,
  and each code is one row tested against the headings of `language/`.
- **`luminus_cli`:** the run ordered by height, a wave of files at a
  time, and `check` as a library that the tests call in process.
- **`Known` in the kernel:** a block states its known members and the
  kernel checks their shape. Finding 1 changes who makes the statement,
  not this.
- **The home of a number:** `library_member_in`, which finds a
  number's operations in the module of its type's former, is the right
  instinct, and the registry of finding 1 generalises it.

The second copy of the library, `tests/std`, is a subset of `library/`.
It is known and planned to go (`tests/CLAUDE.md`). Finding 1 removes
the spelling coupling that makes the switch risky.
