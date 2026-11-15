# Unit 20: declared judgments, part two: `NoSize`, `Plain`, of its thread

Branch `unit/20-d2qhvo`. Session #1007.

## Rows

| Row | Program | Closed by |
|---|---|---|
| a6.22 | `a6/p2/nosize.lus` → `tests/judgments/nosize.lus` | `NoSize` a judgment of the walk, LUS3003 |
| a6.30 | `a6/p2/plain.lus` → `tests/judgments/plain.lus` | `Plain` a judgment of the walk, LUS3005; instances at `FixedInteger`, `Byte`, `Array` |
| a5.30 | `a5/m2/masks.lus` → `tests/concurrency/masks.lus` | `NoMask` a judgment of the walk; LUS4025 at a field of a `type` |
| a5.26 | `library/memory.lus` `malloc`'s law `plain` | the `NoMask` hole decided |
| unit 25 | a decided term that names a hypothesis it never reads | the rule that a proof reads every hypothesis it names |
| s1 f5 | the frame mark's flags of `Check` | folded: `Frame` is of its thread, the flags and LUS4031 go |

No row needs a later unit. `Plain(Unaligned(T))` is not in a row and needs
`rep` at `Unaligned` (kernel `rep.rs` lacks it): it stays without an
instance, so it fails closed, and goes in the report.

## What it stands on (on `main`)

- The walk of a type and its driver: kernel `rules/walk.rs` (`Property`,
  `Shape`, `Part`, the memo, cycles).
- The judgments on the walk: kernel `rules/judgment.rs` (`Judging`,
  `judge_type`, `declared`, `waiting`), `Judgment` in `luminus_terms`
  `form.rs` with `of`, `answered_by`, `of_declared`.
- Unit 19's leaf at a declared former: `Check::instance_premises`,
  `Check::instance_at`, `Known::Instance` checked by `is_instance`
  (kernel `known.rs`); the instance read through `Stating::Instance`.
- The decided term: kernel `rules/decided.rs` (`decided`, `judged`), the
  reading (`reading.rs`, `Reading`, `Source`), the certificate
  (`certificate.rs`, `refutes`).
- The driver of deciders: elaborator `deciders.rs` (`TABLE`, `Goal`,
  `Answer`), the decider of judgments `judgment.rs` (`judged`,
  `judgment_head`, `instance`), the arithmetic `decided.rs` (`used`).
- Roles: elaborator `roles.rs`, `definition.rs` `state_role`.
- Layout: kernel `layout.rs` (which fields take no byte), `matching.rs`
  `needs_tag`, `built.rs` (`constructors_built`), `Check::alone`.
- The frame mark: `Check::frame_taken`, `frame_binder` (`check.rs`), the
  rule of a call (`typing.rs` `mark_binder`, `held_in_hand`),
  `typed.rs` `Made::frame`, `known.rs` `holds_frame`, `walk.rs` `HoldsFrame`.

## What it adds, and the shape others call it by

- `Judgment::{NoSize, Plain, NoMask}` (`luminus_terms`), each with its
  `Known` role and the elaborator's `Role`; `Judgment::of_declared` says
  which class answers alone. Units 26 and 44 read them as they read
  `Objective`.
- `Check::judgment_goal` reads a goal's head a step at a time, so a
  definition stated `NoSize` or `Plain` is a goal of its judgment before
  it unfolds. Whoever asks "is this type a judgment goal" keeps calling it.
- `Check::of_its_thread(type_) -> Option<Value>`: the part of a type that
  mentions a former of its thread (the `NoMask` walk with every variable
  holding), asked of each field of a `type` at its admission (LUS4025).
  Unit 44 gives `Obligations` no instance and gets LUS4025 for free.
- `Reading::named(&Certificate) -> Vec<usize>` (kernel `reading.rs`): the
  hypotheses a certificate names. The kernel's rule and the elaborator's
  term both read this one function; the elaborator's `used` goes.

## The design

**One walk, three more judgments.** Each is a judgment of `Judging`
(`judgment.rs`): which parts it enters, its leaf, and the class that
answers alone at a declared former. A fact `J(X)` in scope answers a part
first, as for `Objective`.

- `NoSize`: enters a field in the program (not held at `ghost` or
  `tracked`, not of a type of one of those classes, by the one predicate
  `layout.rs` reads, shared). Leaves: a sort and a function type that does
  not run hold, a function type that runs is a word and fails; a `type`
  with no constructor that can be built holds, one that needs a tag and has
  two that can be built fails, otherwise the fields of each that can be
  built; a declared former of class `ghost`, `tracked` or `proposition`
  holds, one of class `free` or `linear` holds by an instance of `NoSize`
  (none at `FixedInteger`, `Byte`, `Pointer`: they have bytes); a variable
  by a fact, or by its sort `ghost`, `tracked` or `proposition`. LUS3003
  names the part.
- `Plain`: enters every field, and a field held at `ghost` or `tracked`
  or of such a class fails; a `type` holds by its one constructor left
  that can be built (`Check::alone`), so a tag fails, and so does a type
  of no value (zerocopy's `FromBytes` and bytemuck's `AnyBitPattern` both
  ask an inhabited type); a sort, a function type and a declared former of
  class `ghost`, `tracked` or `proposition` fail; one of class `free` or
  `linear` holds by an instance of `Plain`. A variable by a fact alone.
  LUS3005.
- `NoMask`: as `Objective` enters; a part held at `ghost` holds; a
  declared former of class `free` or `linear` holds as its entered
  arguments, `ghost` and `proposition` hold, `tracked` holds by an
  instance of `NoMask`. A variable by a fact, or by a sort that is not
  `tracked Type` or `Type`. LUS4025.

**Defaults fail closed.** At a declared former with no instance the
judgment fails. Rust's opt-out `Send` let `MutexGuard<Cell<_>>` be `Sync`
(rust-lang/rust#41622) because a structure alone missed a reason; a raw
pointer is `!Send` so forgetting an impl fails closed. zerocopy and
bytemuck likewise need a declared impl for what the derive cannot see.
So `Mask`, `Opened`, `Blocking`, `Frame` and `Effects` get no `NoMask`
instance, and every other `tracked` former of the library does: `At`,
`Sees`, `Cell`, `Seen`, `Turn`, `SequentialCell`, `RiseCell`, `Stake`,
`Own`, `Access`, `Shell`, `Allocation`, `Prophecy`, `Trade`. `Effects` is
the trace of one thread, forked by `spawn`, so it is of its thread.

**The definition and its judgment.** `NoSize` and `Plain` stay
definitions (decided arithmetic reads `NoSize(T)` as its equation, and
`device.read` applies `Plain(T)` as its function). A decided term of
either is checked by the walk, trusted to prove what the definition
states, as `proofs.md` says; `model/README.md` states it beside
`NoMask`. An instance at a `free` or `linear` former is a definition that
proves the definition (`Plain` at `FixedInteger` by `Valid` under the two
binders, at `Array` from `array_of_plain_is_plain`; `NoSize` at `Array`
and `Unaligned` by arithmetic), so the walk trusts only its reading of
records, tuples and tags, which `compilation.md`, Layout, states.

**An instance does not narrow a binder.** `is_instance` checks the
binders are the former's, in order, but not their types: an instance
over `T: free Type` at `Array(T: linear Type, n)` is applied to a linear
`T` by `instance_premises` with no check. The fix is at its cause: each
binder's type converts with the former's at the binders before.

**LUS4025 at a field.** "Mentions" (`concurrency.md`, Masks) is the
`NoMask` walk where a variable holds: a field of type `T` mentions
nothing, and a `NoMask(S)` asked where the type is used reads through
`S`'s fields at its arguments. `spawn`, an invariant and `Trade` already
take `NoMask` as a premise (`threads.lus`, `invariant.lus`,
`trade.lus`), now decided. This is Rust's split: `Send` is asked where a
value crosses, not where a type is declared, and a type's fields are read
structurally at its arguments.

**The frame mark folds in (`s1 f5`).** The mark has no name, the checker
writes `end_cell` at each end of its scope, and the count uses it once:
a mark given anywhere else leaves that `end_cell` without it, which the
count refuses, and one handed into a function that gives it back is
harmless. What the flags add beyond the count is that a value holding a
mark is no field and crosses to no thread, which is now `Frame` having
no `NoMask` instance. So `frame_taken`, `frame_binder`, `mark_binder`,
`Made::frame`, `holds_frame`, `HoldsFrame` and LUS4031 go. `held`
(`held_in_hand`) stays: it asks a name in hand, not where a value goes.
Osvald et al. (OOPSLA 2016) make such a value second-class, never
returned; a `Mask` is returned by every function that opens, so the two
are one property only because the count already keeps the mark from
being returned.

**A proof reads every hypothesis it names.** In `decided.rs`:
- arithmetic: every hypothesis is named by a step of the certificate
  (`Reading::named`), not only read into the problem;
- a judgment: every hypothesis holds at some part the walk asks (each
  part asks every fact, and marks each that holds). One comparison for
  each fact at each part, as the walk already pays.
The elaborator writes such terms: a certificate found over the
hypotheses used is searched again until it names all of them (each
round only drops); the decider of a judgment already holds only facts
used. Unit 25b (#1006) states the type of each hypothesis on the term:
the two rules read one list of hypotheses; settled with #1006 before
building.

## Cost

Each judgment is one visit of each part the walk enters, a fact
compared at each part, as `Objective`; the tag of a `type` is
`needs_tag`, kept by former for the check; what can be built is
`built.rs`'s memo. LUS4025 is one walk of each field type at admission,
O(the parts). The rule on hypotheses is O(the steps of the certificate)
and O(facts × parts) for a judgment.

## Library and model

- `#[role(NoSize)]`, `#[role(Plain)]`, `#[role(NoMask)]`.
- `Plain` instances: `FixedInteger`, `Byte`, `Array` (premise `Plain(T)`;
  `array_of_plain_is_plain` taken to `linear` `T` and to a size of 0).
- `NoSize` instances: `Array`, `Unaligned` (premise `NoSize(T)`).
- `NoMask` instances: the `tracked` formers listed above, each an
  `external` with its row in `model/README.md` (`NoMask` is `True` in
  the model).

## Tests

The four programs of the rows, a field holding a `Frame`-like former of
its thread (LUS4025), an instance that narrows a binder (refused), and an
oracle mutant: a decided term with a hypothesis added that nothing
reads, refused by the kernel.
