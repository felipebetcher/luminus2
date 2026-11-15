# Unit 19: declared judgments, part one

Plan of unit 19 while it runs. Branch `unit/19-okxid1`.

## Where it starts

| Row | Program | Today |
|-----|---------|-------|
| a1.18 | `a1/p2/attribute_property.lus` | LUS1014: `property` is no attribute. The language now says it by an instance; the row's program is written so |
| a1.19 | `a1/p2/attribute_reaches.lus` | LUS9004 at `#[depth(T)]` |
| a7.8 | `a7/m2/property.lus` | LUS1014, as a1.18 |
| a6.37 | `a6/p2/objective.lus` | LUS1014, as a1.18 |
| a6.32, a6.33 | `a6/p2/depth.lus` | LUS9004 at `#[depth(level)]`; a bound inside the type is LUS3001, not LUS3006 |
| a2.6, a2.7 | `a2/p2/fn_capture_fact.lus` | accepted: nothing emits LUS4028 |
| (#965) | `library/programs/objective_under_refinement.lus` | LUS2008 with an empty message from the call of `at_objective` |

The leaves the walk reads today are `judged_former`
(`definition.rs`), a list of 23 formers by role, stated as
`Known::Former { objective, splits, depth, table, memory }` and read by
`judgment.rs`. A ghost former with no entry is objective by its class.

## What it stands on

- The walk of a type, `luminus_kernel/src/rules/walk.rs`, and the
  property of the judgments, `rules/judgment.rs` (unit 3).
- The table of instances (unit 25): `Elaboration::instance(slot)`
  (`operators.rs`), `Known::Instance` checked at admission
  (`known.rs`, `is_instance`), `Check::instance_at`, keyed by
  `Stating::Instance(judgment)`. Nothing calls `instance_at` yet; this
  unit is the first, and the elaborator's `Run::stated`
  (`elaboration.rs`) does not answer `Stating::Instance` yet.
- The replay of the count, one engine with analyses at hooks
  (`rules/replay.rs`, unit 21), and the log (`rules/count.rs`).
- The deciders' driver (`luminus_elaborator/src/deciders.rs`, unit 18);
  the decider of judgments is `judgment.rs` of the elaborator.

## The design

### The leaf: an instance, looked up, its premises walked

A judgment `J` at a declared former `F` of class `ghost` or `tracked`
holds where the table holds an instance of `J` at `F`; one of class
`free` or `linear` holds as the arguments the walk enters do (unchanged).
`Capturable` reads the instance of `Objective` at a `ghost` former, and
holds at a `tracked` one (a token held at `ghost`). `Splits` holds at a
`ghost` former (no token) and reads the instance of `Splits` at a
`tracked` one, until unit 26 reads `Fractional` there.

An instance's type has one shape, checked at admission (`is_instance`):

```
function (x1: A1, ..., xn: An, p1: J1(X1), ..., pk: Jk(Xk)) -> J(F(x1, ..., xn))
```

the binders of `F` in order, each given to `F` as itself, then premises,
each a judgment at a type. So the kernel applies the instance to the
arguments of the former as they stand, with no search and no
unification, and walks each premise `Ji(Xi)` at its type: in the same
walk where `Ji` is `J`, and by a walk of its own otherwise.

What the kernel is shown, and what it checks:

- **The instance is an `external`:** it is trusted as every `external`
  is, with its row in `model/README.md`. Admission checks its shape.
- **The instance is a definition:** its body is typed against its type
  as any definition: it is proved. Admission checks the same shape.
- **At a leaf, in any check:** the block states it read the instance of
  `J` at `F` (`Stating::Instance(J)`, the mention unit 10b sites by the
  one rule of stated reads). The kernel asks it by the key (O(1)),
  checks the mention is of a member stated `Known::Instance { J, F }`
  (`stated_mention`), reads its type at the arguments (O(binders)) and
  walks the premises. No mention stated: `F` has no instance, the part
  fails. The kernel repeats no search; the table's one entry per slot
  (unit 25's coherence) is what makes the lookup the whole answer.

The elaborator's `Run::stated` answers `Stating::Instance(J)` from the
table (`Elaboration::instance` at the slot of `J`'s role and `F`), and
records the read, so the block states it.

**Why every argument is the binder itself.** An instance at chosen
arguments (`Objective(Lease(1))` alone) would need unification to
apply, and a search over several; and it breaks the structural reading,
as Rust learned: an `impl Send for Foo<u32>` beside the structural rule
for `Foo<T>` is incoherent, which `suspicious_auto_trait_impls`
(rust-lang/rust#93367) flagged and later made an error. What depends on
an argument is a premise, `Objective(T)`, as an `unsafe impl<T: Send>
Send for Box<T>`: Rudra (Bae et al., SOSP 2021) found that most
soundness bugs of `unsafe impl Send/Sync` are a premise left out. Here a
premise is in the instance's type, which the model's lemma states and
the kernel walks, never in a comment.

**Why the instance replaces the walk into the arguments** at a `ghost` or
`tracked` former, and the walk does not also enter its `contained`
arguments: an explicit impl replaces the structural rule in Rust, and
in Iris an `Objective` instance is per connective and per primitive,
with its premises as class arguments (`Objective P → Objective Q →
Objective (P ∗ Q)`), and an unconditional one for `@{V} P` (gpfsl's
`view_at_objective`), whatever `P`. That is `At(P, v)` here: objective
whatever `P`, which a walk into `P` would refuse.

Lean's and Rocq's type classes carry the same side conditions as
instance arguments found by resolution indexed by the head symbol
(discrimination trees, `Hint Mode`); the table by (judgment, former)
is that index with one entry, so the resolution is a lookup and the
kernel can repeat it.

Cost: at a leaf O(1) to look up, O(binders) to read the type, and the
walks of the premises, which the memo of the walk shares.

### `depth(binder)`

`#[depth(binder)]` before an `external` that gives a sort is stated on
its declaration beside its polarities (`Declaration::External`,
`depth: Option<u8>`), trusted as the declaration is. Admission checks
the binder is one, of the `Natural` or of a `type` of two constructors,
the first of no field and the second of one `Natural` (a bound of a
`Mask`). The reach reads it: the number, or the bound. `Reach` and
`Known::Former`'s `objective`, `splits` and `depth` go; `Known::Former`
keeps the backend's table and the formers of memory, which no judgment
reads. `Invariant` states `P = unused` (no value of the fact holds a
`P`), with its row in the table of polarities; the depth of its content
is the level's business, not the fact's. The reach still enters a
`mixed` argument: a bound lost to a polarity left unstated would let an
invariant hold more than its level, while one too many only refuses.

A bound that names a binder inside the type (`reach` gives none) is
LUS3006 where the arithmetic then fails, as the bound of a mask is
(`decided.rs`).

### What no lambda captures (LUS4028)

The count keeps a stack of the lambdas open (a function that is no
join point), each with how many locals the region held where it began,
its kind and its result type. A mention of a local made before the
innermost lambda began is a capture, unless it stands in a type
position (a new `Check::enter_type`, the erased positions of a type:
a binder's, a result, a motive, a hypothesis, the types of a `cast` and
an `ap`), which a lambda resets. A capture is logged as an event even
in an erased position (`Event::Captured`), where no use is logged.

The replay judges each in a new analysis, `replay/captured.rs`:
`Capturable` of the local's type, with the facts of the scope, the
binders whose types are `Objective(X)` or `Capturable(X)`, kept as they
are bound. An erased lambda whose result is objective, judged under its
binders, captures anything (capture by the result). Otherwise a type
`Capturable` refutes or does not decide is `CaptureOfFactNotObjective`,
LUS4028, at the mention. The kernel and the elaborator run the same
replay. Cost: one walk per capture, a comparison per fact in scope at a
part the walk cannot decide.

### The library and the model

- `judged_former` goes; the roles stay for the table and memory.
- An `#[instance] external` of `Objective` at `Stake`, `At`, `Invariant`,
  `Permanent`, `Own`, `Allocation`, `Cell`, `SequentialCell`, `Wrote`,
  `Prophecy`, and at the ghost formers of no binder that were objective
  by class (`Name`, `ThreadId`), and of `Splits` at the tracked formers
  that split today (`Stake`, `Allocation`, `Seen`, `Shell`, and `Access`
  with the premise `Splits(T)`).
- `#[depth(bound)]` on `Mask` and `Trade`.
- A row in `model/README.md` for each external, with the lemma where the
  model has it (gpfsl's objective instances) and `none` with what it
  owes otherwise.

### The oracle (from units 4 and 21)

No mutant yet gives the excuse of an ended path, LUS4024 or LUS4029.
Each is an operator over the count's analyses in `mutants.rs`. Unit 11b
reworks how a mutant is checked; I build these after its step lands,
and tell it what I add to the walk.

## The shapes units 20 and 26 call

- `Check::judged_at_former(judgment, node) -> Option<Judged>` in
  `judgment.rs`: the leaf above, for any `Judgment` whose leaf is an
  instance. A unit that adds a judgment adds its variant to
  `luminus_terms::Judgment` and its answer by class (`of_class`).
- `Known::Instance` with its checked shape (binders of the former, then
  premises).
- The replay's analysis of captures (unit 40 builds the environment of a
  lambda on the same stack of lambdas in `count.rs`).

## Rows' programs, where they go

- `tests/judgments/objective.lus`, `objective_errors.lus`: the instance
  at a former, with and without, and a premise (a1.18, a7.8, a6.37).
- `tests/judgments/depth.lus`, `depth_errors.lus`: `#[depth(binder)]` and
  the bound inside (a1.19, a6.32, a6.33).
- `tests/judgments/capture.lus`: LUS4028 and capture by the result
  (a2.6, a2.7).
- `tests/levels/stated_reads.lus`: an instance read in the middle and at
  the end of its block.
- `tests/judgments/objective_under_refinement.lus` (#965).
