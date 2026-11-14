# The rules: a review of their structure

Part reviewed: `compiler/crates/luminus_kernel` (51,000 lines),
`luminus_terms` (6,900) and `luminus_structures` (2,600), against
`language/` and the phases still owed (`scratchpad/foundation/phases.md`,
24d to 26). Paths below are under `compiler/crates/` unless they start
with `language/` or `library/`.

The core of the kernel has the right structure and should stay: one text
of each rule with two drivers, certificates the proposer states and the
kernel checks, a heap machine for evaluation, refinement by unification
in `match`. What is wrong sits at the edges, where the rules meet the
library and where one analysis was added beside another of the same
shape. Seven findings, the one that simplifies or unblocks the most
first. Four were settled with the built compiler; the programs are given
inline.

## 1. Seven walks over the parts of a type

**What is there.** Several rules ask a question of every part of a type,
and each walks the type itself:

- the class of a type: `luminus_kernel/src/rules/class.rs`, with the
  stack `classes_inside` and four flags on `Check`
  (`rules/check.rs:19-36`) and the memo `Region::classes`; a `type` met
  again at other arguments adds nothing where the arguments that differ
  are types of one known class;
- whether a type may hold a code address: `rules/action.rs:449-526`
  (`holds_code`), with its own stack `codes_inside` and memo
  `Region::codes`; a `type` met again at other arguments answers yes;
- `Objective`, `Splits`, `Capturable` and the reach of `depth`:
  `rules/judgment.rs`, with its own `inside` (`:162`); a greatest fixed
  point, and a `type` met again at other arguments is read again;
- whether a type has one value: twice, `rules/convert.rs:1600`
  (`has_one_value`, for eta) and `rules/typing.rs:2359`
  (`one_value_inside`, to build the value). They answer differently for a
  function type into a type of one value: the first says one value, the
  second none;
- whether a type holds a frame mark: `rules/known.rs:789`
  (`holds_frame`), tuple types only;
- `needs_tag` (`rules/matching.rs:1563`, memo `Region::tags`), the
  layout (`rules/layout.rs`, stuck at a type that holds itself) and
  positivity (`rules/positive.rs`).

**What is wrong.** Each one opens a type to its weak head, finds the
fields of each constructor at the parameters, reads a `match` that waits
branch by branch, reads a declared former by a table, detects a cycle
and keeps a memo. Three different rules answer what a `type` met again
at other arguments gives. Two of the walks answer one question two ways.
The phases owed add more of the same: `NoMask` and "never stored"
(LUS4025, `language/concurrency.md`, "the walk of Depth" but inside a
function type, the sides of a `Trade` and a `ghost` type), `Obligations`
never stored (the rule of waits), `Plain(T)` (24f), the positivity of
`Trade`, the wand and `NoMask` (phase 25), the tag of a variant in a cell
(24e). Each would be another copy with its own cycle rule.

**The better structure.** One decomposition and one driver. The
decomposition gives, for a type at its weak head, its parts and what
each is: a sort, a proposition, a function type with its kind and
binders, the fields of a tuple type with their marks, the fields of each
constructor of a `type` at its parameters, a declared former with its
arguments, the branches of a `match` that waits, or an opaque neutral.
It is to types what `Form::parts` already is to terms ("the one table of
the parts of a form"). The driver owns the memo, the stack of types met
and the fixed point. A property gives its answer at a leaf, how the
parts combine, and whether a cycle reads as least (class) or greatest
(judgments). A property that builds a value, as the layout and the one
value do, uses the same decomposition with its own algebra.

rustc did this for the same reason: the parts of a type for every
structural trait (auto traits, `Sized`, `Copy`) come from one place,
`rustc_next_trait_solver/src/solve/assembly/structural_traits.rs`, and
their cycles from one search graph, coinductive for auto traits.
`class.rs` and `judgment.rs` already cite that search graph for their
cycles; each has its own copy of it.

**What it touches.** `class.rs`, `judgment.rs`, `action.rs`
(`holds_code`), `known.rs` (`holds_frame`), `convert.rs` and
`typing.rs` (one value), `matching.rs` (`needs_tag`), the walk of
`layout.rs`; the flags `class_*` and `codes_inside` of `Check`; the memos
`classes`, `codes` and `tags` become one memo keyed by the property and
the type, which the collection is shown once. A new module of about 600
lines, and some 1,500 lines less where the walks were.

**What it makes easier.** `NoMask`, the obligations never stored,
`Plain(T)` and the positivity of the formers that read a property become
a property each, about a hundred lines, with the cycle rule of all the
others. Nested types (`Nest(T)` holding `Nest((T, T))`) are then read
one way everywhere.

## 2. A library member gets its role by its spelling, and loses it in silence

**What is there.** `luminus_elaborator/src/definition.rs:847`
(`state_known`) gives a `Known` to any top-level member of any file under
`std` whose name is a spelling in `luminus_elaborator/src/library.rs`.
The kernel checks the shape (`rules/known.rs:107`). Where the shape
fails, `definition.rs:1259-1262` removes the statement and says nothing.
The judgments, the layout row and the memory role of 23 declared formers
are a table by name in the compiler (`definition.rs:778`,
`judged_former`). `language/proofs.md` (`Splits`, `Objective`) lists the
same formers by name a second time. The companions of a fraction type
are found by lists of names, one for `Part` and one for `Rational`
(`luminus_elaborator/src/elaboration.rs:1482-1530`).

**Shown with the compiler.** A copy of `tests/std` whose `natural_sum`
is the same function written by recursion on `b`:

```lus
natural_sum = function (a: Natural, b: Natural) -> Natural {
    match b { .Zero { a } .Successor(b1) { .Successor(self(a, b1)) } }
};
```

No error at the declaration. The member is no longer the sum computed in
binary, lemmas of the prelude fail far from it, and a program that
checked in 0.06 s,

```lus
Sized = type (n: Natural) { () };
big = function (value: Sized(100000000000 + 100000000000)) -> Sized(200000000000) { value };
```

fails with LUS9002 after 39 s.

**What is wrong.** A role found by a spelling is a case handled by name.
A role dropped in silence changes answers far from its cause, which is
what "a shortcut may save work, never change an answer" forbids. A
program cannot declare a fraction type of its own, since the names of
the two that exist are listed. Each declared former phase 25 adds is an
edit of the compiler's table and of the list in `proofs.md`.

**The better structure.** The library states the role where it declares
the member, and a role whose shape fails is an error there. This is
Rocq's `Register Coq.Init.Logic.eq as core.eq.type` and its `Primitive`
declarations, whose types the kernel checks, and Lean's builtin
attributes. A declared former states its judgments and its layout row
with its declaration, as rustc's library writes `impl !Send for Rc<T>`
next to `Rc` and the compiler holds no list. The specification then
states each rule once ("a declared former is read as its declaration
states, and otherwise by its class") and the lists move to the library
files. The kernel keeps `Known` and `stated_known` as they are: checking
the equations of `natural_sum` is stronger than Lean 4, whose kernel
computes `Nat.add` in GMP by name and checks nothing of its definition.

**What it touches.** An attribute in `luminus_syntax`; `state_known` and
`judged_former` read it, and `library.rs` keeps the names of operators,
literals and traits; the library files gain their roles;
`language/proofs.md` and `language/library.md` state the rule once. The
kernel does not change.

**What it makes easier.** What phase 25 asks of the library is declared
there. LUS4024 asks which calls are "one atomic instruction": a role of
the functions of `atomic.lus`. LUS4026 is a table of the orders each
instruction admits (`language/concurrency.md`, Atomics), but each order
is already a key, `order: constant MemoryOrder` (`library/atomic.lus:460`
and others): a type of the orders a `load` admits, or a decided proof
binder, makes the table a type error and the compiler holds none.

## 3. One operation is declared three ways and read by two readers

**What is there.** The operations of a number system are three enums of
`luminus_terms/src/form.rs`: `Computed` (`:790`, the `Natural`: sum,
product, signed difference), `Interpreted` (the `Integer`: sum,
negation, product, quotients, minimum), and `FractionFunction` with
`FractionOrder` (`Part` and `Rational`: sum, product, negation,
difference, inverse). Each is checked by its own method in `known.rs`
and `reading.rs`. Two readers turn the heads of a number into a form:
`rules/arithmetic.rs:297` (`linear`, for conversion) and
`rules/reading.rs:2415` (`read_number`, for decided arithmetic). Each
reads closed layers, `.NonNegative` and `.Negative`, the sum, the signed
difference and the product, with its own coefficients and its own atoms.

**Shown with the compiler.** `language/theory.md:575` says two
`Integer`s convert where they are one linear form, with `+`, the `-` of
`Integer` and `integer_negation` read. The compiler refuses:

```lus
natural_ok = function (a: Natural, b: Natural) -> Equal(a + b, b + a) { .Reflexivity };          // accepted
integer_sum = function (a: Integer, b: Integer) -> Equal(a + b, b + a) { .Reflexivity };          // LUS2001
negation = function (a: Integer) -> Equal(integer_negation(integer_negation(a)), a) { .Reflexivity }; // LUS2001
```

The cause is the split: conversion reads `Computed` members only, and
the operations of the `Integer` are stated `Interpreted`, which only
decided arithmetic reads. No test covers it: `tests/literals/arithmetic.lus`
tests `signed_difference` alone.

**The better structure.** One role, an operation of a number system,
whatever the system (the `Natural`, the `Integer`, a fraction type). The
check of the role follows how the system is built: equations by
conversion for the `Natural`, reading at each run of constructors for
the others, as today. One reader of the heads, with the product as its
parameter: by a closed factor only for conversion, which keeps its forms
linear and its cost linear; multiplied out for decided arithmetic. The
step in binary reads the same role for the `Natural`.

**What it touches.** The three enums of `luminus_terms` become one;
`stated_computed`, `stated_interpreted` and `stated_fraction_*`
(`known.rs`, `reading.rs`); the reading of numbers in `arithmetic.rs`
and `reading.rs`; `operate` in `numbers.rs`; `state_known` in the
elaborator. One to two thousand lines touched, fewer after.

**What it makes easier.** An operation added to a system, as the bit
operations of the fixed integers, is one row read by conversion
and by decided arithmetic. The specification's conversion of the
`Integer` holds.

## 4. What a block states it read: six tables and seven hooks, written twice

**What is there.** `luminus_kernel/src/oracle/admit.rs:492-580`
(`Stated`) sorts the mentions a block states into six maps: rules,
numbers, fractions, floats, rep words, laws. `rules/run.rs` has a method
for each, and one more: `rule_read` (`:217`), `number_read` (`:227`),
`literal_of_bits` (`:241`), `rep_word` (`:249`), `fraction` (`:263`),
`fraction_law` (`:272`), `content_of` (`:355`). The elaborator answers
each (`luminus_elaborator/src/elaboration.rs:1386-1530`) by finding a
member by its spelling and checking that its `Known` names the member
asked.

**What is wrong.** It is one question each time: the mention of the
member stated role K of member X. A rule that writes a member of the
library into a term costs a map, a hook and a lookup by name on each
side. The phases owed add such rules (`Exited`, the facts of
`tokens.md`, the obligations).

**The better structure.** One key, the kind of a role and the member it
names, and one hook, `Run::stated(key)`. The kernel builds the map from
`Block::rules` as it does now, in one loop. The elaborator answers from
an index of the roles of a module by the member each names, made once
when the module is frozen, in place of the spellings. This needs
finding 2 for the elaborator's half; the kernel's half stands alone.

**What it touches.** `admit.rs`, `run.rs`, the callers in `equality.rs`,
`floats.rs`, `rep.rs`, `reading.rs`, `computation.rs`, `convert.rs`;
`elaboration.rs`. About 300 lines less.

## 5. A token that stays where it was made: one property for the frame mark and the masks

**What is there.** The frame mark of a local with an address
(`language/memory.md:142-152`, LUS4031) is kept in its frame by two
mutable flags of `Check`, `frame_taken` and `frame_binder`
(`rules/check.rs:47-52`), set by the rule of a call
(`rules/typing.rs:1269`, `:1410-1449`) and by `open_statement`
(`:2782`), and read in `rules/typed.rs:557`. `end_cell` is found by its
role in the rule of a call (`typing.rs:1563`, `mark_binder`), and so is
`held` (`typing.rs:1532`, `held_in_hand`). `holds_frame`
(`known.rs:789`) looks in tuple types only. `language/concurrency.md`
asks the same of `Mask`, `Opened` and `Blocking`, "never stored"
(LUS4025), and the rule of waits adds `Obligations`; none of these is
built.

**What is wrong.** Two rules for one notion: a value that may not leave
the scope that made it. The mark's rule is a protocol of flags between
functions, which no type enforces, written for one library function by
its role. The masks' rule will be a second mechanism.

**The better structure.** A second-class property of a declared former,
stated by the library (finding 2): a value whose type holds one, found by
the walk of finding 1, is never a field of a `type`, never returned,
never captured, never handed to `spawn`. This is the second-class value
of Osvald, Essertel, Wu, González Alayón and Rompf ("Gentrification gone
too far? Affordable 2nd-class values for fun and (co-)effect", OOPSLA
2016), which may be passed down and never escape. The mark then needs
nothing of its own: it is tracked, so it is used once, and second-class,
so it never leaves the frame. The flags go. One choice is the
specification's: the rule accepts handing the mark to a function that
ends the cell, which LUS4031 refuses today; under priority 1 of
`README.md` it should be accepted, since it costs nothing and hides
nothing. What `held` asks, a name in hand, is then a mark of its binder,
stated in the library.

**What it touches.** `memory.md` and `concurrency.md` state one rule;
`typing.rs`, `typed.rs`, `check.rs`, `known.rs` lose the flags and the
two cases by role; a check over the walk of finding 1 and the count.
Medium.

**What it makes easier.** LUS4025 for `Mask`, `Opened`, `Blocking` and
`Obligations` is that one rule with four declarations.

## 6. The replay of the log is one function for every path analysis

**What is there.** `rules/count.rs:2811-3215` (`replay`) is one `match`
over the 32 kinds of `Event`, and `Replay` holds the state of every
analysis at once: the slots of the count, the constant being computed,
the reasons of actions, what may not end, the join points, the fronts and
the splices. `count.rs` is 3,800 lines and also holds the search support
of finding 7.

**What is wrong.** The log and its replay are the right structure: the
rules write events once and both runs replay them by one text. But each
analysis over a path is a few arms in one function and a few fields in
one struct. LUS4024, owed by phase 25, is one more: while an `Opened` of
an atomic invariant is held, what runs is one atomic instruction. That is
a slot filled and not yet used, read at each `Call` on the path.

**The better structure.** An engine over the log that walks the paths
once, branches, joins, fronts, splices and parts walked later, and
analyses that each own their state and their join. This is
`rustc_mir_dataflow`: one `Engine`, and `MaybeInitializedPlaces`, the
borrows and liveness as separate `Analysis` implementations. The count
of uses is one analysis; the closedness of constants, the reasons of
actions and the atomic region are others.

**What it touches.** About a thousand lines of `count.rs` rearranged;
no rule changes. Best done with LUS4024 rather than before.

## 7. Five forms that state their type, each matched in a dozen places

**What is there.** `Form::Field`, `Cut`, `Mend`, `Sized` and `Array`
(`luminus_terms/src/form.rs:1016-1110`) are each a term that states its
type, whose rule derives the type and compares, as a `match` states its
motive. Each is matched at about twenty sites in twelve files: the
store, sharing, freezing, the builder, the block, evaluation,
conversion, levels, typing, quote, and the mutants of the oracle's
tests.

**What is wrong.** What each walk does with them is the same, read the
children, but each form is a case of each walk. Phase 24e owes the cut
of a cell at a constructor, likely one more.

**The better structure.** One form, an operation the checker writes, its
stated type and its parts. A walk that needs only the children treats
it once; the rule dispatches on the operation. This is how LLVM holds
its intrinsics and GHC its primitive operations: a fixed set of
operations under one kind of node.

**What it touches.** `luminus_terms` (`form.rs`, `store.rs`,
`share.rs`, `builder.rs`, `block.rs`), and the matches in the kernel.
Small to medium, and the least urgent here.

## Smaller points

- The search of the elaborator lives in `rules/`: `Check::spent`,
  `spent_through_field`, `as_at`, `found_at`, `probe` and
  `opened_into_names` (`rules/count.rs:1630`, `:1663`, `:2264`, `:2301`, `:2309`; `matching.rs:1365`) are
  called only by the elaborator. The crate's own layout puts what only a
  writing run reaches in `writer/`, behind `Writes`, so the kernel's run
  cannot reach it by type.
- `rules/typing.rs` (4,700 lines) holds three subjects: the rules, the
  rules of numbers, lists and arrays (`:1861-2290`, which belong with
  `numbers.rs` and `cells.rs`), and the kernel's driver, `infer` and
  `check` (`:3569-4700`).
- `Run` has about 40 methods. After finding 4 the per-role ones go; the rest
  is the boundary the two drivers need.

## What the specification still asks of this part

| Owed | Fits the structure as it is? |
|---|---|
| `NoMask`, never stored, positivity of `Trade`, the wand and `NoMask` (25) | After findings 1 and 5; otherwise two more walks and a second rule |
| LUS4024, the atomic region (25) | After finding 6, and finding 2 for which calls are instructions |
| LUS4026, memory orders (25) | Needs no rule: the library's types of keys (finding 2) |
| Arrays by range and by cell (24d) | Fits: library functions, and the facts of `tokens.md` read as hypotheses |
| A variant in a cell (24e) | The tag through the walk of finding 1; a cut at a constructor is a form (finding 7) |
| `Plain(T)`, `rep` at `Unaligned` and floats (24f) | A property of finding 1; `rep.rs` extends as it is |
| The rule of waits (26) | The turn that waits is a new `Measure` (`termination.rs` says how); `Obligations` is finding 5 |
| A cast of a constructor whose indices do not convert (kernel `CLAUDE.md`, not there yet) | Open: it waits today. "Observational Equality Meets CIC" (TOPLAS 2025) treats indexed families by turning indices into parameters with an equality; the rule chosen decides whether `unify.rs` stays the only reader of indices |
| A list in the left side of a rule | Fits `computation.rs`, `symbol_of` |

## What should stay, and why

- **One text of each rule, two drivers.** `Check<R: Run>`, with `Typed`
  as the certified term of LCF, is what keeps the elaborator and the
  kernel from accepting different programs. Lean has two texts, the
  `isDefEq` of `Meta` and the kernel's, and they disagree at times. The
  cost is a wide boundary: the elaborator calls about 220 methods of
  `Check`.
- **The proposer states, the kernel checks.** Actions with ranks,
  termination lists, the ranks of levels, what may not end, certificates
  of decided arithmetic: each is a search outside and a lookup inside.
- **Roles checked by shape.** `stated_known` and the equations of
  `stated_computed` take nothing of the library on trust. Finding 2
  changes how a role is attached, not this.
- **Evaluation.** Glued evaluation with no substitution, the machine
  with its stack in the heap, the region with its collection, and
  `GrowingStack` for the walks that nest. A program's depth is never the
  thread's.
- **`match` by unification, no recursor; observational equality.** A
  `cast` that is a neutral opened by the rules that compare, and proofs
  told apart by one bit, follow Pujet and Tabareau and keep proof terms
  out of conversion.
- **Flat sequences, join points and labels.** A body of a hundred
  thousand statements is one frame.
- **No signature.** Blocks reach what they import, admitted ones only;
  the rules of computation are a persistent map by head, each reading
  justified by its lemma.
- **`equation.rs`.** A declared function computes by the shape of its
  result type, whatever its name. It is the model of a rule that covers
  by shape; where a new role is tempting, this is often the better
  answer.
- **Decided arithmetic as one reading run twice and a certificate.**
  Rocq's `lia` checks its certificate by reflection, a checker written
  and proved in Gallina and run by the kernel's evaluator. That keeps the
  kernel smaller and costs evaluation at every check; here the check is
  integer arithmetic, which fits the order of `README.md` (speed before
  simplicity).
- **`luminus_terms` and `luminus_structures`.** Interned terms, frozen
  blocks shared with no lock, sites beside the structure, the routines
  of arithmetic in schoolbook form as the trusted base. Each part is
  used and in its place.
