# Phase 21: depth, `Splits`, `Objective`

The plan, for the coordinator to read before anything is built.

## Where things stand

`luminus check --root std=library library`: 146 errors, 40 s. What this
phase owes there:

- `prelude.lus` 1812, LUS2002: the `_` for `Objective(Natural)` that
  `natural_first_pairs_are_accessible` passes;
- `classical.lus` 36, LUS2002: `Nonempty(Member(One))` owes
  `Objective(Member(One))`;
- `prelude.lus` 1766, LUS1004, which block 8 owes: a top-level
  definition called by its name inside a lambda of its own body is not
  in scope (a probe shows it holds with no label too). The order of
  measures stands on `lexicographic_accessible`, so this phase takes it.

The rest of the library that asks these judgments (`arc.lus`,
`invariant.lus`, `mutex.lus`, `trade.lus`, `array_list.lus`,
`memory.lus`) asks them of a type variable, which a fact in scope
answers today, or stops at errors of later phases first.

`Objective` is a known name already (`Known::Objective`): rule 4 reads it,
and positivity reads its argument as positive in none. Nothing decides
a hole of it. `Splits`, `Capturable`, `depth` and `nodes` are plain
externals.

## What the research found

- **The earlier compiler** (`/Users/me/dev/luminus`, `lus_kernel/src/formation.rs`
  against `lus_core/src/walk.rs`) wrote one walk twice, for the search
  and for the kernel, each function of the kernel "mirrors" one of the
  core. The evidence was nothing: the kernel ran the judgment again
  under the facts the term held. `depth` was a made atom whose
  certificate listed the bounds, which the kernel computed again and
  compared. Its defects were all in the walk: a proposition read
  through its recursion (59bed0f2a), a `match` read on the predecessors
  of both its numbers to the limit (97b089d2a), a fact of the whole
  type not asked (a84bacdaa), nested types past a limit of 10,000
  formers, fixed by remembering a type read to its end.
- **Rust's auto traits** (`rustc_next_trait_solver`,
  `assembly/structural_traits.rs`, `instantiate_constituent_tys_for_auto_trait`;
  `search_graph/mod.rs`) are the same judgment: a type has it where
  every constituent has it, a cycle at the same arguments holds
  (coinduction), a type parameter has no structural answer and only a
  where-clause in scope answers, and an explicit impl, positive or
  negative, replaces the structure. The evidence is the impls and
  where-clauses used. Coinduction is sound there because the judgment
  implies nothing else (no supertrait, rust-lang/rust#29859). So it is
  here: `Objective`, `Splits` and `Capturable` imply no other fact.
- **Iris and Pulse** state `Objective` and `placeless` as classes whose
  instances are lemmas, with a function-typed instance for `∃`, the
  shape of `function (n) -> Objective(F(n))`; recursive predicates get
  no instance and are proved by hand. A term of lemmas would need the
  structure as lemmas for every `type`; the kernel as oracle reads the
  type instead.
- **Positivity of a declared former.** Lean and Rocq refuse an opaque
  former around the type being defined; Agda's postulates are mixed
  unless a `POLARITY` pragma, unsafe, says otherwise. `syntax.md` already
  chose: a declared former is positive in each argument of a sort, but
  where the library says otherwise. This phase keeps that rule.
- **The order of measures** is Lean's `GuessLex`
  (`Lean/Elab/PreDefinition/WF/GuessLex.lean`) after Bulwahn, Krauss and
  Nipkow, "Finding lexicographic orders for termination proofs in
  Isabelle/HOL", TPHOLs 2007: a table of calls by measures, each cell
  "goes down", "stays" or neither; a measure that stays or goes down at
  every call left and goes down at one is taken, the calls where it goes
  down are dropped, and so on. Where any order of the measures exists
  the greedy choice finds one, in at most C passes over the C · K table.

## A. One reading of a type for `Objective`, `Splits` and `Capturable`

**One walk, in the kernel** (`luminus_kernel/src/rules/judgment.rs`):
`Check::judge(judgment, type, facts)`, the rules of `proofs.md` as
written, one text that the elaborator runs to search and the kernel to
check. Each part of the type, the whole first, is asked of the facts
before the rules look at it. Then:

- a type of sort `proposition` holds for `Objective` and `Capturable`
  with no look inside; a sort and a function type hold;
- a `type` and a tuple type hold where every field of every
  constructor does, erased ones too; the walk keeps the `type`s it is
  reading, and one met again at parameters that convert holds
  (coinduction), as do one read to its end in this walk and one whose
  parameters differ only in which binders of the walk they name; at
  other parameters it is read again where it stands, under a budget of
  formers nested and in all that only refuses (LUS9002);
- a `match` that waits holds where each branch does; met again on the
  same terms or on pieces its branches bound it holds by induction;
- a declared former is read by what the block states of it (below),
  and otherwise by its class: for `Objective` one of class `ghost` or
  `free` holds and any other not; for `Splits` one of class `tracked`
  does not and any other does; for `Capturable` one of class `tracked`
  holds and any other is read as for `Objective`;
- a variable, an application of one, a projection and a call that does
  not reduce: only a fact answers, and for `Splits` a variable of sort
  `free Type` or `ghost Type`.

The answer is: holds, with the facts it used; fails, with the part
that fails and why (the declared former and where it stands); or waits
on an unknown.

**What a declared former of the library is.** `syntax.md` and
`proofs.md` name the formers whose answer is not that of their class:
`At`, `Stake`, `Own`, `Allocation`, `Cell`, `SequentialCell` and
`Prophecy` are objective though `tracked`; `Frozen`, `In`, `Acquires`
and `Releases` are not though `ghost`; `Thread(R)` is though `linear`;
`Array(T, n)` is where `T` is. `Allocation`, `Stake`, `Seen` and `Shell`
split though `tracked`, `Access` to a cell of `U` where `U` does, and
`Array(T, n)` where `T` does. The block states this as one more known
name, `Known::Former { objective, splits }`, each `ByClass`, `Holds`,
`Fails` or `At(position)`, stated by the elaborator where a module of
`std` declares the name, as `Part` is. `stated_known` checks that the
member is a declared former and that a position is a binder of a sort.
A declared former is the trust boundary already; the statement adds no
trust, since an `external` of type `Objective(F(..))` could say the same.
The facts would be the other way, the library declaring them as
members: it cannot say "not" of a `ghost` former, which the language
needs for `In`.

`A.Owned(..)` of an `Allocator` is a projection of a variable, so only a
fact answers. The trait states one for `Objective` (`memory.lus`, the
field `objective`) and none for `Splits`. I add the field `splits:
function (instance, T, at, part) -> Splits(Owned(instance, at, part)) =
_` beside it, and `proofs.md`'s line becomes that fact. Its instance for
the heap is `Allocation` and is decided. No program written against the
language changes: an allocator whose `Owned` does not split was already
wrong.

**Facts.** A fact is a hypothesis `J(X)` or a function type that ends in
one, and `Capturable` is answered by an `Objective` too. The search
reads the facts of the scope by the head of their type (`unify.rs`,
`Hypotheses`). A function-typed one is read into a left side as a rule
of computation is (`rules_in_force.rs`, `Rule`), matched against the part
by the same walk (`computation.rs`, `match_node`), its binders all
fixed by the match or it does not apply, and the instance compared with
the part by conversion. The term holds each fact used as the instance:
the hypothesis applied to the values found, a term of type `J(part)`.
So the kernel matches nothing: a part holds where a fact's argument
converts with it.

**The decided term.** `Decided { goal, hypotheses, certificate }` with
no words of certificate. The rule of a decided term reads the goal's
head: `Objective`, `Splits` or `Capturable` is judged with the
hypotheses' types as the facts, and must hold; any other goal is read
as now. The rule is one more branch of `decided.rs`; the format of the
term does not change.

**The elaborator.** One more decision at the end of a statement, after
the hypothesis in scope and before arithmetic, for an unknown of a `_`
or of a binder left out with no default whose type is `J(X)`; it waits
on an unknown as a hole of arithmetic does. Errors: LUS3007 for
`Objective` and `Capturable`, with the part and the former; LUS4019 for
`Splits`.

**Positivity.** The known names that read a property of a type are
positive in no argument: `Known::reads_a_property`, for `Objective`,
`Splits` and `Capturable` now and for `Trade`'s `Give` and `NoMask` with
phase 25. `positive.rs` asks it in place of naming `Objective`.

**`!=` deciding two numbers** is `decide_not(P, decide_X_equal(a, b), _)`
(`operators.rs`, `decision`), its `_` an `Objective` of a proposition.

**Tests.** `tests/judgments/`: a `type`, a recursive one at the same
and at other parameters, a tuple, a function type, a stuck `match`, a
fact plain and of function type, the declared formers of `tests/std`,
`Capturable`, each refused with its code; positivity under `Splits`;
`!=` on each number. A new feature of the meetings for the folder. The
oracle: a mutant that states a declared former objective where its
class says not cannot be built (a statement is checked for shape only),
so the operator is a decided judgment whose hypothesis is swapped for
one of another part. Library: 1812 and `classical.lus` 36.

## B. `depth`

The same walk, with a reach in place of a yes: the list of bounds a
type reaches, in the order of the type, each a term of `Natural`.

- `Known::Former` gets `depth`: what its type parameters reach (the
  default), nothing (`Invariant`), a `Mask` bound at a position (`.At(b)`
  reaches `b`, `.Top` is above every level, any other is the atom
  `depth` of the mask), and `Trade`'s: its two types and the number at a
  position. `stated_known` checks the bound's type has the shape of
  `Bound`, a constructor of no field then one of one `Natural`.
- A proposition and an `Invariant` reach nothing; an erased or tracked
  function type what its binders and result reach; a `type` again at
  the same parameters nothing more; a part nothing computes is the
  bound `depth(part)`.
- `depth(P)` in a goal or a hypothesis of arithmetic is read
  (`reading.rs`) as the nested `natural_maximum` of its bounds, `0` for
  none; one whose bound names a binder inside `P` stays an atom. The
  kernel's reading runs the same walk, so no certificate lists the
  bounds.
- The goal `NaturalLess(depth(P), level)` is one goal `NaturalLess(bound,
  level)` per bound: the certificate words are the certificates one
  after another, each after its length. The kernel's `decided` reads
  the goal so where its left side is `depth`.
- A fact that bounds a part, `depth(Y) <= e` or `depth(Y) <
  .Successor(e)`, is an arithmetic hypothesis as it stands; one of
  function type is matched against each atom part as in A, and the
  instance is one more hypothesis of the term.
- LUS3006 names the bound that is not below the level and where it
  was reached.

Tests in `tests/judgments/` with `Mask`, `Trade` and `Invariant` of
`tests/std`, LUS3006, a fact of function type. Library: the `depth`
holes of `arc.lus` and `mutex.lus` that a concrete type reaches.

## C. `nodes`, and the order of measures

**`nodes(x)`.** `Known::Nodes`, an `external` of `(T: Type, value: T) ->
Natural`. The reading reads `nodes(v)` where `v` is a value written
with a constructor (`constructor_parts`) as one plus the `nodes` of
each field, a closed `Natural` `n` as `n + 1`, and any other value as an
atom, at least zero. A value whose type is a proposition, and a class of
a quotient, is an atom: two proofs of one proposition, and two related
classes, are one value, and reading their constructors would give one
value two numbers. With those out there is a model (the count of
constructors of a closed value), so the reading is sound; it is a rule
of the kernel's reading, run by both.

**The candidates** gain `nodes(x)` for each binder of another inductive
type (`measure.rs`), after `length`.

**The order.** Where no one candidate goes down at every call, the
table of what each did at each call is already there; "stays" is
conversion of the measure at the call with the measure at the head. The
greedy choice of GuessLex picks the order. The fuel's type is
`Accessible(less, m)` with `less` and its type unknowns from the
start, beside `m`, so that it is solved to `Less` at the `Natural` for
one measure and to the `Lexicographic` of the order at the nested pair
`(first = m1, second = (..., mk))` for several; each call passes
`fuel.below(_)`, the `Lexicographic` hole decided as now; the entry
passes `natural_first_pairs_are_accessible` nested down to
`every_natural_is_accessible`, whose `Objective` holes A decides.
LUS5005 says the order tried where none is found.

**`prelude.lus` 1766.** The cause is found and fixed as a rule, with a
program in `tests/termination/`.

Tests: `tests/termination/` with a recursion that goes down by `nodes`
of a `type` and one by an order of two and of three measures, each in a
`loop` and in a function of a body, and LUS5005 where no order exists.

## Order

A, then B, then C, each committed whole, with the suite and clippy
before each commit, and the library measured before and after each.
None changes a program the language accepted: each accepts what
`proofs.md` and `values.md` already say.

## What is built

Five commits after the plan. The library: 146 errors before the phase,
142 after, in the same time (40 s).

- **A rule-6 defect** (`4c8043d`): `holds_code_head` (`action.rs`) gave
  every argument of a `type`, indices included, to the telescope of each
  constructor, which binds the parameters alone. A call whose type
  reached a `Decision` of an `Equal` was LUS2008. It reads the fields
  through `fields_of` now, as the class does. Found by `!=`, which needs
  `decide_not(P, decided, _)`.
- **A, the judgments** (`32452d4`), as planned: `judgment.rs` in the
  kernel, the stage `judgment.rs` in the elaborator, `Known::Splits`,
  `Known::Capturable`, `Known::Former`, positivity by
  `Known::reads_a_property`, `!=` through `decide_not`, the `splits` law
  of `Allocator` and its line in `proofs.md` and `tokens.md`, the oracle
  operator `Fact`. One addition to the plan: a `type` met again at other
  type arguments that have the property holds, as `class.rs` does for
  classes, so `Nest(T)` holding `Nest((T, T))` is read once; for `depth`
  it is read again, as `proofs.md` says. Library: `prelude.lus` 1812,
  `classical.lus` 36 and `atomic.lus` 1078 stand.
- **B, depth** (`9d4fa89`): `reach` in the same walk, `Known::Depth`,
  `Mask`, `Trade` and `Invariant` as `Known::Former`. Changed from the
  plan: `depth(P)` is read everywhere as the nested `natural_maximum` of
  its bounds, so `depth(P) < level` is one certificate refuted case by
  case, in place of a goal form with a certificate per bound and a new
  layout of the certificate words. `proofs.md` says so. LUS3006 where a
  goal that reads a depth fails.
- **C, part** (`b7658ee`): `nodes` (`Known::Nodes`, read on a value
  written with a constructor, an atom at a proposition or a quotient)
  and the candidate `nodes(x)`; the label of a definition's function
  names the definition inside its body, lambdas included, which was
  bound nowhere (`prelude.lus` 1766, LUS1004).

What is left:

- **The order of measures**, in `phase-21-order.patch` beside this
  file (applies on `d4c3bbd`): the fuel's type `Accessible(T, less, m)`
  over three unknowns, solved by comparing it, in the scope where they
  were made, with the type of what the entry passes; the table of
  calls by candidates, "stays" read against the measure at the head of
  the turn (over the function's binders, not the join type's); GuessLex's
  greedy choice; the nested fuel built where the fuel's type stands, its
  `Objective` decided; the entry's maker kept by join point; and the
  lemmas of pairs added to `tests/std`. With it the suite passes and a
  recursion that needs an order is found and goes down at every call,
  but the definition ends with LUS2002 at the loop: while the body is
  walked, a comparison at a call (`unify.rs`, `flexible`, from
  `compare_heads`) solves `less` to a value with binders that names `m`,
  and quote restricts `m` to a new unknown of `less`'s scope
  (`quote.rs`, `restrict`), which nothing solves after. Next: find that
  comparison and why `less` meets a value there before the body ends.
  Two defects the search found are fixed: a site made with no mention
  written (`d4c3bbd`), which made every such solution Malformed; and
  the comparison of "stays" against the wrong binders.

Defects met, and what in the structure let them be written:

- `holds_code_head` read the fields of a constructor by hand, a second
  copy of `fields_of`, and got the parameters wrong.
- An unknown made by `hole_of` inside an attempt was not on the trail,
  so an attempt given up left it live (fixed in `86794e4`: every made
  unknown is on the trail).
- `member_applied` and `member_at` made a site for a mention they wrote
  no term for, so the block did not know what the site mentions, and a
  value read through it could not be read back (fixed in `d4c3bbd`).
- The label of a top-level function was parsed and read by no one.

## The second session

After the coordinator's answer, four items, in order:

1. `86794e4`: every unknown is put on the trail where it is made
   (`noted`), so an attempt given up takes its holes back; the three
   stages that marked theirs dead by hand no longer do.
2. `69e6c50`: a `type` met again at fields the walk made in place of the
   ones made before at the same field is compared with the later
   variables defined as the earlier ones, one to one (`renamed_alike`),
   and read once. The walk reads whether a `type` is of sort
   `proposition` from its declaration: its class by its fields expands
   such a type to the bound.
3. `7a3f6eb`: a fact of function type that ends in `depth(Q) <= e` or
   `depth(Q) < e` is matched at each `depth` of an atom the reading meets
   (`depth_bounds`), its instance one more hypothesis.
4. The order of measures: not committed; see above.
