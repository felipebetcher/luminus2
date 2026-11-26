# What fails under the net `core`, by cause

Read at cbd904b7, where 97 of 389 programs pass and 651 of the library's
1,175 blocks stand. Each cause below was found by running the program,
shrinking it to the least that fails the same way, and reading the code
that decides it. Nothing here was fixed when it was read; cause 2 has
landed since.

## How it was read

- Every failing program was run at cbd904b7. A scratch build added three
  traces and changed no verdict (still 651 blocks): the name of the
  instance in "an instance whose type failed", the role in "a form whose
  role is not played", and, for every library block that fails, its own
  errors and the blocks it rests on (`luminus_cli` `check.rs`, beside
  `reached_failures`). The library's graph of failures was walked to its
  roots: a block that fails on an instance or a role is taken to rest on
  that instance or role's block.
- Each failed library block rests on exactly one root. "Blocks" below is
  the failed blocks a cause's roots hold, of 535 entries of the dump (the
  524 blocks that fail, and a few names bound to paths it does not tell
  apart).
- "Programs" is the failing programs in which the cause stops at least
  one line. A program may hold several causes. "Pass alone" is the
  programs whose every failing line is the cause's: they pass once it is
  fixed, unless what it stops hides a later failure. "Likely" says a
  judgment, not a run.
- Every smallest program below was run at cbd904b7 and fails as quoted.
  The library's public names are in scope in each.

## The causes, ranked

| # | Cause | Programs | Pass alone | Blocks | Class | Area |
|---|---|---|---|---|---|---|
| 1 | The decider of an order on `Integer` panics in the head key's guard, landed | 41 | 0: each stops next at `order_of_integer` (C) | 2 | d (the guard) | A |
| 2 | A `match` on a local that has a definition is `Hypothesis`, landed | 39 | 7, likely 10 | 173 | b | C |
| 3 | The instance table answers "rests on" where no instance is at the slot, landed | 19 | 5 | 0 | b, and e | E (table) |
| 4 | Casts along an `Equal` in scope are not written | 13 | 1, likely 8 | 0 | a | E |
| 5 | A given-up hypothesis trial's mismatch is said in place of the decider's code: fixed, what is left is E's | 11 | likely 1 | 6 | e | A, F |
| 6 | A word is not read as its number outside a comparison, landed | 11 | 2 | 64 | a | E |
| 7 | A binding with no written type whose value's type is still open | 10 | 1, likely 5 | 4 | a | C |
| 8 | A hole left open is counted apart where LUS2002 is due | 10 | 4 | 0 | e | F |
| 9 | A value of a `Content` type at a `Content(T)` binder is wrapped in `.Initialized` | 7 | not shown | 15 | b | C |
| 10 | Names and marks in the head key | 6 | 2 | likely 4 | b | B |
| 11 | A `_` as a block's value after a statement is `Malformed`, landed | 5 | 1 | 33 | b | C |
| 12 | An entry that waits is not taken up when a later entry tells its hole | 5 | not shown | 0 | b or d, open | C |
| 13 | The engine stops: refused and explained to the bound, or bounded | 0 | — | 42 | d | A, H |
| 14 | Smaller causes, one to six programs each (below) | 51 | — | 32 | — | — |

The four largest ways of the count, read against these causes:

- **An instance whose type failed (58).** Not one cause, and not what the
  run says. Every line is told it rests on `order_of_integer` (cause 3's
  defect names the first failed instance of the trait's module). 34 rest
  on cause 1 alone, 15 should find no instance at all (cause 3), 4 rest
  on cause 2 (parts and rationals), and 7 on several. `+ - * / %` at a
  word or a float never reach the table: they stop earlier at "an
  operator of the machine" (E, row 8). So no program reaches `Fits`,
  `Is` or `length_below` through an instance.
- **LUS2001 reported where no mark asks (46).** Sixteen causes. The
  largest: the casts (4), a given-up hypothesis trial (5), a word by its
  view (6), names in the head key (10). The "decided hole's `_` whose goal
  is an order of `Natural`" that `switch.md` E names does not exist as
  such: it is cause 5, and orders play no part in it.
- **Through the library, a form whose role is not played (29).** One
  cause: cause 2 stops `part_fraction`, so `PartFraction` is not played,
  so `Access` (`part: Part = 1`) fails.
- **A binder left out, or a `_`, that unification leaves open (33).** The
  hole the message names is the first in the source among those a stuck
  group waited on (`faults.rs`, `refusal_of`), often not what stopped the
  group. Under it: 10 lines are wrong programs where LUS2002 is right
  (cause 8), 5 programs are cause 12, and the rest are deciders not
  written (14.g) and small causes of C.

## 1. The decider of an order on `Integer` panics in the head key's guard

Landed at 556f038c (`switch.md`). The guard was wrong, not the key. The
two values met were apart in the language: in the smallest case
`Natural` against `Box.A(?k)`, and in `decide_order_of_integer` the
`y: Integer` against `.Yes(LessOrEqual(…), back)`, each met while the
branch's unnamed hypothesis was tried at a goal it does not fit. The
checker's equation compares two values that mention a hole by posting a
`Unify` (`convert.rs`, `same`), whose run asks questions in groups of
their own; their askers wait outside the list of tasks, and the guard
read the empty list as accepted. The guard now takes the own steps of
the groups its replay opens and ends each step as the engine does.

- **What it moved.** `decide_order_of_integer` and `decide_integer_equal`
  stand (752 blocks, 750 at 969c6b10). The `.Equal` proof is found:
  the warning that it follows only by antisymmetry did not hold. The 41
  programs pass no more than before (109): their lines now stop at
  `order_of_integer` (prelude 1567), "unwritten: a `match` whose
  scrutinee leaves other equations than its branches state"
  (`rename.rs`, `MATCH_RESHAPED`): unification cannot write back a
  solution whose `match` an unfolding reshaped (C). Which of the
  instance's four `_` meets it is not traced; the default bodies of
  `decide_less` and `decide_less_or_equal` match on `trichotomy`, which
  is `decide_order_of_integer` here.
- **Besides.** The guard's same defect was B's `operators/not_not_word`
  line 3 and `eta.lus` lines 60 and 62 (`Chain`), which now say the
  marked LUS2001. `not_not_word` reaches line 6, LUS3002 where
  `Not(Not(Q))` should read as `Q` (E, views).

### What stops `order_of_integer`: a `match` a solution holds, written on a value no name

Traced at 20a7b531, one build with a print at `MATCH_RESHAPED`
(`rename.rs`, `match_written`), then removed.
- **Where.** `order_of_integer`'s refusal is a pair at its statement 120,
  node 8, eight times. The `match` met is `integer_sum`'s inner `match y`
  (branches `.NonNegative(b)`, `.Negative(q)`), reached with `y :=
  integer_negation(a)`: `integer_difference(b, a)` is `integer_sum(b,
  integer_negation(a))`, the scrutinee of `decide_integer_less_or_equal`.
  The value was opened before the walk met it; the walk unfolded nothing.
  No `_` of the instance and no `trichotomy` is involved.
- **The same shape everywhere.** The 15 library lines that end so (11
  definitions: `time_in`, `time_step_mono`, `above_of_keeps_ratio`,
  `agreed_join_is_associative`, `append_keeps_left_contents`, and the
  like) were traced too. Each `match` was checked on a name, which the
  rule solved, so its branches state no hypothesis. It is written on a
  value that is no name: a call, a projection `v.0`, a stuck `match`, an
  application of a variable. On it the rule leaves the scrutinee's
  equation, one hypothesis. No index equation differs, and no field.

**Which equations a reshaped scrutinee leaves.** `syntax.md`, Unification
and The hypotheses of a branch: the scrutinee against its constructor is
the last equation; a name is solved by it, and any other scrutinee leaves
it. So a branch checked on a variable `y` states nothing, and the same
branch written on `e` has `Equal(e, .C(fields))` after its fields.

**What the written-back `match` states.** What the language's rule
reads on the scrutinee as written (`branchings`), as its check requires
(`taking_apart.rs`, `hypotheses`):
- a branch whose form states as many hypotheses as the rule leaves is
  written as now, each hypothesis from its form;
- a branch whose form states none, where the rule leaves only the
  scrutinee's equation, states that one: `Equal(T, e, .C(fields))`,
  written from the rule's equation, after the fields, the body under it;
- the motive is written with the scrutinee's variable read as the
  motive's own (`syntax.md`, Refinement: the occurrences of `e` in the
  expected type are read as the binding the branch refines);
- every other difference is refused by name, as before.

**The invariants it relies on.**
1. A branch was checked with `y` refined, and nothing refines `e`. Its
   body checks unchanged exactly where its typing read no refinement. A
   reading of `y` refined becomes a reading of `e`, a stuck value, which
   computation keeps where it reads it. So it is enough, and checked, that
   after the motive's abstraction neither the motive nor a branch that
   lost its refinement mentions `e`, nor a variable whose type mentions
   `e`. Where one does, writing it needs a cast along the hypothesis, or
   the generalization Lean does: refused by name.
2. The equation left is the scrutinee's own where its left side is the
   scrutinee value itself; an index equation left is refused as before.
3. Values are interned, so `e` met in a body is the same handle.
4. `Equal` is its role's. A run where no declaration plays it states no
   hypothesis: refused by name.
5. The mention of `Equal` is at a site of the solved hole's own, as a
   former's mention in a widened solution is.

**How provers write it.** From what is known of their designs, not read
again here. Lean elaborates a `match` to an auxiliary matcher that takes
the motive and the discriminants as arguments, so substituting a
discriminant keeps the term typed; `match h : e` adds the equation, and
locals that depend on a discriminant are generalized into the motive.
Agda keeps case trees inside definitions: `with` abstracts the expression
into an auxiliary function that takes it as an argument. Coq's `match`
states its return clause over the scrutinee, and a dependent local is the
user's to generalize (the convoy pattern). Luminus refines the context,
Agda's way, inside a term, and a value is a closure, so a substitution
changes which rule a `match` reads. The language's own rule for a
`match` on a value that is no name (its hypothesis, the abstraction of
the expected type) is the reading a substitution keeps; a dependent local
is where Lean generalizes and Luminus would need a cast.

**What it moved** (0fc4cc69 against 20a7b531, `core.py compare`). 109
programs pass, as before; 760 blocks stand (752). Of the 15 library lines,
9 stand: `append_keeps_left_contents`, `append_shifts_right_contents`,
`every_content_of_replicate_is_value`, `contents_hold_initialized_elements`,
`take_keeps_contents_below_count`, `drop_of_take_is_take_of_drop`,
`above_of_keeps_ratio` (two lines), `agreed_join_is_associative`'s line
542. `time_step_mono` and `stamp_step_keeps_lower_bound` (`atomic.lus`
233, 234, 244, 245) end at the new name: their branches build proofs typed
by the refinement (invariant 1), which needs the abstraction or the cast
(`switch.md`, C). `order_of_integer` and `time_in` (`atomic.lus` 151) get
past the `match` and end at "a proof the checker is not shown": a solution
holds a `Proof`, which keeps no term (`switch.md`, F and C). So the 43
programs that read them still fail, each now at that proof, in the
engine's order and in seeds 1 to 8 alike. Newly reached: `bytes.lus`
899 and 2287 (`window_matches_after_prefix`,
`same_bytes_hold_past_prefix`), a binder left out at a `transitivity`;
`logical.lus` 1907 now ends `bounded` where its explanation stopped.

### What stops `order_of_integer` next: a proof written back

Traced at 49f260e9 with `LUMINUS_TRACE` and one build with prints at
`Node::Proof` and at a hole read through (`rename.rs`), then removed.

**Which proof meets the walk.** The trial of a default
(`Defaulted`) writes `decide_less_or_equal`'s default, `function (a, b)
{ match trichotomy(b, a) { … } }`. `trichotomy` is the hole of the
instance's field, told `decide_order_of_integer`. Its mention, applied
to `(a, b)` and matched, cannot be written as it stands (the pair waits
on it), so the walk reads it through. The read-through opened it: the
call unfolded into `match match match match v0`, the chains of
`integer_sum`, `decide_integer_less_or_equal`, `decide_order_of_integer`
and the default. The walk then wrote `decide_integer_less_or_equal`'s
branch `.NonNegative(k) { .Yes }`, four binders in, whose proof is that
block's decided hole: `decided(goal)(a, b, k, h)`, evaluated to
`Proof { IntegerLessOrEqual(a, b) }`. `time_in` is the same. After the
read-through is folded, two more shapes remain: `time_step_mono` and
`stamp_step_keeps_lower_bound` (`atomic.lus` 233 to 245) write an
unfolded `decide_natural_equal` whose `.No` holds `absurd()`'s decided
proof of `Empty`; `prefix_is_retype` (`bytes.lus` 1893) reads a told
decided hole through. Each is a `decided` term of another place.

**Where a proof loses its term.** Evaluation. `Form::Decided` is a closed
term, `decided(goal, certificate)`, applied at its site to its locals
and hypotheses. It evaluates to `Proof { goal }`, and applied, to
`Proof { result }` (`evaluate.rs`). The certificate and the arguments
are gone. Four other proofs never had a term: a branch's hypothesis
where computation took the branch, a `match` on a proof, an external's
result on closed values (`declared.rs`), and the application of one of
these.

**What the language gives.** `proofs.md`, The term: "In the core a
decided hole is a `decided` term of its goal, which the kernel checks
again." `theory.md`, Propositions: two proofs of one proposition
convert. So the term is the `decided` term itself, and no search is
needed: its certificate is the evidence (`CLAUDE.md`, whoever searches
leaves evidence).

**How provers do it** (sources read: Agda `MetaVars/Occurs.hs`,
`Syntax/Internal.hs`, `Substitute.hs`, `Conversion.hs`; Rocq
`pretyping/evarsolve.ml`, `evarconv.ml`; Lean 4 `Meta/ExprDefEq.lean`).
All three keep the proof term in the solution. None writes a fresh hole
for a proof. Agda alone marks a proof position (`DontCare v`), walks
inside it in its occurs check, and compares two by nothing
(`compareIrrelevant`). Lean's `checkAssignment` treats a proof as any
term, and proof irrelevance is a rule of conversion
(`isDefEqProofIrrel`). Rocq accepts an equation of two irrelevant terms
without assigning (`evar_conv_x`, `is_term_irrelevant`). They keep
terms; the checker keeps values, so the term must be kept by the value
read to be written.

**The design.**
1. A hole read through by the walk is read folded
   (`rename.rs`, `opened_hole`), as the walk reads every closure: the
   reading of the hole's term and its spine goes on as the folded
   reading that met it went. A call it holds stays the call; the walk
   opens a head only where it cannot write it as it stands
   (`renamed_once`). This alone writes `match decide_order_of_integer(b,
   a) { … }`, and no proof is met.
2. In the folded reading, a `decided` term is a head that waits:
   `Head::Decided(closure)`, the closed term in its block, under an empty
   environment. Applied, it takes its arguments in its spine, as a
   folded call does. The walk writes it as the `decided` term itself:
   its goal read and written, closed, and its certificate as it is; its
   arguments are written as any spine is.
3. A decided head opens to `Proof { goal }`, and its spine then applies
   to it, as any head opens (`open_where`). So whatever reads it opened
   reads what it reads today. The opened reading still makes
   `Proof` at once: conversion, the engine and the store see no new
   value.

**Invariants.**
- Two proofs of one proposition are one. The opened reading makes the
  same values as before. A folded value is read only by the walk; where
  it is compared, each side is opened first, and a decided head opens to
  its `Proof`.
- A hole holds only what its scope sees. The decided term is closed,
  and each of its arguments is written through the inversion, as any
  argument is. One that escapes is a conflict, as before.
- The certificate checks the same goal. The goal is closed and is read
  and written whole. Reading a closed value and writing it back gives a
  term that converts with it, and the certificate is read against the
  types of its binders (`reading.rs`).

**Cost.** No value gets larger. `Head` already holds a `Closure` for
`Repeated` and `Moved`, so `Head::Decided` changes no node's size. The
opened reading makes the same values. The walk writes a decided term
once for each place it meets one: the goal's nodes and the certificate,
as large as the source's.

**Left as they are.** The four proofs with no term still end "a proof
the checker is not shown". A branch's hypothesis that computation took
holds by conversion and could be written `.Reflexivity`; no line of the
count was seen to need it.

**What it moved** (`core.py compare 49f260e9` at eccc9014). Step 1 alone
writes `match decide_order_of_integer(b, a) { … }`, and
`order_of_integer` and `time_in` stand; step 2 writes the decided proof
`time_step_mono`, `stamp_step_keeps_lower_bound` and `matching/refined_call`
met, which then end at their own `_` (LUS3001, E). 114 programs pass
(110), 870 blocks stand (826), in seeds 1 to 8 for the blocks and
programs it moved. What still ends at a proof is a proof the opened
reading made from a `_` of the block itself, before the walk got the
value (`prefix_is_retype`, `arithmetic/in_a_loop`; `switch.md`, C).

## 2. A `match` on a local that has a definition is `Hypothesis`

Landed at 4cd92e7b (`switch.md`). The elaborator asked `branching` in a
hole's scope, which keeps a binding's name as a variable with its
definition beside it (`World::scope_given`), and the checker's unifier
solved any bare variable; the checker's sequence holds the binding's
value, which unification leaves. Unification and the opening of a value
now read a name a binding defines as its value
(`Reader::weak_head_through_names`). `part_fraction`, `above_of`,
`length_below` and `Access` stand; 743 blocks stand where 651 did, and
104 programs pass. `elaboration/tuples` 26 was the same split, and no
longer reports LUS2002. What the blocks over `Access` reach: cause 9
(18 blocks), and in `switch.md` C (a constant written in a branch,
`congruence` over a `match` on a call), E (the arithmetic over parts)
and H (`arithmetic/parts` past the cap).

## 3. The instance table answers "rests on" where no instance is at the slot

Landed (`fix/stage-settled-read`, with the settled read by stage). An
`#[instance]` names its trait and its former (`tokens.md`, Coherence),
so one whose block failed before its type stood is filed at the slot
the names it writes stand for (`said.rs`, `written_slot`), where it was
filed at none and so rested on every slot of its modules. A slot no
failed instance is at is `Absent`: a type that is no trait (`List(Event)`,
`Frozen`, `Equal`), and a comparison at `Natural`, which reaches the
fallback of `comparison`, rest on `order_of_integer` no more. What reads a
slot an instance that failed is at rests on that failure and says nothing
of its own, the failure named (`Wrong::RestsOnInstance`), as a mention of
a failed name does. `traits/instance_errors` and
`inductive/default_of_a_parameter` pass; the lines that read
`order_of_integer`'s slot now say the library's failure under it,
`decide_order_of_integer`'s panic (cause 1), in 45 programs. Of the
seven hidden marks, `operators/propositions_errors` 6, `traits/operators`
18 and `operators/parts` 32 are reported, and `modules/failed_role`
passes. What the others reach, at c64fdde6 against this landing:
- `elaboration/main_effects`, `main_result`, `main_self`,
  `levels/stated_reads`, `tokens/meetings`, `tokens/search`: a `_` that
  unification leaves open (C);
- `tokens/facts` 22 (`proved`): a fixed argument proved the same (E);
- `matching/refined_call` 6 and `loops/measure`: "a proof the checker is
  not shown" (F, as `operators/numbers`);
- `traits/errors` 9, `usage/tracked_ghost_type`: a binder left out that
  unification leaves open, where `traits/errors` marks LUS2002 (cause 8);
- `propositions/hypotheses` 54 and 60: LUS2002 at `spend(token, other)`,
  whose `Equal(token, other)` the hypothesis `same` should fill (14.o);
- `operators/propositions_errors` 13: LUS4002 where LUS2002 is marked, a
  literal in code that runs (14.i); `operators/nothing_runs_errors` 4:
  LUS2002 still not reported;
- `traits/operators` 14: LUS2001 where LUS2016 is marked (E, the
  comparison where code runs);
- `concurrency/orders`, `concurrency/sequential_region`: `atomic.lus` now
  reaches the fallback of `comparison`, and ends at "a `match` whose
  scrutinee leaves other equations than its branches state" (C).
An instance filed by the old elaborator keeps no slot and rests on every
slot of its modules, as before; it goes with that elaborator.

## 4. Casts along an `Equal` in scope are not written

- **Holds.** 13 programs: `arithmetic/equal_types`,
  `equality/casts_along_any_function`, `casts_decided`,
  `casts_dependent`, `casts_of_constructors`, `casts_of_one_type`,
  `casts_waiting`, `casts_where_code_runs`, `equality/equal_types`,
  `equality/casts` (after cause 10), `computation/conditional` 10,
  `literals/number_systems` 17, `computation/errors` 105.
- **Pass alone.** `computation/errors`. Likely: `arithmetic/equal_types`,
  `casts_along_any_function`, `casts_decided`, `casts_dependent`,
  `casts_of_constructors`, `casts_where_code_runs`,
  `equality/equal_types`.
- **What fails.** `proofs.md`, Equal types, and `theory.md`, Cast. Nothing
  in `luminus_elaboration` writes `Form::Cast`. Where both types are
  rigid, `F(n)` against `F(m)` is refused by `unify_rigid`
  (`luminus_checker/src/features/conversion.rs`) as `Mismatch`; where the
  argument that differs passes through a hole, the hole's class meets two
  heads, `ValuesApart`. And a `match` on a proof of `Equal(a, b)` is never
  read as a cast: `evaluate.rs`, `match_value`, leaves it a `Waits` node,
  so `Reader::cast` (`equality.rs`) is never reached (`equality/casts`).
  Where the cast's `Family` is a binder left out it ends "a binder left
  out" instead (`computation/errors` 105).
- **Class.** A construction not written (a). `switch.md` E lists the
  casts; the `match` on an `Equal` not read as a cast is not listed.
- **Smallest.**
  ```
  external Grid: function (rows: Natural) -> free Type;
  along = ghost function (n: Natural, m: Natural, same: Equal(n, m), g: Grid(n)) -> Grid(m) {
      g
  };
  ```
  says LUS2001 `Mismatch` at `g`.
- **Touches.** A step of the elaboration where both types are known: each
  argument that differs proved equal (hypothesis, arithmetic, closure)
  and the cast written; `match_value` for the `match` on an `Equal`.

## 5. A given-up hypothesis trial's mismatch is said in place of the decider's code

Fixed for hypotheses: a trial of a choice held to the end leaves no cause
(`Engine.v`, `cause_hole`). Since bda5029f the mismatch came through a
`Taught` trial nested in the hypothesis trial: the candidate's check
deferred its pair to `Taught`, whose refusal failed the hypothesis trial,
which kept it as its cause for the `_`, and the stuck read of the `_`
rested on it. What is left of the lines below is no hypothesis: Decide's
own trials, whose written proof fails the check (`equality/decided` 116,
`equality/default_branch` 89, 113; E), and cause 4 (`computation/conditional`
10). `arithmetic/orders` passes; `prelude.lus` 1191 and 1226 now end
LUS3008 and LUS3001; `propositions/hypotheses` 17, 40 and
`proposition_with_an_unknown` 9, 11 end as a binder left out (cause 8).

## 6. A word is not read as its number outside a comparison

Landed at fe873575 (`switch.md`). A value meets the type expected of it
where every form ends (`forms/mod.rs`, `met`): a word where the `Natural`
or the `Integer` is expected is written read by `natural` or `integer`,
and an operator of arithmetic in a proposition over numbers is at the
meeting of its leaves (`Reading::OverNumbers`). 796 blocks stand where 743
did, `pattern`, `Is`, `integer_natural`, `shift`, `Aligned`,
`address_offset` and `address_rep` among them; `memory/aligned` passes,
and `operators/propositions` 46 to 50 and `operators/nothing_runs` 17, 20
say nothing more. What is left of the eleven programs rests elsewhere:
- the `Equal` of two words or two values with a view is read by its row,
  and the row opens and converts: `of_numbers` and `of_view` each read
  their member. Unification then takes the two `Equal`s apart by their
  parts (`switch.md` B): `equality/integers`, `arithmetic/view_of_a_type`
  29, 30, and since the view `equality/integers_errors` 5 and 8, said at
  the signature where they are marked at `same`;
- `Fits` (fixed_integers 274) stops at a `match` with a default branch
  whose branches are propositions (`switch.md` C), and holds
  `arithmetic/literals`, `arithmetic/midpoint`, `constants/meetings` and
  `operators/machine`;
- arguments that meet in one open binder where nothing runs
  (`operators/nothing_runs` 12, 14, 15, `switch.md` E);
- `Under`, `order_of_integer` and the instances (causes 1 and 3);
  `arithmetic/views` at the deciders (E); `loops/after_a_jump` at
  `every_natural_is_accessible` (14.d).

## 7. A binding with no written type whose value's type is still open

- **Holds.** 10 programs: `elaboration/bindings` 46,
  `elaboration/checked_only_parts` 10, 15, 20,
  `constants/closed_in_front` 11, 21, 32, `equality/quotients_waiting`
  10, `matching/refinement` 66, `operators/orders_waiting` 8, 15,
  `propositions/rule_four` 47, `propositions/rule_four_errors` 41,
  `tokens/meetings` 126, and with a `loop` after it `loops/names` 31.
  4 blocks: floats `rounded` and `fused_outcome`.
- **Pass alone.** `elaboration/bindings`. Likely:
  `elaboration/checked_only_parts`, `equality/quotients_waiting`,
  `propositions/rule_four`, `operators/orders_waiting`.
- **What fails.** `syntax.md`, Blocks and The motive: a binding with no
  type takes its value's type; a `match` with none has an unknown a
  branch solves. When the value's type is still a hole, it is compared
  with the binding's own type hole by `Fits`, and `rename.rs`
  (`shaped_as`, then `solve`, `widened_at`) waits on the other hole, the
  binding's, which nothing else tells; `check_by_type`
  (`luminus_checker/src/features/typing.rs`) waits on it too. Inferred
  from the runs and the code, not traced.
- **Class.** A construction not written (a), or a unification written
  wrong (b). `switch.md` C lists two of its shapes ("a block after a
  statement", "a block as a value after statements") but not the
  general case.
- **Smallest.**
  ```
  Flag = free type { Yes, No };
  poly = function (T: free Type = _, v: T) -> T { v };
  k2 = function (n: Flag) -> Flag { x = poly(v = n); n };
  ```
  says LUS2002 at `poly(v = n)`; with `x: Flag` it passes.
- **Touches.** `unify.rs` and `rename.rs` (what waits under `Fits`);
  `forms/joins.rs` for the `loop` shape.

## 8. A hole left open is counted apart where LUS2002 is due

- **Holds.** 10 programs, each a wrong program whose marked LUS2002 is
  right: `elaboration/call_errors` 29, `elaboration/errors` 18, 24,
  `elaboration/order` 67, 71, `elaboration/sequence_errors` 63,
  `elaboration/signatures` 56, `elaboration/waiting` 51,
  `propositions/proposition_of_its_call` 12, `usage/kinds` 76; and "a
  lambda with no type expected" said apart where LUS2002 is marked
  (`elaboration/lambda_without_type` 4, 7, `modules/failed_reached`).
- **Pass alone.** `elaboration/lambda_without_type`,
  `modules/failed_reached`. `elaboration/order` and `elaboration/waiting`
  pass once causes 12, 14.a and 14.e are fixed too.
- **What fails.** `faults.rs`, `refusal_of`: a stuck group whose first
  hole is a binder or `_` the source leaves out is `Unwritten` (`left_open`),
  counted apart, while the stages after unification are not all written;
  `forms/functions.rs` `lambda` says `Unwritten("a lambda with no type
  expected")`.
- **Class.** An error said with the wrong data (e). `switch.md` F lists
  it.
- **Smallest.** The test lines.
- **Touches.** Saying LUS2002 there needs the stages it waits for
  (one value, one constructor, the deciders) to be written first, or
  right programs that need them would say LUS2002.

## 9. A value of a `Content` type at a `Content(T)` binder is wrapped in `.Initialized`

Landed with the frames (`reads.md`) at a call's binder: a name's type is
read with no type expected, and where nothing gives it a head once every
choice is taken, the value is its `.Initialized`; `update` and the blocks
over it stand. A `T` where a `Content(T)` is expected as a block's value
(`memory/contents` 10) is still not written.

- **Holds.** `update` (prelude 2874) and the 15 blocks over it. 7
  programs: `computation/lists`, `memory/arrays`, `memory/cells`,
  `memory/content_cases`, `memory/filled`, `memory/full` through the
  library, and `memory/contents` 10 (the other side of the rule: a `T`
  where a `Content(T)` is expected, as a body's value, is not wrapped).
- **What fails.** `memory.md`, Cells: a `T` where a `Content(T)` is
  expected is its `.Initialized`. `content_argument`
  (`luminus_elaboration/src/forms/entries.rs`) reads a name given at a
  binder written `Content(T)` by its type, and wraps it where that type
  "stands as a hole" (`hole_as_it_stands`): a variable's type is read
  while it still stands as a hole, so a value already of `Content(U)` is
  wrapped, and `Content(Content(U))` meets `Content(U)`. And the rule is
  written only at a call's binder, not where a block's value is expected
  (`memory/contents` 10).
- **Class.** A rule written wrong (b). `switch.md` F says `update` ends
  past the step bound and C files `memory/contents` under "two heads of
  two keys"; neither is the cause.
- **Smallest.**
  ```
  id = function (T: Type = _, v: Content(T)) -> Content(T) { v };
  f = function (value: Content(Natural)) -> Content(Natural) { id(value) };
  ```
  says LUS2001 `ValuesApart` at line 2. With a type of the program in
  place of `Content` it passes.
- **Reached since cause 2 landed.** The instances and functions over
  `Access` are checked now, and 18 blocks of `memory.lus` fail at the `T`
  of `at: Pointer(T)` where a `content: Content(T)` is given to
  `Access(at, content, …)`: `no_mask_of_access`, `splits_of_access`,
  `no_mask_of_shell`, `split_part` and the functions after them (lines
  923 to 2155). `given = function (T: Type, at: Pointer(T), content:
  Content(T), part: Part) -> tracked Type { Access(at, content, part =
  part) }` says LUS2001 at that `T`, and passes with
  `Content(T).Initialized(value)` written; the others are read by their
  line.
- **Touches.** `content_argument` (wait for the variable's type, or read
  its binder's written type); a `T` at a `Content(T)` wherever a value
  is expected.

## 10. Names and marks in the head key

- **Holds.** 6 programs: `equality/casts_open` 26, 34, 48 (not the
  casts), `equality/casts` 51, 61, 73, 81 (then cause 4),
  `arithmetic/lexicographic` 6, 11, 16, 17, `equality/marks` 5 (names)
  and 7 (a mark), `propositions/disjunction` 4,
  `matching/refined_then_lifted` 32 (said at 32 where the lambda is at
  34). Likely the library's `either_no_gives_both_no` (prelude 3164, 4
  blocks): a positional tuple as a branch's value ends LUS2002 where the
  named one passes, as `matching/pattern_after_woken` 8 and
  `meetings/recursion_through_unknowns` 23 do; not shown to be names.
- **Pass alone.** `equality/casts_open`, `matching/refined_then_lifted`
  (each passes with its binders renamed).
- **What fails.** `World::head_key` and `binders_apart`
  (`luminus_checker/src/holes.rs`) keep binder names and marks in the
  key, so a lambda whose binder is named otherwise than the expected
  type's is two heads of two keys. `theory.md` compares no binder names.
- **Class.** A rule written wrong (b). `switch.md` B lists it, and the
  reason a name cannot just leave the key (every reader of names must
  read them where the type is written).
- **Smallest.**
  ```
  apply = function (F: function (x: Natural) -> Type, n: Natural) -> Type { F(n) };
  k_named = apply(F = function (k: Natural) -> Type { Natural }, n = 0);
  ```
  says LUS2001 `ValuesApart` at line 2; with `x` in place of `k` it
  passes.
- **Touches.** As `switch.md` B says.

## 11. A `_` as a block's value after a statement is `Malformed`

Landed at 9f2f8613 (`switch.md`). The site was neither `decided.rs` nor
`holes.rs`: it was the language's equation (`unify.rs`, `equate`), and
the `Malformed` was the member's write-through meeting a value that holds
itself (`block.rs`, `written_settled`).

- **What happened.** In `{ rest = self(a1, b); _ }` the block's node hole
  `?39` is decided `{ let rest = ?42; ?44 }`, `?44` the `_`'s hole, made
  under `rest`. That decision is a value that waits: its weak head is
  `?44` with `rest` given `?42`. A class with a value that waits and no
  head meets its least hole so (`tell.rs`, `Meet`), here `?39` with its
  own decision, by the language's equation. The equation compared `?39`
  as a mention, an open hole, so its `Unify` met two holes: `?39`, which
  its rule decides and no `Unify` solves, and `?44`, deeper, which it
  solved as `?39`. Then `?39` holds `?44` and `?44` holds `?39`; the
  write-through of the member follows both and refuses. With no statement
  the decision is `?44` itself, a hole, and the class meets two holes with
  no equation; with `p: T = _; p` the `_` is made before the binding, so
  the decision's weak head is that hole with no value given.
- **What the trace showed.** `make ?44`, `decide ?39 = { let rest = ?42;
  ?44 }`, `tell ?44 = ?39` from a `Unify` the equation posted, and at the
  member's end `read ?44 as g1 froze it: ?39`. Three runs.
- **The rule now.** The language's equation reads a hole its rule decides
  as what the rule decided (`luminus_rules::bound`), hole after hole, and
  compares that: a hole met with its own decision is one value, and no
  `Unify` is posted. What it keeps true: a hole its rule decides is never
  taken as open by the equation, so no solution names it where its
  decision names the hole solved. The equation waits for the decision,
  which its rule gives once, the same in every order.
- **What it moved.** See `switch.md`. The five logical roots that end "a
  binder left out" were not this cause: `left_of_join_is_join_of_lefts`
  is stuck on `K` and `F` of the lemma it calls, with no cycle (C).

## 12. An entry that waits is not taken up when a later entry tells its hole

- **Holds.** 5 programs: `elaboration/entries_in_order` 29,
  `elaboration/order` 28, 29, 32, 35, 46, 83, 95,
  `equality/casts_between_sorts` 12, 23, `equality/written_back` 17, 51,
  70, `traits/table` 22.
- **What fails.** `elaboration/order`'s own header: a part that reads a
  type not known yet waits and is taken up when a later entry gives it.
  With a binder whose type is a sort hole (`T: Type = _`), it is not:
  each pair that differs only in the order of the entries passes one way
  and fails the other. With a hole that is no sort the same shape passes.
  The mechanism is not traced: `rename.rs` `widened_at` under
  `Comparison::Fits` waits only on the hole at the value's head, and
  `blocked.rs` holds that the hole solved "unblocks nothing".
- **Class.** A rule written wrong (b) or the engine (d), open. Not in
  `switch.md`.
- **Smallest.**
  ```
  smaller = function (T: Type = _, a: T, b: T) -> Unit { .() };
  later = function (a: Natural) -> Unit { smaller(a = .Zero, b = a) };
  ```
  ends "a binder left out that unification leaves open";
  `smaller(a = a, b = .Zero)` passes.
- **Trace.** In the `unify.rs` loop, each pair's comparison, the
  flexible hole chosen and what it is blocked on.

## 13. The engine stops

- **Holds.** 42 blocks whose own end is "refused, explanation stopped"
  or "bounded": prelude `integer_product_expands_by_parts` (5),
  `integer_product_swaps_middle_factors`, `natural_product_swaps_middle_factors`,
  `append_*`, `contents_hold_initialized_elements`,
  `take_keeps_contents_below_count`, `drop_of_take_is_take_of_drop`;
  bytes `exact_windows_join` (4), `value_reads_from_its_window`,
  `value_is_exact_window`, and five more; logical
  `agreed_join_is_associative` (4), `tree_join_with_itself_is_itself`.
  No program reaches them alone.
- **What fails.** Two were measured. `integer_product_expands_by_parts`
  is refused at step 2,779 and its explanation runs to 131,072 steps
  (36×10⁹ instructions), so its error is never said (H, listed).
  `agreed_join_is_associative` is bounded at 3,323 trials (A, listed: a
  refused trial taken again until the bound). The first cause of each is
  hidden by the stop.
- **Class.** The engine (d). `switch.md` A and H list both.

## 14. Smaller causes

Each was run as given; "listed" says `switch.md` names it.

| | Cause | Programs (lines) | Blocks | Class, area | Smallest, files |
|---|---|---|---|---|---|
| a | Two stuck calls of one function are never unified argument by argument (`syntax.md`, Unification, last step) | `elaboration/default_after_open_field` 36, `elaboration/waiting` 42, `memory/address_laws`, `memory/paths` | 3 (`at_cell`) | a, C; not listed | `P = function (a: Natural) -> proposition Type { match a { .Zero { Empty } .Successor(k) { Unit } } }; take = function (a: Natural = _, p: P(a)) -> Unit { .() }; use = function (a: Natural, p: P(a)) -> Unit { take(p) };` ends "a binder left out"; nothing in `luminus_elaboration` |
| b | A goal is not decided by its one constructor | `propositions/one_constructor` (pass alone), `memory/full`, `memory/in_hand`, `memory/valid` | — | a, E; listed | `parameter = function (a: u64) -> u64 { f: Full(.Initialized(a)) = _; 0 };` ends "a `_` left open" |
| c | The `Filled` and `Solid` decider | `memory/filled`, `memory/full`, `memory/in_hand` | — | a, E; not listed as such | `Filled` of an array in hand, a `Solid(T)` fact |
| d | A name standing unapplied whose binders include left-out ones (`values.md`) | `termination/order_in_signature` 7, `termination/written_fuel` 3, `traits/operations` 19, 20; through the library `loops/after_a_jump`, `loops/in_an_expression` | 10 (`bits_of_natural`, likely `every_natural_*_accessible`) | a, D or E; listed narrowly (`Less` as a value) | `P = function (T: Type = _, a: T, b: T) -> ghost Type { Equal(a, b) }; f = function (m: Natural) -> ghost Type { Accessible(P, m) };` says LUS2001 |
| e | A tuple given where a binder's type is a hole never gets its own type (`tuples.rs`, `OwnType`) | `elaboration/order` 51, `equality/decided` 146, `equality/shared_with_arithmetic` 4, `matching/two_paths` 17, 30, 42 | — | b, C; not listed | `Same = function (T: Type = _, value: T) -> proposition Type { Unit }; tup = function (a: Natural, c: Natural) -> Same((a, c)) { .() };` |
| f | A positional tuple as a branch's value at a named tuple type of proofs | `matching/pattern_after_woken` 8, `meetings/recursion_through_unknowns` 23 (each pass alone) | 4, likely (`either_no_gives_both_no`) | b, B or C; listed as "a part of a tuple after `.Reflexivity`", which plays no part | `s4 = function (a: Flag, b: Flag, h: b == .Yes) -> (left: b == .Yes, right: b == .Yes) { match a { .Yes { (h, h) } .No { (h, h) } } };` says LUS2002; `forms/entries.rs` `arguments`, `builds_erased` |
| g | Deciders not written: disjunction (`propositions/disjunction` 8, 9, `Or`), cases on a stuck call to a proposition (`constants/key_passes_proposition` 14, 15; `closure.rs` `waited_on`), cases on an arithmetic goal (`propositions/cases` 8, 36), under parameters (`judgments/capture` 56), a contradiction deciding only propositions (`matching/unreached` 55; `decided.rs`), erased record fields as facts for `Capturable` (`uses.rs` `facts_in`), `Plain` of words | 6 | 11 (`algebra` 5, `plain_of_*` 6) | a and c, E; partly listed | `Mode = ghost type { Relaxed, Acquire }; Ordered = function (order: Mode) -> proposition Type { match order { .Relaxed { Unit } .Acquire { Unit } } }; by_cases = function (order: Mode) -> Ordered(order) { _ };` ends "a `_` left open"; written by hand, the `match` passes |
| h | `#[unfolds_only_when_closed]` is read and never stated (`attributes.rs`; only `luminus_elaborator` calls `state_only_when_closed`) | `arithmetic/unfolds_only_when_closed`, `computation/unfolds_only_when_closed` (each pass alone) | — | a; not listed | the test programs |
| i | A literal in code that runs takes the `Natural` default where `values.md` says LUS2002 (`forms/roles.rs`, `number`) | `literals/numbers_errors` 23, `operators/numbers_errors` 16, and under cause 3 `nothing_runs_errors`, `propositions_errors` | — | b; not listed | `r1 = function () -> u8 { count = 5; 7 };` is accepted |
| j | A local bound in a branch reaching a hole outside it is a conflict, not "cannot infer" (`rename.rs`, `Unrenamed::Escapes`) | `elaboration/unknowns` 77, 78 | — | b, C; not listed | `escapes = function (o: One) -> Natural { ignore(_, match o { .Only(value) { Sized(value).Make } }) };` says LUS2001 |
| k | A variable a branch refines read at the scope its value was written in (`holes.rs`, `solution_shape`, `root_scope`) | `matching/refinement` 77 | — | b, C; listed as "cause not read" | `inside` with `identity(Vector.Nil)` in the `.Nil` branch |
| l | A `match` on a call whose branches are types of two sorts | `matching/written_under_refinement` 23 | 4 (`Did`) | b or d, B or C; listed as "cause not read" | `f = function (b: Bool) -> ghost Type { match flip(b) { .No { Natural } .Yes { Unit } } };` says LUS2001 |
| m | A marked type as an argument whose sort has a class (`forms/functions.rs`, `marked_value`, not traced) | `usage/marks_inside` 8, 9, 12, 14, 15, `usage/class_errors` 46 | — | b; `switch.md` B claims them, refuted | `W = free type { A }; f = function (o: Option(free W)) -> u64 { 0 };` says LUS2001 |
| n | A comparison of two constructors with no type leaves `Equal`'s `T` open | `arithmetic/hypothesis_of_branch` 30 | — | b, E; not listed | `f = function (h: Natural) -> Unit { c: .Successor(h) == .Successor(h) = _; .() };` |
| o | The hypothesis stage asks for the sort `proposition` where the language asks for the class `ghost` (`hypothesis.rs`, `is_proposition`) | `propositions/proposition_of_its_call` 5, 8 | — | b; not listed | an `IsZero(n)` of a `ghost type` in scope |
| p | `_` in a signature as a new binder | `elaboration/signatures` 18, 21, 27 | — | a; not listed | `any = function (sized: Sized(_)) -> Natural { 0 };` |
| q | A lambda against a function type whose result is `_` | `tokens/open_arguments` 25, `usage/kinds` 58, 64 | — | C; listed | `f: function (w: Natural) -> _ = function (w: Natural) { w };` |
| r | Tokens: a request whose head is a projection of a key record, a token of a tuple type not built from its fields, a result token with no name | `tokens/heads` 17, 24, `tokens/meetings` 119 | — | a, E; listed in part | the test lines |
| s | Errors at the wrong place or under the wrong code: LUS2023 not written (`said.rs`), LUS2027 not written, the binder count checked before the key rule (`functions.rs`), a place lost through a given default, rows reached on two paths | `elaboration/tuple_type_and_value_out_of_place` (pass alone), `usage/no_value` 23, `constants/keys_errors` 35, `elaboration/signatures` 65, `matching/rows_errors` 54, 69 | — | e, F; rows listed | `tt: u64 = (a: u64, b: u64);` says LUS2001 |
| t | Opening a `linear` record by its fields in a branch (`memory/records_branch` 7); a `match` on a quotient class with a data motive accepted (`equality/quotients_errors` 26, 37); `climb` (`levels/structures` 41); LUS9002 not said (`elaboration/leaving_a_scope` 23); a literal where `Natural` plays no role, LUS1004 due (`modules/no_roles` 6, 7) | 5 | — | C, F; partly listed | not reduced further |

## What else the count shows

- **The library.** 61 of the 535 entries rest on roots not traced here,
  each holding one to three blocks: five logical roots that end "a
  binder left out" (likely cause 11), `lexicographic_accessible` (LUS4020:
  a fact searched before the call fixes its type), the machine's
  operators in front of a statement (E, row 8), `checker_heap` and
  `static` ("a value the checker computes"), and single LUS2001s.
- **Programs not traced: 108.** They fail none of the ways read here, or
  fail them only beside others: a marked LUS2001 not reported (8), a
  marked LUS4001 (6), LUS1015 (5), "a sort at a level no site writes"
  (5), `NewValueInside` (4), "a value the checker computes" (4), `Type`
  (4), an or-pattern in a binding (4), "a name of the value a `match`
  takes apart" (3), an inferred measure (3), "stopped: froze no block"
  (3), and ways of one or two programs. Each program's line in the count
  of cbd904b7 names its ways.
- **Not settled here,** each with the trace that would settle it: which
  check is `Malformed` in cause 11; the mechanism of causes 7 and 12.
