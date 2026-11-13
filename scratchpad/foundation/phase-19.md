# Phase 19: decided equality, equal types, no size

The plan, for the coordinator to read before anything is built.

## What the library asks today

`luminus check --root std=library library` gives 184 errors. Of those
this phase owes:

- 18 holes of `Equal` at a type that is no number, all in `logical.lus`
  (`Map`, `Option`, `AtLeast`, the nodes of a tree): congruence over the
  hypotheses, and constructors taken apart.
- 12 refutations that need constructors disjoint or injective:
  `absurd()` under `x != .Zero` at `Rational` (`rationals.lus` 630),
  `.Nan { absurd() }` under `ca != .Nan` (`rounding.lus`, seven), and a
  `Not` of two `.Even` values (`logical.lus` 736, 1673, 1745).
- At most one cast (`logical.lus` 138, not confirmed).

`NoSize` and the hypotheses of a default branch fail nowhere: nothing in
the library asks them yet. A probe shows both are missing.

## What the research found

**The search.** A congruence closure with a proof forest (Nieuwenhuis
and Oliveras, "Fast congruence closure and extensions", Inf. & Comp.
2007, §3 and §4): union-find, use lists, a table of signatures, a queue
of merges to do, and on each merge an edge labelled with its reason, a
hypothesis or the congruence of two calls. `explain(a, b)` walks the two
paths to their nearest common ancestor; with a second union-find each
edge is explained once, so an explanation costs about the edges it
uses. Merges are at most the nodes less one, so the closure ends with
injectivity too: taking two constructors apart merges nodes that exist.
Time O(n log n), space O(n), n the nodes of the hypotheses and the goal.

**The evidence.** Rocq's `congruence` (`plugins/cc/ccproof.ml`,
`cctac.ml`), Lean's `grind` (`Grind/Proof.lean`, `Ctor.lean`) and the
earlier compiler (`lus_decide/src/closure.rs`, `proof.rs`) all turn the
explanation into a term of `transitivity`, `symmetry` and congruence, and
the kernel types it as any term. A certificate of congruence steps
checked by lookups is the other way (Z3's proof DAG). Here the term is
right, and is what `proofs.md` states:

- Nothing new is trusted. Injectivity and disjointness are already
  rules of the kernel: the row of `Equal` at two values written with one
  constructor is the tuple of the equalities of their fields, and at two
  constructors is `Empty` (`theory.md`, Conversion and equality). So
  taking `.C(a) == .C(b)` apart is a field of the proof, and
  `.C(..) == .D(..)` is a proof of `Empty` as it stands. A certificate
  would state those rules a second time, in a second checker.
- A congruence at a position a later type reads is the congruence over
  the tuple of the arguments that differ: `Equal` at a tuple type is the
  tuple of the equalities of its fields, each cast along the earlier
  ones, which the kernel has. Rocq fails there ("dependent equality");
  Selsam and de Moura need UIP for it, which the proofs that are one
  give here.
- Rocq and `grind` write the same sub-proof again where two paths reach
  it. Here each step is a statement of one sequence, named once and
  mentioned after: the proof is a DAG written flat, as a body is.

**Numbers.** Nelson–Oppen exchanges equalities between the terms both
theories share. Integer arithmetic is not convex, so a complete exchange
branches; `proofs.md` asks less: two arguments of type `Natural`,
`Integer` or `Part` are equal where decided arithmetic decides it. So
the closure asks the arithmetic on demand, of the pairs that would merge
two calls, and the other way group 2 of the made hypotheses gives the
arithmetic what the closure proves of its atoms.

**Cycles.** `x == .Successor(x)` is no contradiction for a congruence
closure; Z3 adds an occurs check. `proofs.md` states only injectivity
and disjointness, and neither Rocq nor `grind` refutes a cycle. Not in
this phase.

## Where each part lives

- **The closure** is `luminus_decide` (`closure.rs`): it reads no term.
  A problem is nodes, each a leaf or a head applied to nodes, with for
  each argument whether it is compared (congruence is taken), skipped (a
  proposition) or fixed (the result type reads it: merged only where it
  is the same node); what each head is (a constructor of which type and
  number, which of its fields are taken apart, a `.Class` of a quotient
  none); the equations and the differences, each with its source; and
  the goal. It answers with an explanation, steps in a flat array, each
  naming earlier ones by index: a hypothesis, symmetry, transitivity, a
  congruence of two calls with a step for each argument that differs, a
  field taken out of an equation of two constructors, an equation the
  arithmetic gave, and the ends: two constructors that meet, a
  difference whose sides meet. Or with the pairs of numbers it would
  need to go on, which the elaborator decides and hands back as
  equations, until none is new. Unit tests over problems, as for the
  simplex.
- **The reading** is the elaborator's (`equality.rs`): values brought
  to their normal form by computation, then interned as nodes. A call of
  a member is its head; a constructor states its type and number from
  its declaration; a closed number is a leaf of its value; a field `e.f`
  whose type reads no other field is a head of its own applied to `e`; a
  stuck `match`, a call that is no term and a call of `bitwise` are
  leaves. Leaves are one node where they convert, compared only within
  one bucket of their kind and type. The positions of a head are read
  off its telescope once per head. Only the searcher reads this way:
  the kernel types the proof and reads no closure, so this is no second
  copy of a rule.
- **The proof** is written by the rules, as a sequence of statements,
  one for each step used, each `step: Equal(l, r) = ...`:
  a hypothesis is its variable; symmetry and transitivity are calls of
  the lemmas of the prelude; a congruence is `congruence` over a
  function of the arguments that differ, a tuple of them where they are
  several (`congruence_with` where the function would name what a
  lambda does not capture, `proofs.md`, Equal types); a field taken out
  is a projection of the proof; an equation of numbers is a decided
  hole; and a contradiction is the `match` with no branch on the proof of
  `Empty`. The hole is solved to the sequence. It is checked where it is
  written, so a step the rules refuse is a fault of the compiler,
  reported there, never a refusal of the block.

## Parts

As phase 18, the phase is cut into parts, each committed whole.

**A. The closure and the goals of equality.**

- `luminus_decide/closure.rs`, its explanation, its tests.
- The reading and the proof in the elaborator, as above.
- Goals: `Equal(a, b)` at any type that the arithmetic does not decide,
  `Not(Equal(a, b))` (with `Equal(a, b)` added, two sides of a
  difference meet or two constructors do), and `Empty` (`absurd()`)
  where the arithmetic finds no refutation. A function type to one of
  these under its parameters, as now. Two sides that convert are
  `.Reflexivity`, before any closure.
- Hypotheses: every `Equal` and `Not(Equal)` in scope at any type, and
  what the constructors say of them, read again until nothing is new.
  The work spent taking equations apart is a budget that only refuses
  (LUS9002).
- Numbers inside calls by the arithmetic, on demand.
- The error is LUS3002, with the place where the two sides differ;
  a term in a message is not written yet, so it names the place and not
  the forms.
- Library: `logical.lus` (18 and 3), `rationals.lus` 630,
  `rounding.lus` (eight).

**B. What the closure gives the arithmetic, and the rest of the
closure.**

- Group 2 of the hypotheses the checker makes (`proofs.md`, Hypotheses
  the checker makes): the problem read once; the closure over its atoms
  of type `Natural` or `Integer` gives `Equal(s, t)` for two atoms it
  proves equal, `Equal(atom, k)` for an atom equal to a closed value
  read modulo evaluation, and a call read by a literal with an argument
  replaced by the closed number it equals; then the problem read again.
  Each made hypothesis is a hypothesis with its proof, as group 1.
- Congruence at a position a later parameter's type reads: the later
  argument cast along the equation, and `congruence` over the tuple.
- A hypothesis `Equal(e, (a, b))` gives `Equal(e.f, a)` of each field.
- Cases: a refutation that waits on a `match` stuck on a value of a
  `type` with no index, split once per constructor with `Equal(s,
  .C(fields))`; the number of splits a limit that refuses.

**C. Equal types and the branches.**

- The default branch binds one erased name for each constructor that
  has a branch of its own, of type `function (fields, Equal(scrutinee,
  .C(fields))) -> Empty` (`luminus_terms`, `BranchForm::hypotheses`;
  `matching.rs`; `rows.rs`, `bind_hypotheses`); the closure reads it as
  a difference. A row reached on two paths has the fact that the
  scrutinee is none of the earlier rows made only of constructors, a
  function the elaborator writes from those on its path (`rows.rs`).
  `syntax.md` says today that `_ { }` has none; it changes with this,
  and the kernel `CLAUDE.md` loses the line under "Not there yet".
- A `match` on a quotient that gives data takes a decided hole of the
  function type where no local proves it (`rows.rs`, `respected`).
- A cast at two arguments both written with constructors, as
  `.Successor(n)` and `.Successor(m)` with `Equal(n, m)` in scope: the
  pair is decided by the closure, and the family is written over the
  position, not over a variable (`expression.rs`, `cast_where_equal`).
- A `cast` on a constructor of a `type` with an index, and a cast that
  waits between two function types: no program reaches either. They
  stay in README Open, as `phases.md` allows.

## Moved out

- **`NoSize`, to phase 22.** A hole of it is `size_of(layout(T)) == 0`,
  proved by `.Reflexivity` where the size computes, and `layout` is an
  `external` with no rule until phase 22 gives the layouts. What a fact
  in scope gives is read now as any `Equal` at `Natural`; a fact of
  function type matched first-order against the parts of the type is
  the mechanism `Splits`, `Objective` and `NoMask` share, which phase 21
  builds with them. The tag is already decided once at the declaration
  (`matching.rs`, `needs_tag`), and nothing in the library asks a
  `NoSize` hole.
- **The goal between `contents(x)` and a list of cells, and the same
  address, to phase 22.** Both read memory, which phase 22 builds.
- **The `Array(T, n)` read as a `List(Content(T))`** (12 errors) is
  Cells and paths, phase 22, not a cast at arguments that differ.

## Tests

- `luminus_decide`: problems with their explanations, a contradiction of
  each kind, the pairs of numbers asked, the budget.
- `tests/equality/`: goals that hold, at a type with no index, with
  one, through a field, at a function type, with numbers inside calls;
  LUS3002 where a goal fails; refutations by constructors; the default
  branch; casts through constructors.
- `tests/arithmetic/`: goals that hold only with group 2.
- The library: the count above, each one left and what it waits for.

## The coordinator's answer

Build A to C in this session. Write a program for each of the two casts
README Open holds, and build it or say why the language refuses it.
Weigh the cycle `x == .Successor(x)` against Agda's unifier, which
refutes it.

## What is built

- **The closure** (`7ade845`): `luminus_decide/closure.rs`, the reading
  and the proof in `luminus_elaborator/equality.rs`, the proof writer in
  `luminus_kernel/writer/proof.rs`. Goals `Equal` at any type, `Empty`
  and `Not(Equal)`; constructors taken apart and disjoint; differences;
  numbers inside calls asked of the arithmetic.
- **The cycle is a contradiction.** The kernel's unification already
  refutes `x == .C(.. x ..)` (the cycle rule of Cockx, Devriese and
  Piessens), so the closure only finds the cycle and writes `x == t[x]`,
  refuted by `match` inside a function of `x`, where `x` is a variable.
  It is no new trust and makes writable what a program could only state
  by a lemma proved by induction. `proofs.md` says so.
- **Group 2 of the hypotheses the checker makes** (`67e5e55`), asked
  only where the problem is not refuted without it: it only adds facts,
  so it changes no answer, and the library run keeps its time.
- **Congruence where a proposition reads an argument that differs**,
  over the tuple of the arguments and the propositions; tuples and
  records read as constructors at their fields; a field of a value that
  waits a head of its own.
- **Equal types and quotients** (`0103c7b`): the cast decides the
  equation of a pair of any type; `respected` takes the decided hole.
  The cast on a constructor of an indexed type keeps waiting: the same
  computation is written through a `match` on the proof
  (`tests/equality/casts_open.lus`). The waiting cast between function
  types is compared by calling both, which a program now shows.

The library: 184 errors before the phase, 156 after, in the same time
(40 s). Every equality hole of `logical.lus` passes, and the refutations
of `rationals.lus` 630 and of seven `.Nan` branches of `rounding.lus`.
`rounding.lus` 3274 waits on its lemma at 2591, which the kernel refuses
(LUS7001, FieldCount, before this phase). `logical.lus` 2147 is a
hand-written chain now reached because the statements before it pass.

## What is left, with its design

Three items of the phase are not built. Each is ready to build; the
first is a change of the term and of the kernel's rule of a `match`.

**The hypotheses of the default branch** (`phases.md`, owed; README Open,
what phase 11b left). The kernel cannot make the type `function (fields,
Equal(s, .C(fields))) -> Empty` as a value, so it is stated in the term
and checked by reading, as the hypotheses of a branch are today:

- `Hypothesis` (`matching.rs`) gains a second kind beside the equation:
  the constructor `C` excluded, the scrutinee and its type. The driver
  answers the stated type. The elaborator writes it through the rule of
  a function type, its binders the fields of `C` at the parameters, then
  the `Equal`, then `Empty`. The kernel's driver reads it off the term.
- The rule checks it by reading: a function type of as many binders as
  `C` has fields plus one, each field's type converting with the field
  of `C` given the ones before, the last the known `Equal` of the
  scrutinee and `C` at those fields, the result the known `Empty`.
- `default_branch` binds one erased variable for each constructor with
  a branch of its own, in an environment frame as `bind_hypotheses`
  does, and offers them; the term writes them with `branch_with`.
- Every place that opens a default branch gives it those variables:
  `evaluate.rs` (509, 2558), `convert.rs` (2049), `positive.rs` (538),
  `class.rs` (709), `shape.rs` and `quote.rs` (590, 1007), and the count
  of uses, whose replay binds them as it binds the hypotheses of a
  branch.
- `rows.rs` enters them in the scope of the default branch; the closure
  reads such a type as an excluded constructor: a class that holds a
  node of `C` is a contradiction, the hypothesis applied to that node's
  fields and the proof that it is the scrutinee. With no field it is
  the difference it is today.
- The fact of a row reached on two paths (`syntax.md`, Rows) is then a
  function the elaborator writes from those on its path; `syntax.md`
  loses "The branch of every other constructor, `_ { }`, has none".

**Cases** (`proofs.md`, Decided equality, Cases): a refutation that
waits on a `match` stuck on a value `s` of a `type` with no index, split
once per constructor. It needs the refinement of `s` under each
constructor while the branch's proof is searched, which the elaborator
has for the rows of a `match` (`Check::probe`, `refine_to`); the proof
is a `match` on `s` with the refutation of each branch, written as a
part of the proof (`ProofPart`) the writer does not have yet. The number
of splits is a bound that only refuses.

**Group 2, last kind** (`proofs.md`, Hypotheses the checker makes): a
call read by a literal, a product, a quotient or a remainder, one of
whose arguments the closure proves equal to a closed number, gives the
equation of the call with that number in its place. Products and
quotients are no atoms of a reading, so this walks the goal and the
hypotheses for those calls; `of_atoms` is where it goes.

## The second session

What the first session left is built, in seven commits from `b323d7a`
to `3b74e11`. The library goes from 156 errors to 146, in the same time.

- **The LUS7001 of `rounding.lus` were two defects of the compiler**,
  both older than this phase:
  - `one_value` built the constructor of a record found through the row
    of an `Equal` at the instance and the site of the `Equal`: one site
    named two blocks (Malformed). A `Record` now holds its constructor as
    the mention of its former reads it (`b323d7a`).
  - Quote wrote a stuck `match` on a variable that a computation had given
    a value as a `match` on that value, where the rule asks hypotheses no
    branch states (FieldCount, all nine). It now writes the function of
    the variable the `match` was typed in, bound with its type and called
    on the value, as Agda keeps a pattern lambda (`0d041b2`).
  - `rounding.lus` 3274 then needed the closure to read a record of facts
    by its fields (`4f3908a`).
- **The default branch's hypotheses** (`e5d53c1`), checked by reading
  (`states_exclusion`) and read by the closure as excluded constructors.
  A file that knows no `Equal` or `Empty` states none, so a default
  branch states all of them or none.
- **The facts of a row reached on two paths** (`358cd2b`): binders of its
  join point with `= _`, proved at each leaf with the hypotheses of its
  path.
- **Cases** (`1eb0066`): a refutation that waits on a `match` on a
  variable of a `type` with no index, split by `Check::probe`, its proof
  `ProofPart::Cases`.
- **Group 2, last kind** (`3b74e11`): products and quotients.

What is left:

- A statement that takes apart a variable a computation gave a value is
  not written back (quote refuses, LUS9003): the function of the
  variable would need the type of the rest of its sequence, which a
  sequence that stopped does not hold.
- The default branch of a `type` with an index has no hypothesis.
- Cases split a variable only: a `match` stuck on a call has the
  equation in each branch, which the stuck `match` does not reduce by.
- A remainder in group 2: its equation is refused by the kernel in the
  decided term of a hole in a block (`luminus_kernel`, `typing.rs`,
  `check`, at an argument of a call).
- Older than this phase and outside it: a hole decided by a quotient by
  a term inside a `loop` is refused by the kernel (Recursion), for
  example `function (n: Natural, d: Natural, h: d == 2) -> n / d <= n {
  { m: n / d <= n = loop l { l.break({ _ }) }; m } }`.

## The third session

What the second session left is built, in six commits from `df5ee58` to
`71869c7`. The library goes from 146 errors to 143, in the same time
(40 s).

- **The quotient inside a `loop`** (`df5ee58`) was the elaborator's.
  The statement `m: T = loop l { l.break({ _ }) }` binds `r = l(fuel)`
  in front of itself; the hole, waiting on the divisor's proof, was
  settled when the statement ended, and the hypothesis stage took
  `r.value`, whose type is the goal, from the scope as it stood there: a
  call of the loop inside its own body, which the kernel refused
  (Recursion). The decisions of proofs at the end of a statement now
  stand in the scope the unknown was made in (`unify.rs`,
  `in_own_scope`). The four early `settle_hypotheses` calls stay: they
  decide when a hole is solved, not only where, and the suite fails
  without them.
- **The remainder in a block** (`c708511`), and the quotient with it: the
  decided term is closed over its locals as its own binders, and its
  goal held the unsolved proof that the divisor is not zero, whose type
  read the outer local. Quote now says such a term waits on the unknown
  (`quote_closed`), and the hole waits. Group 2's last kind reads
  remainders.
- **The default branch of a `type` with an index** (`7e00a5c`) states
  `function (fields, Equal((i, s), (j, .C(fields)))) -> Empty`, at the
  tuple type of the indices and of the type at them, which the kernel
  opens as the equality of the indices and of the values cast along it.
  The closure reads it as an excluded constructor. Its fields are
  `ghost`, which the non-indexed form lacked too (LUS2057 on a field of
  a type used once).
- **Cases on a `match` stuck on a value that is no variable**
  (`9766176`): the value is taken over by a new variable with its
  equation, the hypotheses that read it over the variable
  (`Check::over_variable`), then split; `proofs.md` states it. A call of
  a member with no body is now an occurrence for `quote_abstracting`, as
  a neutral is.
- **A take written back** (`fb8485f`): a statement that takes a value
  apart states the type of its sequence, as a `match` its motive, and
  quote writes a stopped one over a replaced variable as the function of
  that variable. The term format changed (`store.rs`); the oracle gains
  `TakeType`.
- **`rounding.lus` 5686** (`71869c7`) was quote writing a mention read
  through a mention with no site at the site of the reading around it,
  of another block: one site named two blocks. It is the second defect
  of a site paired with the wrong block (`b323d7a` was the first), and
  the kernel's `instance_under` is what catches it. The ratio lemmas of
  `memory.lus` (342, 410), which phase 23 waits on, were the same
  defect and are admitted now.

What is left: nothing that `phases.md` owes for phase 19. The library's
remaining errors are owed by later phases.
