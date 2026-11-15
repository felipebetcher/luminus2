# Decisions for the rewrite of `language/`

This list is drawn from the judgements of the 875 rules (`a1` to `a7`,
each `rules.md`) and the three reviews of the compiler (`s1` to `s3`,
each `review.md`), all in `scratchpad/foundation/audit/`. A row is cited as `a4 r21`: the
judgement `a4`, the 21st row of its table counted from the top. A
finding of a review is cited as `s2 f1`. "Sure" is how sure the decision
is: **high** (the text, a program or a soundness argument settles it),
**medium** (the argument holds and one question is open, which the row
names), **low** (a judgement to weigh).

Where two judgements proposed different mechanisms for one need, section
1 chooses one, and section 2 says why. Probes cited by path are under
`scratchpad/foundation/audit/`. Those marked "re-run" were checked again for this list with
the built compiler.

The user read section 7 and approved the list, with amendments that are
now part of it:
- recursion where nothing runs, and at the top level, gets an inferred
  measure (1.18);
- a loop that polls states a limit (1.14);
- operators stand only where the operation is erased or an instruction
  (1.6);
- an empty block may give a tuple whose fields are all found (2.2).

---

## 0. What the rewrite starts from

- `library/` and `examples/` have no loop in an earlier form. Every loop
  takes the form of `values.md`, `loop` (commits `0fd08f9`, `30a0ba7`).
  So `scratchpad/foundation/README.md`, To do 1, is done, and a chapter
  may cite any loop of the library as an example.
- Every `external` of `library/` has its row in `model/README.md`, held
  by `model/rows.sh` in the commit hook (commit `935fde6`). Where a
  decision below changes an `external` (`text_frozen`, `Blocking`, the
  signals, the visibility of stores, the laws of apartness), its row
  changes with it, and the hook refuses a commit that forgets it.
- `language/README.md` can then say that every `external` of the library
  is paired with its lemma in `model/README.md`, not only those of memory
  and concurrency.

---

## 1. The general mechanisms

Each mechanism gives the rule as the language states it, the chapter that
owns it, what the library declares, the rows it replaces, and what it asks
of the compiler. The argument comes last. The mechanisms are ordered by
how many rows they replace.

### 1.1 The library declares the roles the language reads

**The rule.** A form of the language that stands for a definition of the
library reads it through a **role**. Examples of forms: a literal, an
operator, `==`, a `match` hypothesis, the fuel. A role is declared once,
on the declaration that plays it, by an attribute that only a file under
the root `std` may write. The checker checks the shape of the role where
it is declared, and a wrong shape is an error there. Two declarations of
one role are an error, and so is a role the run needs that no declaration
plays (LUS1004, naming the form). Every module that declares a role is in
every run, as the prelude is, but is in scope only where it is imported.
No rule of `language/` names a definition of the library. A rule names
the role, and the library file says which definition plays it.

**Owner.** `library.md`, a new section "Roles". `syntax.md`, Modules,
keeps LUS1004 and points there.

**What the library declares.** One attribute on each declaration that
plays a role. These are `Natural`, `Equal`, `Empty`, `Unit`, `List`,
`Pointer`, `Accessible` and the fuel, `cast`, `Effects`, the traits of
the operators, the operations of each number system (1.7), the types
`Content` and `Layout`, `static`, and `alloca`. `alloca` is declared,
since today no declaration of it exists (`a5 r55`).

**Rows it replaces.**
- `a1 r9` (part), `a1 r12`
- `a2 r32`, `r37`, `r52`, `r53`
- `a3 r16` to `r21`, `r26` to `r30`, `r58`
- `a4 r34`, `r35`, `r46`
- `a5 r22`, `r35`
- `a6 r30`, `r33`, `r52`, `r53`
- `a7 r24`
- The list of names of `values.md`, "What the checker treats specially".
- The sentence of `values.md` on a local definition of one of those
  names, which existed only because of the names.

**What it asks of the compiler.**
- One attribute.
- One registry from a role to its member, filled when a block is
  admitted. It replaces the nine lookups of `s2 f1`.
- `state_known` and `judged_former` read the attribute and stop reading
  spellings.
- A role whose shape fails is an error at its declaration, not a
  statement dropped in silence. Today it is dropped in silence:
  `definition.rs:1259` (`s1 f2`, `s2 f1.3`).
- A role that is not a kernel `Known` carries its expected type, and the
  kernel types the declaration against it (`s2 f1.4`).
- `writes_cells` goes, since the modules of roles are always in the run.
  Its guess refuses `probe/alias2.lus` (`s2 f1.2`).
- Then `s1 f4` (one key and one hook for what a block states it read)
  follows.

**Argument.** The principle "nothing is handled by the name of a thing of
the library" rules out the present text, and the reviews show what the
names cost:
- A role is captured by a local definition of the same spelling
  (`s2 f1.1`).
- A role whose shape fails is dropped with no error. Then a program that
  checked in 0.06 s fails after 39 s with LUS9002 (`s1 f2`).
- Each phase still owed adds dozens of names to the compiler and to the
  text.

Agda binds `{-# BUILTIN NATURAL ℕ #-}` in its library and checks its
shape there. Rocq binds with `Register … as core.eq.type`. Rust's
operators are lang items (`#[lang = "add"]`). Lean hard-codes names in
its elaborator, and that is the design these findings show going wrong.

Only `std` declares roles, because a role is part of the language: there
is one `Natural` per run. What a program may declare of its own types is
given by 1.2, 1.3, 1.5 and 1.6, and those are open to every module.

**Sure:** high.

### 1.2 Properties of a type are read by one walk, and a declared former declares its leaves

**The rule.** A question about every part of a type is a **property of a
type**. The properties are:
- its class (rule 2);
- whether it holds a code address;
- whether it has one value, or none (1.12);
- whether a former is positive in an argument;
- the judgments `depth`, `Splits`, `Objective`, `Capturable`, `NoMask`,
  `NoSize` and `Plain`;
- "of its thread, never stored" (1.13).

Each property is read by one walk.
- **Parts.** The walk reads a type at its head: the fields of each
  constructor at its parameters, the fields of a tuple type with their
  marks, the branches of a `match` that waits, the binders and result of
  a function type, and the arguments of a declared former.
- **Leaves.** A variable is answered by a fact in scope at a part of the
  asked type. A sort or a proposition is answered by the property itself.
  A declared former is answered by what its declaration states.
- **Cycles.** A `type` met again at the same parameters counts once. At
  other parameters it is read again, up to the bound of the check. A
  cycle reads as least for the class and as greatest for the judgments
  (coinductive, as auto traits are).

Each property gives only its leaves and how the answers of the parts
combine.

**What a declared former declares.** A declared former is an `external`
that gives a sort. On each `Type` argument it states its polarity, how its
values hold that argument, which is also how the walk reads it:
- **strict**: as a field holds its type, entered as a field (the `T` of
  `Array(T, n)`);
- **positive** and **negative**: as a function type holds its result and its
  binders, read so (the `Get` and the `Give` of a `Trade`);
- **unused**: no value holds one, and the walk does not enter it (the `T` of
  `Pointer(T)`, which must admit `Pointer(Self)` and yet leave `Pointer(T)`
  `free` and objective whatever `T` is).

With nothing stated, the argument is mixed: the walk does not enter it, and
the former is positive in it for no property. A former of class `free` or
`linear` gives data: `Objective` and `Splits` hold of it as of the arguments
the walk enters, so `u64` needs no declaration. Any other property, and
every property of a `ghost` or `tracked` former, holds only where stated.
The last pass found that one reading per argument ("entered or not") could
not serve `Pointer` and `Trade` at once, and took Agda's lattice of
polarities, which can. This is Rust's
`unsafe impl Send` and `impl !Send` written beside the type, and Agda's
`POLARITY` pragma for postulates. What a declaration on an `external`
states is trusted as the `external` is: it is part of its assumption, and
any module that may write an `external` may write it.

**Owner.**
- `theory.md` gets a new section, "What a type is made of": the walk, its
  leaves and its cycles. Rule 2 (the class) is stated there as the first
  property.
- `proofs.md` keeps what each judgment means: `Depth`, `Splits`,
  `Objective`, `NoSize`.
- `concurrency.md` keeps `NoMask` and "never stored".
- `syntax.md`, Inductive types, keeps positivity and points to the walk.

**What the library declares.**
- The leaves of each judgment on its formers. Examples: `Stake` is
  objective, `Frozen` is not; `Mask` reaches its bound.
- The polarity of the formers that need it: `Pointer`, `Box`, the sides
  of `Trade` (not entered), `Give`, a wand's left side (not entered).
- `NoMask` gets a declaration. Today it has none (`a6`, Missing).

**Rows it replaces.**
- `a1 r9`, the soundness defect: `Bad = ghost type { Make(n: Neg(Self)) }`
  proves `Empty` from no hypothesis. Re-run:
  `a1/p/r/positivity_declared.lus` is still accepted.
- `a6 r78`, `r100` to `r103`
- `a7 r15`, and the Missing items "tracked over a ghost type" and "the tag
  clause"
- `a2 r19`
- `a4 r34` (part)
- `concurrency.md`, Masks: the walk written again, "except inside … the
  `Give` and `Get` of a `Trade`"

**What it asks of the compiler.** This is `s1 f1`:
- one decomposition of a type, for types what `Form::parts` is for terms;
- one driver that owns the memo, the stack of types met and the fixed
  point, in place of seven walks with three different rules for a type
  met again;
- `has_one_value` and `one_value_inside` stop disagreeing on a function
  type into a type of one value;
- `judged_former` (`s2 f1.5`) is replaced by the declarations;
- the "decided by looking" holes of `s2 f3` are one decider each.

**Argument.**
- The walk is written three times in `proofs.md`, with small differences
  ("`Self` as in `Splits`").
- The kernel has seven walks that answer one question two ways (`s1 f1`).
- The phases still owed add four more: `NoMask`, never stored, `Plain`,
  the positivity of `Trade`.
- The default "positive in every argument unless the library says
  otherwise" makes a consistent axiom inconsistent. Rocq and Lean treat
  an opaque constant as positive in nothing.
- rustc reads every structural trait through one table
  (`structural_traits.rs`) and one search graph, coinductive for auto
  traits.

`NoSize` becomes a judgment of this walk, not a goal of the arithmetic.
As a goal of the arithmetic, a fact `NoSize(T)` cannot answer for
`(a: T, b: Tok)`, since a record's size rounds by alignment, which is not
linear (`a6 r78`, `p/nosize.lus`). Its code is LUS3003. The prelude's
definition `size_of(layout(T)) == 0` stays what it proves, and the
judgment joins the trusted list of `language/README.md` beside `depth`
and `Splits`.

**Sure:** high on the mechanism and on positivity. Medium on `NoSize` as
a judgment. It would be settled the other way if the walk could write a
proof from the layout lemmas, and then it would not be trusted.

### 1.3 A token with a part, a cut or a forgetting: traits of `memory.lus` with an instance per former

**The rule.** The checker's moves on a token are calls of library
functions found through an instance. There is one trait of `memory.lus`
for each kind of move:
- `Fractional(F)`: `split`, `join`, and the law that relates them, over
  the former's `Part` binder;
- `Forgettable`: forget a content of class `free`;
- `Freezable`: freeze and thaw;
- the cut and the mend by field of a former other than `Access`: with a
  shell, or none, as for `Device`. The cut of an `Access` by field and its
  mend with the shell stay built into the checker, as the kernel's forms
  `Cut` and `Mend` (`s3 f2`), and stay on the trusted list. A new record
  adds no `external`;
- the range moves of arrays: phase 24d.

The search finds the instance a former has through the table of instances
(1.6), or a fact in scope, and writes `instance.split(…)`. Where the
search would split a token by part, `Splits` of its former holds exactly
where the former has a `Fractional` instance. A cut by part scales each
`tracked` field whose former has one. A token "holds no more than its
type", which the mend uses, where its former is declared to have one
value (1.2).

**Owner.** `tokens.md`, The search for tokens: the rule of moves. The
traits and their instances live in `memory.lus`. `memory.md` keeps what a
piece is and what its content is.

**What the library declares.** One instance per former and trait:
- `Access`: `split_part` and `join_part`;
- `Allocation`, `Stake`, `Device`, `Seen`: theirs;
- an allocator's `A.Owned`: its own `split` and `join`, already fields of
  `Allocator`;
- `Device`: its cut by field with no shell.

**Rows it replaces.**
- `a4 r19`, `r20`, `r34`, `r35`
- `a5 r24`, `r28`, `r29`, `r30`, `r37`
- `a6 r102` (the `Splits` leaves)
- the table of moves of `tokens.md`
- the three lists of formers with a part, in `tokens.md`, `memory.md`
  and `proofs.md`, which disagree with each other (`a4 r34`)

**What it asks of the compiler.** This is `s3 f3`:
- `halved`, `part_taken`, `joined`, `emptied`, `content_taken` and
  `thawed` are each written once over an instance;
- the move names leave `library.rs`;
- the defect it fixes: a whole `Allocation` asked at `part = 1/2` writes
  `split_part` on it and reports LUS2001 at the user's call
  (`s3/probes/alloc_split.lus`);
- it pairs with `s3 f2`, where each step kind gives its relation, its cut
  and its mend;
- it pairs with `s3 f7`, where the elaborator asks the kernel's `Known`
  in place of recognizing memory formers again.

**Argument.**
- Iris declares `Fractional Φ` per predicate, and its proof mode splits
  any of them by one rule.
- The language already models "the split of this former" as data the
  library supplies, for allocators alone (`Allocator.split`).
- Using the traits, instances and table the language has, in place of a
  new declaration form, is the least mechanism.
- A program's own token with a part (a lease, a user's allocator) splits
  with no change of the compiler.

**Sure:** high.

### 1.4 Facts are found by their type

**The rule.** A **fact** is a value of a declared former of sort `ghost
Type`: an `external` with no constructor to build it. Examples are
`Frozen`, `Invariant`, `Permanent`, `Exposed`, and the facts of a thread
`In`, `Acquires` and `Releases`.
- A binder left out whose type is a fact is answered by a fact of that
  type in scope, compared by the arguments the request fixes. The address
  is the first argument of type `Pointer(_)`, where there is one. Its
  open arguments are unified.
- A fact is copied, not used.
- A fact a statement leaves with no name stays in scope.
- Two facts that answer and do not convert are LUS4020, as in the rest of
  the search.

**Owner.** `tokens.md`, The search for tokens. `syntax.md`, Blocks, and
`match`, Patterns, point there.

**What the library declares.** Nothing beyond the declaration's sort.

**Rows it replaces.** `a2 r42`, `a2 r46`, `a5 r18`, and the four names in
`syntax.md`, Blocks and `match`.

**What it asks of the compiler.** The search reads its candidates by the
type of the former, as `tokens.rs::read` already does for the address
(`s3`, What should stay).

**Argument.** Two judgements proposed two mechanisms. `a2` proposed a
property declared on the former. `a5` proposed reading it off the
declaration's shape. The shape is enough:
- A `ghost` value is erased and may be used any number of times, so
  copying it is sound.
- Any value of exactly the asked type is a well-typed argument.
- A `ghost Natural` is not a fact, since `Natural` is no declared former.
  That answers `a2`'s worry.

`Frozen` cannot be a `proposition Type`, since a proposition promises to
be objective and `Frozen` is not (`theory.md` rule 2, `proofs.md`,
`Objective`). So the rule cannot be "a proposition is answered by a
hypothesis", which already exists. VeriFast and Viper treat every
predicate alike.

**Sure:** high.

### 1.5 One comparison and one equality, for every type

**The rule.**
- **Fixed arguments.** An argument a request fixes, of any type, is
  proved the same as what a candidate holds by conversion, then by
  decided equality. The content and the address are such arguments.
- **Casts.** A value of `F(…, a, …)` stands where `F(…, b, …)` is
  expected along `a == b` for any `F`: a `type`, a declared former, a
  variable, a stuck call, at any depth of `Type` arguments.
- **Injectivity.** Two applications of one declared former are compared
  by their arguments, and unification takes them apart (`theory.md`). A
  function defined by `match` whose branches give distinct constructor
  heads is inverted, by unification and by decided equality alike.
- **Two procedures.** Decided equality and decided arithmetic share every
  equality between terms they both see, to a fixpoint, after purification
  (Nelson–Oppen).

**Owner.** `proofs.md`, Decided equality and Equal types. `theory.md`,
Conversion, keeps the injectivity of declared formers.

**What the library declares.** Nothing. The function `contents` is
inverted because of its shape.

**Rows it replaces.**
- `a1 r12`
- `a3 r15`
- `a5 r20`, `r21`
- `a6 r38` (group 2), `r39`, `r40`, `r60`, `r61`, `r67`, `r84`, `r85`
- `a4 r44`

**What it asks of the compiler.**
- The fixed-argument rules of `tokens.rs` become one comparison.
- Inversion of constructor-headed definitions goes in `unify.rs`, read
  also by the closure of `luminus_decide`.
- The class of an address is read from the congruence closure, in place
  of the second union of `addresses::class` (`s3 f2`).

**Argument.**
- Casting needs congruence, which holds for every function. It does not
  need injectivity. Re-run: `a6/p/rules_probe.lus` `stuck_inner` and
  `stuck_top` are refused with LUS2001. Lean's `▸` and Agda's `subst`
  transport along any motive.
- `Equal` is equality, so refusing `Count(xs)` against `Count(ys)` with
  `xs == ys` in scope buys nothing.
- Purification is what the chapter already cites. Without it,
  `Equal(.Some(a), .Some(b + 1))` gives no `b < a` (`a6 r39`).
- Two judgements proposed two mechanisms for inverting `contents`: `a1`
  by its shape (Agda's injectivity analysis), `a6` by a declared law. The
  shape wins: it asks no declaration, trusts nothing, and serves a
  program's own functions. A declared law remains for what has no body:
  the views of 1.7.

**Sure:** high on casts and on fixed arguments. Medium-high on
purification and inversion.

### 1.6 Instances are declared beside their type or their trait; an operator is the operation of an instance

**The rule.**
- **The table of instances.** It is the set of declarations
  `#[instance]` on a definition whose value is an instance of a trait at
  a former. The declaration stands in the module of the trait or of the
  former (Rust's orphan rule). A binder of a trait at a type whose head
  is that former, left out, takes that instance. This is one lookup by
  head, with no backtracking.
- **Coherence.** Modules form no cycle (LUS1003), and a declaration names
  both the trait and the former. So at most one module can write it: the
  one of the two that reaches the other. Two declarations in that module
  are an error there.
- **Operators.** `+ - * / %` at a type are the operation of the instance
  of `Addition`, `Subtraction` and the rest at that type. `<` and `<=` are
  `Less` and `LessOrEqual` of its `Order`. Where no sort is expected, a
  comparison is `decide` of the instance's decision.
- **No hidden call.** An operator stands only where that operation is
  erased or is an instruction of the backend's table. Elsewhere it is an
  error, whose fix writes the call: `instance.sum(a, b)`. This is "no
  hidden call".
- **Owed and given.** Each trait of arithmetic states what its operation
  owes (`Owes`) and the equation its result gives (`Gives`, an erased
  field). An operator gives `(r, same: Gives(a, b, r))`, which a tuple
  pattern names.

**Owner.** `tokens.md`, Traits and instances: the table and coherence.
`values.md`, Operators, keeps only what no instance says:
- NaN in comparisons;
- the two roundings of `a * b + c`;
- `%` with no float instance;
- addresses;
- erasure at the numbers.

**What the library declares.** One `#[instance]` per (trait, former) in
`prelude.lus`, `fixed_integers.lus`, `memory.lus`, `floats.lus` and
`rationals.lus`.

**Rows it replaces.**
- `a3 r31` to `r40`
- `a5 r39`, `r40`, `r41`, `r42`, `r43`
- tokens.md's fixed table of about 40 instances, which already lacks
  `Rational` (`a5`, Missing)
- the operator tables `row`, `instance` and `decision` of `operators.rs`
  (`s2 f1`)

**What it asks of the compiler.** `operators.rs` reads the instance's
field in place of three tables keyed by domain. The table is filled from
the attributes as blocks are admitted (`s2 f1`, "The operator tables").

**Argument.**
- Rust's `a + b` is `Add::add(a, b)` with primitive impls. Lean's is
  `HAdd.hAdd`.
- Two judgements disagreed. `s2` keeps the table to `std`. `a5` lets a
  program fill it, so that a program's own number type (a fixed-point
  number, a modular integer) gets `minimum(a, b)` with its instance found.
  The second is chosen, since filling the table hides nothing: the call
  is written, and only its instance argument is found.
- The operator itself stays limited to what runs as an instruction or
  not at all, since a `+` that calls a function is the hidden call the
  README rules out. Zig refuses operator overloading for that reason.
- So a program's number type gets its instances found, and writes
  `add(a, b)`, not `a + b`.

**Sure:** high on the instances of `std`. The rule that an operator
stands only where its operation is erased or an instruction is confirmed
by the user. Medium on the orphan rule as the only rule of coherence,
since generic instances (an instance for `List(T)` at any `T`) are not in
the table today and stay out.

### 1.7 Numbers: one role per operation, shared by conversion and decided arithmetic; views into the numbers

**The rule.**
- **Number systems.** `Natural`, `Integer`, `Part` and `Rational` are the
  number systems. An operation of one is a role (1.1). The library
  states which function is the sum, the difference, the negation, the
  product, the quotient, the minimum. Conversion and decided arithmetic
  read the same operations:
  - conversion reads a product only by a closed factor, so its forms stay
    linear;
  - decided arithmetic reads more (`a6 r30`).
- **Closed values.** On closed values each operation computes in binary
  in one step. This is a trusted part (`language/README.md`). The kernel
  checks the operation's equations against its definition.
- **Views.** A type is read in a number system through a declared **view**:
  a function into `Natural` or `Integer`, with its injectivity and its
  range, as `natural` on the unsigned words and `integer` on the signed
  ones. Decided arithmetic and decided equality read equations and
  differences of the type through the view, and state the range of each
  atom they meet.
- **Unfold on demand.** An attribute marks a definition that is unfolded
  only on closed arguments, or where conversion compares it with another
  head: `bitwise`, `to_bytes`.
- **Literals.** A literal at an integer type owes that it fits: a hole of
  decided arithmetic, LUS2015 where it fails. With the sign or width a
  key, the hole is decided at the definition, by cases where the key's
  type is finite (1.9). A literal at a float type whose precision is a
  key is read in the same way.

**Owner.** `theory.md`, Conversion, Arithmetic: the operations conversion
reads. `proofs.md`, Decided arithmetic: the procedure and the views.
`values.md`, Literals: the literal owes it fits.

**What the library declares.** The operations of each system. The views
`natural` and `integer` with `integer_injective` and the range laws. The
attribute on `bitwise` and `to_bytes`.

**Rows it replaces.**
- `a3 r12`, `r13`, `r22`, `r27`, `r28`, `r30`
- `a6 r30`, `r31`, `r32`, `r33`, `r34`, `r38`
- `a7 r24`

**What it asks of the compiler.** This is `s1 f3`:
- one role in place of the enums `Computed`, `Interpreted` and
  `FractionFunction`;
- one reader of the heads of a number, with the product as its
  parameter;
- this fixes the conversion of `Integer` that `theory.md:575` promises
  and the compiler refuses: `Equal(a + b, b + a)` at `Integer` is
  LUS2001 today (`s1 f3`).

**Argument.**
- Two lists of the same operations already differ: `theory.md` reads
  fewer than `proofs.md`. One table cannot drift.
- Rocq's `lia` takes its operators from declarations the library
  registers (`zify`'s `Add Zify BinOp`), and a view is `zify`'s `InjTyp`:
  the injection and its range together.
- With the view, a new numeric type (a `Wrapping`, a bounded index) gets
  the arithmetic by one declaration.
- `natural_operation`, `size` and `align` need no rule, since reading
  through definitions gives them (`a6 r31`, `r32`).

**Sure:** high on one table and on the literal as a hole. Medium-high on
views.

### 1.8 Rules of computation may have a condition; the steps of lists are library lemmas

**The rule.**
- A rule of computation (`theory.md`) may take conditions: a lemma
  `function (…, condition: G) -> Computes(lhs, rhs)` with `G` a goal form.
- A rule with a condition is read only by the two decided procedures,
  never by conversion. Its condition is a hole decided where the rule is
  read. Where the condition is neither decided nor refuted, the goal is
  checked under each case.
- A rule with no condition is read by conversion as today, after the
  check of its critical pairs.
- No chapter lists the steps of `length`, `content_at`, `Full` or
  `FilledCells` over the functions of lists. They are rules the library
  states.

**Owner.** `theory.md`, Conversion, Rules of computation. `proofs.md`,
Contents, states the rule and names no function.

**What the library declares.**
- The unconditional laws as rules: the length of `append`, `take`,
  `drop`, `update`, `replicate` and `contents`.
- The conditional ones: `content_at` over `update` and `append`, the
  `Full` of filled cells, the seven `Filled` lemmas.
- The three laws of addresses inside a range of a range, in `memory.lus`.

**Rows it replaces.**
- `a4 r46`, `r47`
- `a6 r48`, `r49`, `r50`, `r51`, `r53`, `r68`
- `memory.md`'s list of length steps, which disagrees with `proofs.md`
  on `set_nth`

**What it asks of the compiler.** This is `s3 f4`:
- `contents.rs` has three tables keyed by the head of a list. They
  become one matcher over the lemmas indexed by head, in the
  discrimination tree the rules of computation already have
  (`rules_in_force.rs`);
- 45 names leave `library.rs`.

**Argument.**
- The trust does not grow: each lemma is a proof the kernel types.
- Lean's `simp` rewrites with conditional lemmas whose side conditions a
  decision procedure discharges. Isabelle's `simp` does the same. Dafny
  states its sequence theory as axioms of a prelude.
- A list function a library adds (`reverse`, `map`, `numbers`) then
  steps with no change of the compiler.
- Keeping conditional rules out of conversion keeps conversion
  unconditional, which its proof of ending (still open, `foundation`)
  needs.

**Sure:** high.

### 1.9 Decided holes: what a hole decides

**The rule.** `proofs.md` opens with these, each stated once.
- **One value.** A binder or a hole whose type has one value is that
  value. Such a binder is left out of a call, and such a result field is
  not given. A type has one value when it has one constructor and no
  field, or is a tuple type of such fields (1.12). This replaces "`Unit`".
- **One constructor.** A hole whose type is a `type` of one constructor
  is that constructor. Its index equations are decided, and each field is
  a hole. This covers a record of goals, `Full`, and part of `Valid`.
- **Under parameters.** A hole whose type is a function type into a goal
  is decided under its parameters, a bare `_` as a lambda. `Not(P)` is
  such a type.
- **Contradiction.** Any contradiction in scope decides a hole of any
  kind. The contradictions are:
  - a hypothesis that computes to `Empty`;
  - hypotheses the arithmetic refutes;
  - two different constructors made equal;
  - a cycle of constructors;
  - a difference whose sides the closure makes equal.
- **Cases.** A goal is split on a variable of a `type` with no index as a
  refutation already is. This holds for an equality goal too. An indexed
  type is split by the unification of `match`. The number of splits is a
  budget.
- **Disjunction.** A goal that is a `proposition type` whose constructors
  each hold goal forms is decided as their disjunction. Its term is a
  `match` on the decision of the first. `Lexicographic` and `Or` are such
  goals.
- A goal the decided procedures cannot answer is LUS3001, LUS3002 or
  LUS3003, by procedure.

**Owner.** `proofs.md`, the opening. `syntax.md`, Application, Holes,
points there.

**Rows it replaces.**
- `a1 r16`
- `a6 r14`, `r15`, `r26`, `r28`, `r29`, `r47`, `r51`, `r63`, `r65`
- `a7 r11`
- `syntax.md`'s rule of the `Unit` hole

**What it asks of the compiler.** This is `s2 f3`:
- one interface, `decide → Proved | Fails | NotMine | Waits`;
- one driver that does the refinement, the wait, the pass at the end of
  the definition and the function type, once for every decider;
- `NoSize`, `NoMask`, `Plain` and `depth` are one decider each.

**Argument.**
- Each rule above is shown refused today on a sound program: re-run of
  `a6/p/lex_disjunction.lus` (LUS3001, "neither of its two cases does"),
  and `a6/p/rules_probe.lus` `cycle` and `meets`.
- Sound programs are refused: the goal holds in every case, or the scope
  is contradictory. A program's only way out today is boilerplate
  (`none: Empty = _;`) that buys nothing.
- Lean's `omega` refutes the negated disjunction as a whole for this
  reason. `cases c <;> rfl` splits an equality.
- SMT-based provers (Dafny, F*) prove any goal from a context with no
  model.
- A hole's term is checked by the kernel, so a wider search adds no
  trust.

**Sure:** high on contradiction, `Lexicographic`, one value and one
constructor. Medium on splitting indexed types and on a general `Or`,
whose cost needs measuring.

### 1.10 Where paths meet: one rule for the end of a block, of a `match`, and of a loop's turn

**The rule.**
- **Paths.** A **meeting** is a point where several paths join with
  tokens and written variables. The ends of a block are a meeting with
  one path. The ends of a `match` are one. The entry of a loop, each call
  of its name and each exit are one. A token in scope at a meeting leaves
  as a token of the scope outside, whether a local named it or not.
- **Parts that differ.** The parts of a token's type that differ between
  the paths are opened by anti-unification. This holds for every token.
  The access and the `Effects` are not exceptions. Which order the paths
  are met in changes nothing.
- **Cycles.** A part that a step waits on, and whose value waits on that
  step, is opened.
- **Logs.** A token former may declare that an index is a **log**. A log
  grows only by a declared operation, with its unit and its associativity
  laws, as the `Effects` grows by `append` and an `ArrayList`'s items by
  `with_last`. At a meeting such an index is carried as
  `F(append(entry, t))`, with `t` found by taking the entry off the front
  of the index each path reaches, after reading the laws. A path whose
  index does not have the entry in front is LUS2001.
- **The trace.** The `did` a result asks with `Effects(append(did, done))`
  is found by the same taking off. Nothing is inferred across functions.

**Owner.** `syntax.md`, Blocks, a section "Where paths meet". `match`,
Tokens; `values.md`, `loop`, The carried type; and `library.md`, The
trace, keep only what each adds and point there.

**What the library declares.** The log of `Effects` (in `effects.lus`)
and of `ArrayList` (in `array_list.lus`): the operation and its two laws.

**Rows it replaces.**
- `a2 r34`, `r35`, `r36`, `r37`, `r38`, `r48`
- `a3 r41`, `r45`, `r46`
- `a5 r32`, `r51`, `r52`, `r53`
- the Open items of `scratchpad/foundation/README.md` on the `Effects`
  and on the join of a `match`

**What it asks of the compiler.** This is `s3 f5`:
- the body of a loop is walked once, with the parts as unknowns;
- the summary is decided by `meetings::differing`, in place of the
  rounds of 24g;
- the checkpoint of all elaboration state is no longer needed;
- `s3 f8`: the destination of a block passed explicitly, not by the
  identity of its type.

**Argument.**
- The architecture already treats a meeting and a loop exit as one
  mechanism (`meetings.rs`).
- The text states the procedure two and three times.
- The `Effects` is an exception by name. The same loss hits a program's
  own token that records a history: the `Tally` example of `values.md`
  is refused (`s3/probes/tally.lus`).
- Generalization modulo the unit and associativity of an operation is
  finitary, not unitary (Cerna and Kutsia 2020, cited in `foundation`),
  so a general search would have to choose. Taking the entry off the
  front is not that search. It is one left division, unique in the free
  monoid that a log is, and so deterministic.
- The rounds re-walk a body up to `1 + N·(V + 2)` times. A walk with
  unknowns and a fixpoint over the summary is the structure of Liquid
  Types and of Kildall's dataflow, and it keeps "wait in place of doing
  again".
- That a token leaves a block where a local named it is what the end of
  a block says. The other reading (LUS4001) refused
  `a2/p/block_token_leaves.lus`.

**Sure:** high on one rule and on tokens leaving. Medium on the log, the
one new form of declaration here. It asks that `foundation`'s "when a
second former needs it" is met, and it is: `ArrayList` and `Tally`.

### 1.11 A binder has a cell where its address is taken; a path is one thing

**The rule.**
- A binder of any kind has a cell where, in its scope, `.pointer` of it
  or of a field of it is taken, or it is indexed. The kinds are a
  statement's local, a parameter, a field a pattern binds, and a written
  variable. Nothing else gives it a cell: holding an `Array` does not.
- A path is a root and steps (`.f`, `[i]`, `.dereference`), each step
  through any number of `Pointer`s, as `memory.md` already says. Any
  path that types is read, written by `mutable path = e`, and gives
  `.pointer`.
- An index of a value that is in no place, `make()[i]`, binds the value
  to a local with a cell for its statement. `.pointer` of such a value
  stays LUS2038.

**Owner.** `memory.md`, Paths, and A local with an address.

**Rows it replaces.** `a4 r21`, `r23`.

**What it asks of the compiler.** This is `s2 f2` and `s3 f1`, which
agree:
- one `Place { root, steps }` read once, with a read, a write and an
  address consuming it;
- the decision "this binder has a cell" made once for every binder kind.

Each of these is a valid program refused today: `at.dereference.left`
(LUS9003), `h.items[i]`, `mutable a[1] = 5`, `.pointer` of a parameter,
`mutable w.pair.left = 5` (LUS2011 naming a step never written).

**Argument.**
- rustc's MIR place and C's lvalue.
- The text already defines one path. Only the code and the clause "a
  type that holds an `Array`" read it case by case.
- Rust and C give a local array no meaning of its own, and the backend
  places it.
- Rust accepts `make()[i]` through a temporary.

**Sure:** high on the path and on parameters. Medium on dropping the
`Array` clause. What would settle it: a program that can tell a value
from a cell other than by the code at a scope's end. No judgement found
one.

### 1.12 A type with no value, or one

**The rule.** `theory.md`, rule 5, states once when a constructor can be
built:
- A constructor with a field of a type no constructor of which can be
  built is **never built**. A type with no constructor has none that can
  be built.
- A path that holds a value of a type with no constructor that can be
  built, or such a value in a field, has ended.
- A type with exactly one constructor that can be built has that one
  value, for every value of it, in the program or erased.

**Owner.** `theory.md`, rule 5. `compilation.md`, Layout, reads it for
which constructors are laid out. `syntax.md`, `match`, reads it for where
a path ends.

**Rows it replaces.** `a2 r33` (`Exited` by name), `a4 r48`, `a7 r19`.

**What it asks of the compiler.** A property of 1.2. `Exited` needs
nothing of its own: "nothing in the compiler names `Exited`" (`s2 f1.6`)
stays true.

**Argument.**
- No value of such a type exists, so nothing tells its constructors
  apart.
- rustc treats a call returning an uninhabited type the same way.
- Agda and Rocq read a branch on an empty field as absurd, never as a
  test.
- `exit` keeps its type: an `external` that gives `Exited` promises not
  to return, which is what such a result means.
- The compiler takes reading A of rule 5 (values in the program only) and
  refuses `a7/p/rule_five.lus` `of_res` with LUS4003. Reading B is sound
  and general.

**Sure:** high on the path's end and the layout. Medium-high on reading
B.

### 1.13 "Of its thread, never stored" is a property a former declares

**The rule.** A declared former may state that its values are **of their
thread**. A type mentions such a former where the walk of 1.2 meets one,
not inside a function type, an argument the former's declaration does not
enter, or a type of class `ghost`. A type that mentions one is never:
- a field of a `type`;
- the state given to `spawn`;
- the content of an invariant;
- the kept part of a `Trade`.

That is LUS4025. `NoMask(S)` is that property as a goal, decided by the
walk.

**Owner.** `concurrency.md`, Masks.

**What the library declares.** `Mask`, `Opened`, and `Obligations`
(1.14). `Blocking` goes.

**Rows it replaces.** `concurrency.md`'s walk written again with its
named exceptions (`Give`, `Get`). And `s1 f5`, in part.

**What it asks of the compiler.** One property over the walk of `s1 f1`,
in place of a second mechanism.

**What leaves the language.** The frame mark of a local with an address
(`Frame`, `cell` and `end_cell`). None of them is public, and no program
reaches a mark (`a4 r24`). `memory.md` states "the cell of a local ends
once on each path, at the end of its scope". The mark, LUS4031 and the
flags of `Check` are how the checker proves it. They go to the kernel's
documentation, and the mark stays on the trusted list of
`language/README.md`. `s1 f5` asks to accept handing the mark to a
function that ends the cell. No program can write that while the mark is
not public, so it is a choice of the checker, not of the language.

**Argument.** One rule for one notion: a value that does not leave its
thread. `make_signal` returns an `Obligations`, so the property cannot be
"never returned" (Osvald et al.'s second-class values). It is "never
stored", which is what LUS4025 says today.

**Sure:** high.

### 1.14 The rule of waits

This rule is settled (`scratchpad/foundation/README.md`, Settled 6 to 9
and To do 2; Board files `f_1vupjy360c`, the logic, and `f_1gag4t2265`,
the model). The rewrite writes it into `language/`. The decisions that
remain are how it is stated, where it lives, and what it removes.

**The rule, as the language states it.**

1. **Obligations.** Each thread holds one token `Obligations(thread,
   owed)`. `owed` is the finite list of the signals the thread has to
   set. It is of its thread and never stored (1.13).
   - `spawn` alone splits it. The child gets `Obligations(child,
     .Prepend(end, given))` and gives back `Obligations(child, [end])`.
   - `make_signal(level)` adds a signal to `owed`. `set_signal` removes
     one.
   - A **signal** has a level. Levels are pairs of naturals in
     lexicographic order: well founded and infinite.
2. **A wait.** A thread waits on another agent only on a signal whose
   level is below every level it owes (`Below(level, owed)`, decided by
   the arithmetic). The waits are `lock`, `join`, a bell, a loop that
   spins.
3. **A turn that waits.** A call of a loop's name from the loop's own
   body either makes its measure go down, or it **waits**:
   - in the same atomic step as the read that decides to turn again, it
     observed that a signal is unset;
   - that signal is one of a finite set the loop names at its entry.

   The turn after a wait may have any measure below that of the call that
   entered the loop, in the one order of their cycle; where the loop is
   alone in its cycle, any measure. A call of an outer loop's name from an
   inner loop goes down. A loop whose every turn does one or the other ends
   under a fair scheduler.
4. **What may not end.** `unbounded` is the one mark of code that may not
   end. A thread enters an `unbounded` loop, or waits on the outside
   world with no deadline, only while it owes nothing:
   `Obligations(thread, .Nil)` at the entry and at each call of the
   loop's name. The outside world is a blocking read or write on a peer,
   `connect`, or `wait_until(never)`. `exit` may be called anywhere,
   owing anything.
5. **A server loop.** A loop with no measure is also accepted where each
   turn's `did` holds an event the library declares observable (a read,
   a write, a put), and the thread owes nothing at each call of its name.
   The measure is "the observable events left before an arbitrary N-th
   one" (Jacobs, ISoLA 2020).
   - `Spawned` and `Joined` are internal and do not count.
   - A non-blocking read that fails with `.WouldBlock` does not count.
     If it did, a loop that polls forever would pass as live. The user
     confirmed this.
   - So a loop that polls states a limit, a bound on its turns, and its
     measure is the turns left:

     ```
     tries: u64 = 0;
     loop poll {
         match read_now(stream, buffer) {
             .Read(n) { poll.break(.Got(n)) }
             .WouldBlock {
                 .Yes = tries < limit else { .No { poll.break(.TimedOut) } };
                 mutable tries = tries + 1;
                 poll()
             }
         }
     }
     ```

     The inferred measure `truncated_difference(natural(limit),
     natural(tries))` goes down at the call. A server loop may mix the
     two: a turn holds an observable event, or keeps the events and makes
     a limit go down, which a turn with an event may set again. The
     measure is then the pair (the events left before the N-th, the turns
     left), compared in lexicographic order. That this pair is sound is
     derived here from Jacobs's measure, and no source states it.

**What the checker then proves.** Assume a weakly fair scheduler, that
every store becomes visible (or `.Sequential` cells are used), and the
lemmas of the blocking externals. Then every wait outside `unbounded`
code returns. No deadlock and no livelock between proven waits can be
written. Every thread ends, calls `exit`, runs `unbounded` code while
owing nothing, waits on a peer while owing nothing, or does infinitely
many observable events in a server loop.

**Chapters it changes.**
- `language/README.md`, Safety only. The paragraph that says no liveness
  is proved, and that a wait asks `Blocking`, becomes the theorem above
  with its assumptions.
- The assumptions join the trusted list:
  - the fair scheduler;
  - the visibility of stores. This is an `external` of a module of the
    library, as `classical.lus` is. The lock over weak orders imports
    it, and a lock over `.Sequential` cells imports nothing;
  - LLVM keeping the re-reads of a spin loop;
  - `pthread_join` refining the acquire spin.
- `syntax.md`, Termination:
  - "Code ends unless a loop says `unbounded`" gains the turn that
    waits;
  - May not end states what `unbounded` asks.
- `values.md`, `loop`, How it ends:
  - the turn that waits is a third way a loop is accepted, beside the
    structural list and the inferred measure;
  - the server loop is a fourth;
  - the loop's list names the signals it may wait on, as an erased
    invariant whose type is the library's role "the signals a loop
    waits on".
- `concurrency.md`, a new section "Waits": `Obligations`, signals,
  levels, `Below`, and the rule of 2 and 3. It also gets `Obligations`
  in LUS4025 (1.13).
- `library.md`, `main`:
  - the token `main` holds is `Obligations(first, .Nil)` in place of the
    `Blocking` of the first thread;
  - at `}` it may be left owing anything, as `exit` may be called
    owing.
- `library.md`, The trace: the observable events, by declaration.

**Library (not `language/`).**
- Removed: `Blocking`, `May` and `Forever`.
- Added: `Signal`, `SignalState`, `make_signal`, `set_signal` and
  `Below`.
- `lock` becomes a fair lock by tickets. The compare and swap of today
  becomes `try_lock`, which asks nothing of levels.
- `spawn`, `join` and the bells take and give `Obligations`.

**What it asks of the compiler.**
- The turn that waits is a new `Measure` in `termination.rs` (`s1`, What
  the specification still asks).
- `Obligations` is the property of 1.13 over the walk of `s1 f1`.

**What is not proved, and what would settle it.**
- **Rule 3.** Rule (B) of the logic file, as first written (a waiting turn
  bounded by nothing, its signal counted as owed for the rest of the turn),
  is unsound: `rule_as_written_does_not_end` of `model/theories/waits/
  counterexample.v` gives a fair run that never ends. The rule above bounds
  the turn after a wait by the measure of the call that entered the loop,
  and `no_fair_infinite_run` of `waits/termination.v` proves it over a
  system of threads, signals and ranks, for any well-founded order of
  levels and ranks, any number of threads and any depth of nesting
  (session #964). The proof never uses "counts as owed", so it left the
  rule; it does use `Below` (rule 2). Not proved: that a program of the
  machine is a run of that system, and that every loop the checker accepts
  has such ranks (the compiler's claim, unit 44).
- **Weak memory.** Waits over release and acquire cells rest on the
  visibility `external`, which no source proves under a weak memory
  model. That is why it is an `external`.

**Sure:** high on the family and on the soundness of the settled rule in
its source form. Medium on rule 3 until the model proves it. The
`.WouldBlock` choice is in section 7.

### 1.15 A lambda's environment is a binder its callee declares

**The rule.** A callee may take an environment beside a function binder:
- a binder `Kept: tracked Type = _`;
- a value `kept: Kept = _`;
- a function binder whose type takes a `Kept`.

Where a call leaves `Kept` out, `Kept` is the tuple of the tokens of the
scope that the lambda's body uses, in the order it first uses them, and
`kept` is found by the search. The lambda reads them through that binder
and captures no token.

**Owner.** `syntax.md`, Functions, Lambdas. `concurrency.md`, The kept
part, goes and keeps one example.

**What the library declares.** Nothing beyond the binders. `make` of
`trade.lus`, `create` of `invariant.lus` and `spawn` take that shape.

**Rows it replaces.** `a5 r48`.

**Argument.**
- This is closure conversion with an explicit environment. Rust gives a
  closure an anonymous type that holds its captures (`FnOnce`).
- Two names have the rule today. `spawn` and any callback that runs once
  need it next.
- The compiler lets a body with `Kept` given see outer tokens
  (`a5/p/kept.lus:15`), so "captures no token" needs this binder to be
  stated anyway.

**Sure:** medium. Settle it by writing `spawn` with this shape.

### 1.16 The lowest level is a mark on a sort

**The rule.** `lowest tracked Type` is a sort whose values hold no type at
any depth (LUS2006). A declaration writes it where the content must stay
at the lowest level of the universes.

**Owner.** `theory.md`, Universes, with no former named.

**What the library declares.** `Invariant`'s `P` and the kept part of
`Trade` write the mark.

**Rows it replaces.** `a5 r47`, `a7 r23`.

**Argument.**
- The stratification is right: Iris avoids the paradox of an invariant
  that holds an invariant of itself by the later modality, and a level
  does it with no step index.
- Where the stratification is required should be declared on the
  declaration, not named in the universe rules.
- Marks on `Type` already select sorts: `free`, `linear`, `tracked`,
  `ghost`, `proposition`.

**Sure:** medium-high.

### 1.17 Every budget passed is LUS9002

**The rule.** `errors.md`, Limits, says once that every budget is finite,
is a setting of the run, and that passing one is LUS9002. No answer
depends on a budget. No chapter names LUS9002 again or lists the budgets.
LUS9003 is a fault of the compiler alone. A form the compiler does not
build yet is reported with a code of its own, LUS9004, "not built yet",
naming the section.

**Rows it replaces.**
- `a6 r19`, `r37`, `r43`, `r62`
- `a7 r26`, `r45`, `r46`
- `a3 r52`
- `s2 f6`

**Argument.**
- `proofs.md` makes the budget of facts LUS9003, against `errors.md`.
- The test of meetings counts LUS9003 as a fault. A code that means
  three things cannot be counted.

### 1.18 Recursion: a list, else an inferred measure, for every definition

The user decided two things:
- code that runs keeps recursion as it is today, with no new
  restriction and no bound on the stack;
- where nothing runs, recursion is the normal form of induction, and a
  top-level definition gets its measure inferred.

**The rule.** A definition that calls itself, alone or in a cycle of
forward declarations, is accepted by the first of these that holds.
- **A list.** Structural recursion, as `syntax.md`, Termination, states
  it today. A definition accepted so is kept as written and unfolds as
  it does today.
- **An inferred measure.** Only where no list goes down. The measure is
  one of the candidates of `values.md`, How it ends, or an order of them.
  In a cycle, each member has one, into one order, and every call of the
  cycle makes the callee's measure lower than the caller's.
  - The definition is then the definition with a fuel: a function of its
    parameters and a fuel, structural on the fuel. The definition itself
    calls it with `every_natural_is_accessible` of its measure.
  - The fuel is not part of the definition's type, so callers see the
    type as written.
  - It unfolds as a definition with a written fuel does: where its
    measure is closed, and not where the measure is open.
- **Else** LUS5005: what was tried, the counterexample of the best
  candidate, and the ways out (a written fuel; for a `loop` that runs,
  `unbounded`). LUS5001 stays only for a name of its own cycle used
  other than as a call.

This holds alike for a definition that runs and for an erased one, at
the top level and in a body. A `loop` is the case where the function is
called where it is written. The paragraph of `syntax.md`, Termination,
that lists the descents no list shows (`self(n / 2)`, "these pass a
fuel") goes. Its other two examples stay as examples of what still asks
a fuel:
- `merge(right, rest_of_left)`, which needs a sum of two lengths, no
  candidate;
- a call through a lambda given to another function, which is no call of
  the name.

**Owner.** `values.md`, How it ends, for every definition (a `loop`, a
function in a body, a definition of the top level). `syntax.md`,
Termination, keeps the structural lists and points there. The paragraph
of `values.md` that refuses an inferred measure at the top level, with
its reason, goes.

**How it unfolds as today.** This answers the reason the list first gave
for keeping the refusal.
- A measure is tried only where the lists fail. So every definition
  accepted today by a list is the same term, and unfolds the same way, in
  conversion.
- The body is not read twice and is not written as a join point ahead of
  time. The measure is chosen from the finished body: each call of the
  name, with the hypotheses in scope at it, as Lean's `GuessLex` reads a
  pre-definition.
- The finished body is then rewritten once. Each call of the name
  becomes a call of the fuel function with `fuel.below(p)`, and `p` is a
  hole of decided arithmetic under that call's hypotheses. This is how
  Lean turns a pre-definition into `WellFounded.fix`.
- A definition that runs compiles to the same code either way: the fuel
  is erased.

**What the kernel and the model owe.**
- **The kernel.** Nothing new. It checks the rewritten definition as it
  checks one with a written fuel: a structural recursion on an
  `Accessible`, with decided terms for each `below`. The open question of
  `foundation` on the ending of conversion is unchanged: no new rule of
  conversion is added.
- **The model.** Nothing. The model proves nothing of the ending of
  ordinary code, which is the checker's (`f_1gag4t2265`, point 5).
- **For the waits.** The waits' assumption A3, that the checker's
  terminating loops are charged in the model, now covers these
  definitions too. Each is a structural recursion on a fuel, as a
  written fuel is.

**Open.** A proof about such a definition at open arguments reasons as
about one with a written fuel: by induction on the measure, since the
definition does not unfold where the measure is open. Lean gives each
such definition an unfolding equation, `f.eq_1`, proved from
`WellFounded.fix_eq`. The same lemma could be stated by the checker and
checked by the kernel, with no trust. Whether the language should state
it is not decided here. The first proof of the library about a
definition with an inferred measure will show whether it is needed.

**What it asks of the compiler.**
- `termination.rs` tries the lists, and on failure `measure.rs` reads
  the recorded calls of the definition. Today it reads only those of a
  join point.
- The rewrite of the finished term, and in a cycle the order shared by
  its members, as Lean's `GuessLex` for mutual definitions.
- `s2`, What should stay, called the top-level refusal a body read once.
  The rewrite keeps the body read once.

**Rows it replaces.**
- `a2 r49`, `a3 r47`, `a3 r49` (`name#fuel` of a cycle now describes
  something)
- the row of 2.1 that kept the refusal
- `values.md`'s paragraph on the top level

**Argument.**
- One rule for every definition, where today the same recursion is
  accepted in a body and refused at the top level
  (`a3/p/rule_top_level_measure.lus`, re-run: LUS5001).
- Lean infers measures for top-level definitions, mutual ones included.
  Agda and Idris accept more by size change.
- The fuel is erased and the kernel checks it, so the change is sound
  and costs nothing at run time.
- The user's decision covered erased code. Extending it to code that
  runs narrows nothing, which the user asked for, and keeps one rule in
  place of two.

**Sure:** high for a single definition. Medium for cycles, whose shared
order is the part Lean found hardest. If it proves costly, cycles keep
their lists alone, and each member that needs a measure is written with
a fuel.


### 1.19 The spellings of the attributes these mechanisms add

Settled with #949, which lists every attribute and where it stands in
`syntax.md`, Attributes. LUS1014 refuses any other name.

| Attribute | Where it stands | Mechanism |
|---|---|---|
| `#[role(name)]` | a declaration under `std` | 1.1 |
| `#[instance]` | a definition whose value is an instance | 1.6 |
| `#[unfold_closed]` | a definition | 1.7 |
| `#[polarity(T = p, ...)]`, `p` one of `strict`, `positive`, `negative`, `unused` | an `external` that gives a sort. A binder not named is mixed. | 1.2 |
| `#[property(objective, of_thread, one_value, plain)]` | an `external` that gives a sort. It lists what holds of the former. | 1.2, 1.12, 1.13 |
| `#[reaches(binder)]` | an `external` that gives a sort: the level its `depth` reaches | 1.2 |
| `#[log(index, operation, grows, unit = lemma, associative = lemma)]`, `grows` one of `front`, `back` | a token former, e.g. `#[log(done, append, front, unit = append_with_empty_left_is_itself, associative = append_is_associative)]` on `Effects`, and `back` with `with_last` on an `ArrayList`. Each lemma is checked by its type where it is declared. | 1.10 |

`Splits` has no word of its own: it holds where the former has a
`Fractional` instance (1.3).

---

## 2. Disagreements between judgements, and rules that contradict or read two ways

### 2.1 Where two judgements disagree

| Need | The judgements | Decision | Why |
|---|---|---|---|
| Invert `contents` | `a1 r12`: from the definition's shape. `a6 r61`: a declared law. | Shape (1.5). | No declaration and no trust, and it serves a program's own functions. A law stays for what has no body: the views. |
| Which facts the search reads | `a2 r46`: a declared "persistent" property. `a5 r18`: the declaration's shape. | Shape (1.4). | `ghost` is already "used any number of times". A `ghost Natural` is no declared former, which answers `a2`'s worry. |
| Tokens with a part | `a4 r34`: `Splits` plus a `part` binder. `a5 r28`: declare a former fractional. `s3 f3`: a trait with instances. | Trait and instances (1.3). | It is the mechanism the language has (`Allocator.split`), it names the function each move writes, and it fixes `s3/probes/alloc_split.lus`. |
| Who fills the table of instances | `s2 f1`: `std` alone. `a5 r42`: any module. | Any module, under the orphan rule. Operators only where the operation is erased or an instruction (1.6). | Finding an instance hides nothing. A `+` that calls a function would. |
| An inferred measure for a top-level definition | `a2 r49` and `a3 r47`: widen. `s2`, What should stay: keep. | Widen, for every definition that runs or not, at the top level and in a cycle (1.18). The user decided it for erased code, and asked that recursion in code that runs is not narrowed. | The reason to keep the refusal was that a top-level definition would be written as a join point whether it needs one or not, which changes how a structural one unfolds. The measure is tried only where the lists fail, and the finished body is rewritten once, as Lean does with a pre-definition. So a structural definition is the same term and unfolds as today, and the body is read once. **Sure:** high for one definition, medium for cycles. |
| The frame mark | `a4 r24`: how, not what. `s1 f5`: a second-class property, and accept handing the mark on. | `a4` for the text, and 1.13 for "never stored". | `Frame`, `cell` and `end_cell` are not public. No program reaches a mark, so no program can hand one on. |
| Where "Where paths meet" lives | `a2 r35`: `values.md`. `a5 r32`: `syntax.md` and `values.md`. | `syntax.md`, Blocks (1.10). | A block's end is the meeting of one path, and every other meeting builds on it. |
| A keyed literal, against a keyed `constant` stuck at a copy | `values.md` checks the literal over every key value, and LUS2029 at a copy (`a3 r56`). | Two rules for two things. A proof a keyed term owes (a literal fits, an operation's `Owes`) is a hole decided at the definition, with the key a variable, by cases where its type is finite (1.9). A `constant` stuck at a copy is LUS2029 at that copy. | "What is finished does not change": a library checked alone must not fail in a user's program, as Rust checks generics at the definition. But whether a computation reaches an external with no equation for some value of a `u64` key cannot be decided at the definition, so that one stays per copy, as in Zig's `comptime`. |
| The kind of `function (x) { }` where an erased function type is expected | `syntax.md`: "states that it runs". `theory.md`: the kind of the expected type. | `theory.md`. "States that it runs" holds only where nothing is expected (`a2 r17`). | The general rule takes the expected type. |

### 2.2 Rules that contradict each other, or read two ways

Sure is high unless the row says otherwise.

| Rules | The reading that stands | Why |
|---|---|---|
| `syntax.md`, Blocks: a binding written `ghost` "whose value may not end still runs". Against Blocks ("Written `ghost` … nothing runs") and Termination (LUS5003). | A binding written `ghost` is erased. What may not end in it is LUS5003. A binding not written `ghost` runs, whatever the class of its type (`a2 r45`). `theory.md`'s copy goes (`a7 r13`). | Erased code that never ends proves anything. Dafny and F*'s `GTot` ask ghost code to end. The compiler already says LUS5003. |
| `syntax.md`, `match`, Tokens: "a token left unused at the end of a block is LUS4001". Against Blocks: the token leaves. | It leaves (1.10). | `a2 r36`, `r48`. |
| `memory.md`: `mutable x = e` rebinds "whatever" its type is. Against `syntax.md`, Writes: the type of the local (LUS2001). | `syntax.md` (`a4 r27`). | A type that changes at a write would have to meet at every join. A changing index is written with a local at a some-type (`a4/r/rebind_some.lus`). Lean, Rust, Dafny and F* keep the type. |
| `values.md`, Literals: where nothing runs, an untyped literal is a `Natural`. Against Operators: two literals in a comparison are LUS2002. | `Natural` where nothing runs. LUS2002 stays where code runs (`a3 r33`). | No width is chosen where nothing runs. **Sure:** high on the contradiction, medium on the fix. |
| `values.md`, LUS5006: a `match` holding a call of a loop inside an expression. Against `syntax.md`: such a `match` is bound in front, in the order the statement runs. | `syntax.md`. LUS5006 goes, and `values.md` points to the binding in front (`a3 r43`). | The order is already fixed. The code refuses a program that has one meaning. |
| `memory.md`: an array's count is a closed term (LUS6002). Against `compilation.md`: a layout once the keys are known. | `compilation.md`: a key count is accepted (`a4 r43`). | A key is known when the program is built, as Rust's const generics are. The compiler refuses `a4/r/array_key.lus`, and with the wrong code. |
| `memory.md`: "a vector never crosses to C". Against `compilation.md`: 8 or 16 bytes cross as the target's vector. | `compilation.md` (`a4 r53`). | It names the C types per target. |
| `memory.md`: "two addresses of two allocations are never equal". Against the library: a cell of no size is at any address. | Two cells with a size, of two allocations, are at two addresses (`a4 r14`). | Rust says the same of zero-sized types, and LLVM gives a 0-byte `alloca` any address. |
| `memory.md`: an address is made "only" by `.pointer`, field and index steps, and `slice`. Against the next paragraph, which lists more. | No `+`. An address is made by the forms listed, in one list (`a4 r13`). | |
| `memory.md`: "a call never names an access". Against `syntax.md`: an implicit binder may be given by name. | "A call need not name an access" (`a4 r17`). | `tests/memory/reads.lus` names it. |
| `memory.md`, Records: which `match` makes a value a record. | A `match` on `v` itself: in the branch `.C`, `v` is `.C(…)` in the whole context, so `v.f` names a field of `.C` (`a4 r29`). | `syntax.md`, Refinement. The paragraph's "taken apart by a binding or a `match`" then covers it with no exception. **Sure:** medium. |
| `memory.md`, A variant in a cell: `p.f` at the constructor of a `match` "on a value of the cell's type". | A `match` on `p`, or on the value the access at `p` states (`a4 r41`). | As written, an unrelated value picks the constructor. **Sure:** medium. |
| `theory.md`, a tracked function: its result's `free` fields are held at `ghost`. Against "a field in the program counts 1 whatever its class". | Held at `ghost` in a tracked function. The general sentence speaks of functions that run (`a7 r12`). | Nothing in a tracked function runs, so its result has no runtime value to count. The compiler's LUS4001 (`a7/p/kinds2.lus`) is a defect. **Sure:** medium-high. |
| `theory.md`, rule 5: "constructors never built", values in the program only, or every value. | Every value (1.12). | |
| `compilation.md`, LUS6002 "behind a `Pointer` too". Against `Pointer(Text)` being `char *`. | `Pointer(T)` is one word whatever `T` is. Only a read, a write or a call that needs `size(T)` lays `T` out (`a7 r31`). | |
| `proofs.md`, the facts budget is LUS9003. Against `errors.md`: LUS9002. | LUS9002 (1.17). | |
| `proofs.md`: "no size" means size 0 and also size unknown. | "No size", `NoSize`, means a layout of no byte. A type whose layout is not known "has no layout" (LUS6002), and that wording is used everywhere (`a6 r77`). | |
| `syntax.md`, Application: a bare name at a counted callee fills the binder of its name, and at an erased callee it is positional. | The user's principle: entries are always in the order of the declaration, and a name never moves an entry. At a counted callee each written binder is given under its name, `name = e` or the bare `name` of a variable of that name; at an erased callee an entry is read by its place and may be named in its place. An implicit binder is left out or named at its place. An entry before one declared earlier is LUS2058 (fix: the order). An entry with no name at a counted callee is LUS2059, whose fix writes the name of the binder its place fills, but where the entry is the bare name of another binder, which has no fix. Patterns follow their constructor: `.Some(value = x)`, `.Prepend(head, tail)`. A lambda's list names its binders as it likes, in order. | One reading, by place, everywhere, so neither silent swap can be written: `join(b, a)` in a law keeps the meaning it was written with, and at a callee that runs a bare name that is not the binder of its place is refused. The library already writes this way (`.Some(value = x)` 38 times at `Option`, a type that runs; `.Prepend(head, tail)` at `List`, erased), so its about 200 calls keep their meaning with no label. A module's fields stay named in any order: a module is no callee. **Sure:** high; the principle is the user's (the earlier "by name at every callee" and "refuse a name in another's place" are both withdrawn). |
| `syntax.md`, Tuple types: `(name)`, one entry, binds a field of that name. Against Application's positional fallback. | A one-entry `(name)` names a field, or is LUS2011 (`a2 r64`). | The fallback serves calls of several entries. With one entry it turns a typo into a wrong binding. Rust refuses a struct pattern's unknown field. |
| `syntax.md`: `function (binders) { body }` and `function (patterns) { body }` are the same text with no binder. | With no expected type and no `->`, `function () { body }` is a function with no value (`a2 r16`). | The compiler reads it as a lambda and reports LUS2002. |
| May an empty block give a tuple whose fields are all found? `examples/table.lus:33` ends a loop with `.No { }` where `(items = _, filled = _, access = _)` is expected and gets LUS2001; `write_memory` of `library/stream.lus` ends a loop the same way. | Yes. `syntax.md`, Blocks, already states it: "a block with no value where a `T` is expected is the value of `T` with every entry left out … each field found as a binder left out is". `name.break()` is the same: it leaves with a block of no value, so where the loop gives a tuple it gives that tuple with every field found. Tuple types' "a body that ends with no value leaves every field out" is a copy, and Blocks keeps it. | The rule exists; the LUS2001 is a defect of the compiler, and not one of empty blocks. Probes in `decisions/p/`: `empty_tuple.lus` is accepted, an empty block giving a tuple of facts directly, in a branch and as a loop's exit. `table_powers.lus`, the loop of `table.lus`, gets LUS2001 at `.No { }`. `table_break.lus` gets the same LUS2001 with `fill.break()`. `table_named.lus`, with the fields named, passes that point and stops at the next defect, `mutable cells[i]` not built (`s3 f1`). So what fails is finding the fields at a loop's exit where one is a token whose index is an invariant of the loop. That is phase 24g's carried type (1.10). |
| `syntax.md`, Application, Defaults: `e` elaborated at the declaration, and checked at each call. | Checked once, at the declaration, against the binder's type under the binders before it. LUS2001 there (`a1 r35`). | Lean, Swift and Kotlin check a default at its signature, so the error is said once, where it is written. The compiler already does this. **Sure:** medium. |
| `syntax.md`, Application: "a name the binders of a lambda give twice" is LUS2009. | Remove it. A variable bound twice by one pattern is LUS1007, and a label given twice is LUS2055 (`a1 r37`). | The compiler accepts `function (x, x)` today, which is a defect under LUS1007. |
| `syntax.md`: a some-type is a tuple type whose last field is `self`. | A some-type is written only as a former with its parameters left out (`a1 r38`). | No field can be named `self`. |
| `syntax.md`, Grammar: "A number is decimal digits". | Points to `values.md`, Literals (`a1 r39`). | Floats are accepted. |
| `syntax.md`, Grammar: "No postfix follows `}`", with an example. | Keep the rule. The example `compose(f, g)(x)` is allowed (`a1 r40`). | `pick(id)(x)` is accepted. |
| `syntax.md`, Attributes: "elsewhere … LUS1015", and "no effect". | Each attribute lists where it may stand. Every other place is LUS1015 (`a1 r41`). | Rust refuses `#[inline]` on a struct (E0518). **Sure:** medium. |
| `syntax.md`: `exit` "is not declared to `Empty`". | Drop the sentence. A result `Empty` of a function that runs says it never returns, which is sound, as Rust's `-> !` (`a1 r42`). | |
| `values.md`: "the negation of `x` is `0 - x`". | For a number. A float's negation is `negation(x)` of `floats.lus` (`a3 r14`). | IEEE 754: `0.0 - 0.0` is `+0.0`, and the negation of `+0.0` is `-0.0`. |
| `values.md`: `pair.0.1` is a path. | Drop the example. Keep "a number right after `.` is never a fraction" (`a3 r23`). | No field is named by a number. |
| `values.md`: `name#fuel` of a cycle, where no cycle had an inferred measure. | Cycles now have one (1.18). The name of the fuel function goes to `measure.rs`, as how (`a3 r49`). | |
| `tokens.md`: a request that mentions an unknown that is no open argument waits for the end of its statement, then LUS2002. Or the search there fixes it from the one candidate that answers. | The search fixes it where exactly one token as it stands answers (`a5 r23`). | It stays unique, so it is no guess. The compiler already does this. **Sure:** medium. |
| `tokens.md`: two read requests of overlapping cells of an array, each with an open part. | Accepted. Open parts split first, then each half is cut once (`a5 r38`). | Fractions make it sound. **Sure:** low-medium. Settle it at 24d with the step relations of `s3 f2`. |
| `concurrency.md`: "a fact of a thread that an `external` adds must be" monotone. | It is an assumption of the library, proved in `model/` beside its `external`, and it goes to the trusted list. The checker checks nothing (`a5 r49`). | Nothing can check the monotonicity of an external. |
| `proofs.md`: an equation of two erased arrays at `List(Content(T))` "proves nothing at `Array(T, n)`". | Keep it as a rule. The chain of decided equality proves a goal at the type it is stated at. An equation at `List(Content(T))` gives one at `Array(T, n)` through `equal_contents_give_equal_arrays` of `memory.md`, not by itself (`a6 r64`). | The equation can be written: the rewritten `memory.md` states `same: Equal(a, b, T = List(Content(T)))` with `a, b: ghost Array(T, n)` (#952). So the condition the first version of this row named is met. **Sure:** high. |
| `library.md`, The stack: a call of `alloca` of `memory.lus`, which is not declared. | Declare `alloca` in `memory.lus` (`a5 r55`). | |
| `library/memory.lus`, `text_frozen`: `Frozen(text_address(bytes), text_of(bytes))` for every `constant List(u8)`, with `Text` being bytes ending in a zero byte. For a list with no zero byte this states more than holds (session #961, through #494). | `bytes` are the bytes the program wrote, with no zero. `text_of(bytes)` is the string of those bytes, and the lowering of `text_address(bytes)` lays them followed by one zero byte. The checker stops appending the zero (`literals.rs`, `string`). `values.md`, Strings, says so once. | The statement then holds for every list, embedded zero bytes included, and `model/` proves it with no premise. A premise "the bytes hold a zero" would be a hole on every literal to state what the lowering can make true by construction, and the zero would stay in two places, the checker and the lowering. **Sure:** high. |

---

### 2.3 Settled in the last pass

The chapter sessions met these while they rewrote `language/`. Each is in the
text now.

| Point | Decision | Why |
|---|---|---|
| `syntax.md`: "a `type` that nothing binds writes no label" | A label on it names it in its own body only, as on any `type`. Two such types written alike are one type, whatever their labels. No refusal, no code. | A label is a name beside the structure ("equal by its shape is the same object"). |
| `syntax.md`: the list "There is no `?`, `return`, …" | Removed. | It said "no instance search" where 1.6 adds a lookup, and a list of what a language lacks reads as ideas set aside (`CLAUDE.md`). The README already says what runs is what is read. |
| A lambda binder that is a refutable pattern | LUS2014, the code of a pattern a value may not fit. | One code for one failure. |
| With no `Equal` or `Empty` role in the run, a branch states no hypothesis | Kept. | LUS1004 stands where a form the program writes needs a role; a hypothesis the checker would state is no such form. |
| LUS1013 for every `public` name bare in every file | Kept: the prelude's and `fixed_integers`'s names alike. | Both are bare in every file, so a root of such a name breaks the library the same way. |
| The orientation of a log | `#[log]` says `front` or `back`. A log growing at the front is carried as `F(operation(entry, t))`, one growing at the back as `F(operation(t, entry))`, and `t` is taken off the other end. | `Effects` grows at the front and an `ArrayList` at the back (`with_last`). The taking off stays one left or right division in a free monoid, so it stays deterministic. |
| LUS2013 in the opening of `match`; `Quotient` named in the rule of its `match` | Kept. | `Quotient` is a role, and a name of the library stands for its role (README). |
| `values.md`: "Jacobs, ISoLA 2020" | Title: *Modular Verification of Liveness Properties of the I/O Behavior of Imperative Programs*. | The reference had no title. |
| LUS2016 has two causes | One rule, "where an operator stands": an operator runs only where it is erased, an instruction, and bound in front of a statement. Both causes are that rule failing. | One code, one rule. |
| "A product of two variables is one atom" dropped from `values.md` | Right: `proofs.md`, Terms, states it. | Its owner. |
| The `fill` example of `values.md` | Kept, with the line that names `Pointer`, `Access` and `Content` from `std.memory`, since a `lus` block is a whole file. | |
| `memory.md` kept "a vector literal is `splat` then `insert`" | Removed (`a3 r50`). What stays is what is observable: a literal of closed items is a value form, and `lane` of a literal is its item. | How, not what. |
| The roles have no names | A role has the name of the definition that plays it, and `#[role(name)]` writes that name. `library.md` lists every role the chapters use: bytes, invariants, waits, `Observable`. | So `Opened`, `.Atomic`, `create`, `to_bytes` in `concurrency.md` and `proofs.md` name roles, not definitions. |
| How the library marks an event observable | A role `Observable`: a definition of `effects.lus` from an event to a proposition. A turn makes progress where its `did` holds an event `Observable` holds of, a decided hole. | No new form: a role and a hole. |
| The five facts are hypotheses of every hole, so two whole accesses at one address contradict | Kept. | Such a state cannot be reached, so a hole in it may be decided by anything. The filter of `a5 r33` is a bound of cost of the compiler. |
| "Holds no more than its type" | Kept as written (1.3). | |
| `Valid` names `to_bytes`, `from_bytes`, … | They are roles, listed in `library.md`. | |
| Which chapter owns "unfold on demand" | `theory.md`, Conversion and equality (`#[unfold_closed]`). `proofs.md` points there. | Conversion is what it changes. |
| A declared data type holds no judgment, so `u64` would need `Splits` and `Objective` declared | A former of class `free` or `linear` gives data: `Objective` and `Splits` hold of it through the arguments the walk enters. | Data holds no token and no fact of a thread. |
| `Lexicographic` is a `ghost type` where 1.9 said `proposition type` | `proofs.md` says "a `type` whose constructors each hold only goal forms", which takes both. | |
| LUS4008 dropped from Contents for the code of the failing procedure | Kept. | The failing side is a goal of a procedure, and its code says which. |
| LUS6014 once every function value follows the C convention | Removed. A declared function used as a value is the lambda that calls it (`values.md`, A name standing unapplied): a C symbol crosses as a C function pointer, an instruction as the function that holds it. | It refused `qsort(compare = strcmp)` for nothing. |
| A niche left by two separate runs of values | The least range that may wrap and holds them all leaves out the longest run left out, the lowest of equals. | Deterministic, as a size must be. |
| "Two values of one number system convert" covers `Part` and `Rational` | Kept. The role names the lemmas of each system's laws, which the kernel checks as any lemma, so a conversion by linear forms states nothing the library has not proved. | Equations that hold as proved lemmas may join conversion without inconsistency, and normalizing a linear form ends. |
| "Fact" | One meaning, 1.4. | |
| Two lambdas of one source lambda are one value; how a `constant` stands in code | In `compilation.md`, Instances and Values, from the text at `935fde6`. | Section 5. |
| The empty `type` header `.No { }` in `table.lus` | 2.2: the rule stands; the LUS2001 is a defect of the compiler. | |
| Section 5 rows bound for `compiler/` | In the module docs of the compiler. | |
| `.break` after what is not a loop | LUS2011, a field that does not exist. | `break` is the only field of a loop's name, and LUS2011 is the code of a missing field. |
| A fixed part "leaves `p - q`", and a `Part` has no `-` | It leaves the part `r` with `r + q == p`, the one part that sums so, which the split of the former's `Fractional` instance takes as `p` written `r + q`. | `Part` is the positive rationals, so `r` exists where `q < p` and is unique. |
| Two `#[instance]` of one trait at one former | LUS1007. | By coherence both stand in one module, and they define one slot of the table, as two definitions of one name in one file do. |
| A wrong memory order | LUS3001. The admitting proposition computes to `Empty` at that key, a goal of decided arithmetic; the error says the call and its order asked it. | `Empty` is a goal of decided arithmetic, whose failure is LUS3001; the link to decided equality was wrong. |
| The `fill` example imported `Content` from `std.memory` | It imports `Pointer` and `Access` only. | `Content` is a role of the prelude, bare in every file. |
| The mend below part 1 at a `tracked` field held by another token | LUS4019, with a note naming the field and the token the shell names. | Only the second mend takes such a token, and it asks part 1. |
| The head of a request (#965) | What its type reduces to at its head: a declared former, a `type`'s former, a type variable, or a projection that does not reduce (`A.Owned` of a key); compared by conversion. A `match` that waits has no head, and the program names the token. | The library's `inner: P` and `A.Owned` rest on it; a waiting `match` gives no former to look up, and guessing would break "the search never guesses". |
| An argument open in part (#965) | Found by unifying the request with the candidate argument by argument, in order. | Unification already solves an open part of a term; the order makes an argument whose type names an earlier one come after it. |
| A lambda whose type names an unknown its statement's tokens fix (#965) | It waits for it, as any step waits on an unknown. | "Wait in place of doing again", and the search fixes such unknowns at the end of the statement. |
| `rep(pack(x))` at an open `T` (#965) | `rep(x)` at every `T`: `layout(Unaligned(T))` is `.Unaligned(layout(T))` at every `T`. | The head computes whatever `T` is. |
| Reading a term met twice (#965: `power_of_two(K + x)` costs `2^K`) | No rule of the language: no answer depends on it, so it is the cost of the reader, which the principle "the cost follows what is written" binds, a defect of `reading.rs` for the unit of decided arithmetic. | A cost is stated at the top of its module, not in `language/`. |
| LUS2053 and the goals a hole decides (#965) | The warning stands only where no stage of What is left out answers the binder from its type: `full: Full(content) = _` does not warn. | The list named the stages one by one and missed the decided goals; the general form cannot miss one. |
| A path on an action, `give().made` (#965) | It takes that field, and the other `tracked` and erased fields come into scope with no name, as from a pattern that leaves them out. | The same rule as a call used as a statement. |
| `Self` under a `positive` argument (#964) | Refused (LUS5004); `Self` stands under `strict` and `unused` only, and `positive` is read as before by the other properties of the walk. | README, what comes first: what the theory allows is what is proved, and `model/` reads no type that holds itself through such an argument (`trade_reading_not_chain`). No library type needs it. #964 knows no reason it is false, and names what would lift it: a fixpoint code read by `bi_least_fixpoint`, which needs only monotonicity (`trade_reading_mono_inner`). |

## 3. Removals and widenings

Each change below has a sound program it accepts, or the program it
refuses and why. Programs are in `scratchpad/foundation/audit/`.

### 3.1 Widenings

| Change | A program it accepts | Argument | Sure |
|---|---|---|---|
| Casts along any function (1.5) | `stuck_top = ghost function (G: function (n: Natural) -> Type, n: Natural, m: Natural, same: n == m, b: G(n)) -> G(m) { b }` (`a6/p/rules_probe.lus`, re-run: LUS2001 today) | Congruence holds for every function, and the cast uses no injectivity. Lean's `▸`. | high |
| Any contradiction decides any hole (1.9) | `meets = function (m: Map, t: Tree, h: Not(Equal(t, t))) -> count(m) <= 3 { _ }` (`a6/p/rules_probe.lus`) | Ex falso. The kernel checks the term. | high |
| Proof by cases for an equality (1.9) | `cycle = function (c: Color) -> Equal(next(next(next(c))), c) { _ }` (`a6/p/rules_probe.lus`) | The hole writes the `match` that `cycle_by_hand` writes, and the kernel checks it. | high |
| A goal that is a disjunction (1.9) | `a6/p/lex_disjunction.lus` (re-run: LUS3001 today) | Lean's `omega`. The term matches on a decision of a decidable order. | high for `Lexicographic`, medium for `Or` |
| Equalities shared between the procedures (1.5) | `Equal(.Some(a), .Some(b + 1))` gives `b < a` (`a6/p/last.lus` `ctor_fact`) | Nelson–Oppen, which the chapter cites. | medium-high |
| One comparison of fixed arguments (1.5) | `Count(xs)` answers `Count(ys)` with `xs == ys` in scope | `Equal` is equality. | high |
| A fixed part split by inequality | `1/3` of a held `p` with `p >= 1/2` known (`a5 r24`) | Decided arithmetic over parts. The three forms of the text are syntactic cases of `q <= p`. | high |
| A type with one value is left out (1.9) | A binder of `One = type { Only }` left out | The compiler already does it (`a7/p/one_value_left_out.lus`). | high |
| A hole of a record of goals (1.9) | `(low: a <= b, high: b <= a) = _` | The compiler already does it, and no chapter says so (`a6/p/record_goal.lus`). | high |
| An index of a value in no place (1.11) | `make()[0]` | It binds a cell for the statement, as `a = make(); a[0]` does. Rust takes it through a temporary. | medium |
| `[e; n]` where a vector is expected is `splat(e)` | `zero: Vector(u32, 4) = [0; 4]` | The same value as `[0, 0, 0, 0]`. `Simd::from_array([x; 4])`. | medium |
| An array count that is a key | `Array(u8, n)` with `n: constant Natural` (`a4/r/array_key.lus`) | 2.2. | high |
| A write at an index over a full `free` cell | `write_at` over a full `free` cell (`a4/p/write_at_forget.lus:4`) | Forgetting, stated once: "where a cell is asked empty, by its access at `.Uninitialized` or by `content_at(cells, i) == .Uninitialized`, a `free` content is forgotten first" (`a4 r19`). | high |
| A private constructor built inside its module | The search building `.(key = key)` in its own module (`a5/p/private_inside.lus`) | Rust and OCaml put privacy at the module boundary. | high |
| `std.bytes` and `std.memory` need no import for what a program never names | Viewing a cell as bytes with no `import std.bytes` (`a5 r35`) | The modules that declare roles are in every run (1.1). | high |
| A program's instance of a trait at its own type is found (1.6) | `minimum(a, b)` at a program's fixed-point type, with its `#[instance]` beside the type | Coherent by the orphan rule. No call is hidden. | medium |
| A program's own token with a part splits (1.3) | A `Lease(at, part)` with a `Fractional` instance | Iris `Fractional`. | high |
| A lambda's environment for any callee of that shape (1.15) | `spawn` taking `Kept` | Closure conversion. | medium |
| Tokens leave a block when named (1.10) | `inner: u64 = { kept = p; 1 }` (`a2/p/block_token_leaves.lus`) | 2.2. | high |
| Tuples take niches (`a7 r30`) | `Option((value: u8, below: value < 200))` in 1 byte, as the named form | Rust lays out `Option<(NonZeroU8, u8)>` in 2 bytes. A niche changes the `Option` around the tuple, not the tuple's C struct. | medium |
| A niche from any bound of a field against a closed number | `f != 0`, `f == c`, two bounds, a bound through a definition the arithmetic reads (`a7 r29`) | Rust's `NonZero`. The bounds are the ghost fields of the constructor read as comparisons of the field with a closed number, so the niche is deterministic, as a size must be. | medium |
| Function values cross to C (`a7 r42`) | `qsort` with a comparator, `pthread_create`, `atexit` | Every function used as a value follows the target's C convention, so a function value whose runtime binders and result have C types is a C function pointer. The C side is trusted at its `external` already. Rust's `extern "C" fn`. No mark is needed, since every function value is a code address with no capture. | medium; settle it by the cost of the C convention on function values that are only called from Luminus |
| `match` on a ghost value of a type with one buildable constructor (1.12) | `a7/p/rule_five.lus` `of_res` | 2.2. | medium-high |
| An inferred measure for every recursive definition (1.18) | `top_halves` of `a3/p/rule_top_level_measure.lus` (re-run: LUS5001 today), and an erased lemma recursing by a half | The fuel is erased and the kernel checks it as a written fuel. Lean's `GuessLex`. | high alone, medium in a cycle |
| Integer literals in hexadecimal (section 6) | `0x4000_1000` | The same values. C, Rust, Zig and Lean. | high |

### 3.2 Removals of rules, and refusals that stay or are added

| Change | Program | Argument | Sure |
|---|---|---|---|
| A declared former is positive in no argument unless it says so (1.2) | `a1/p/r/positivity_declared.lus` is refused. Re-run: today it proves `Empty` from no hypothesis. | A consistent axiom must not become inconsistent through a `type`. | high |
| The clause "a declared value of type `Empty` is LUS2031" goes | `external stop: Empty;` is accepted, as every other false axiom is | A declaration is an assumption. Lean's `axiom x : False`. Refusing one false axiom among all of them buys nothing (`a1 r13`). | high |
| The top-level clauses of LUS2031 merge into one | — | "No top-level name holds a value of class `linear` or `tracked`, defined or declared" (`a1 r14`). | high |
| A `match` on a declared type: LUS2013 goes | — | The rule of `match` already refuses a type with no constructors (`a1 r17`). | high |
| `_` on a scrutinee, and a `linear` field left out of a pattern | still refused, as LUS4001 | Both are the rule of a value used once with nowhere to go (`a2 r40`, `r41`). | high |
| LUS4026, the table of memory orders, goes | `load(order = .Release)` is still refused, as a failed hole | Each instruction takes `order: constant MemoryOrder, admitted: LoadOrder(order) = _`, a proposition of `atomic.lus` that computes on the key (`a5 r50`, `s1 f2`). Rust checks this at run time, by a panic. | high |
| LUS5006 goes | 2.2 | | high on the contradiction, medium on dropping the code |
| A root named as a `public` name of the prelude is LUS1013 | `--root Natural=…` is refused | Today such a root breaks `tests/std/fixed_integers.lus` (`a2 r54`). A root can have any other name. | high |
| A binding written `ghost` that may not end is LUS5003 | `ghost never: Empty = loop … unbounded {…}` is refused | 2.2. Erased code that never ends proves anything. | high |
| "A tuple with several holders states each equals the first" goes | Such a tuple names its first holder, and a program that wants the equation declares the type | Machinery for a rare shape, and not built (`a2 r63`). | low |
| The search keeps "never guesses" (LUS4020) | — | Kept as is. | high |
| The rule of waits (1.14) | A spin on a lock or a `join` needs no `unbounded`. A wait at a level not below what the thread owes is refused. | Settled. | see 1.14 |

---

## 4. Each duplicate's owner

The owner keeps the rule. Every other place points to it, or says nothing
where the link adds nothing. Rows are grouped by owner.

**`theory.md`**
- Classes and rule 2: the class of every type. It gains the tag clause,
  the recursive case and `Nest(T)` of `syntax.md`. `syntax.md`'s "The
  class of a `type`", "The class of a function type", Declared types,
  and `tokens.md`, Copyable data, point here (`a7 r15`, `a2 r19`,
  `a5 r13`, `r40`, `a1 r24`).
- Three kinds of function:
  - a declared function has the kind its type gives;
  - a function whose result is a type is an erased type former;
  - a tracked function ends;
  - a tracked function is called from one that runs or is tracked.

  Rows: `a1 r21`, `a2 r18`, `r20`, `r27`.
- LUS4002, erased or tracked function as a value where code runs. It adds
  "tracked" (`a1 r22`, `a7 r14`).
- Rule 6 and LUS4021: a call that is no term never stands in a type, a
  `ghost` binding, an erased function, or at the top level. It also
  covers a binder through which a call is a term: a key, or a binder its
  function's type calls through (`a1 r26`, `a2 r21`, `r44`, `a3 r54`,
  `a5 r16`, `r44`). Its second "a call of a tracked function is no term"
  goes (`a7 r21`).
- Rule 5: a `match` on a proof of a one-constructor `ghost` type takes
  its branch (`a3 r59`).
- Universes: a cycle of forward declarations is one block (`a1 r18`).
- Eta (`a4 r30`).
- An erased local is the content of its access, rule 1 (`a4 r25`).
- The injectivity of declared formers (`a6 r85`, `a3 r15`).
- `Cast` (`a6 r20`).
- Two proofs of one proposition convert. This also covers "two decided
  terms of one goal are one" (`a6 r47`).

**`syntax.md`**
- Functions, The result: a bare parameter name after `->`. It also says
  that what is not named does not come back. Grammar and Tuple types
  drop their copies (`a2 r22`, `r59`, `a5 r14`).
- Functions, Lambdas: what a lambda captures (erased variables only, no
  non-objective fact, a field captured by its path). `tokens.md` and
  `memory.md` point here, and it says "a lambda or a local function"
  (`a2 r24`, `r28`, `a4 r31`, `a5 r15`).
- `match`: `absurd()` and a body left empty where hypotheses contradict.
  Blocks and `proofs.md` point here (`a2 r31`, `a6 r41`, `r66`).
- `match`, A match on an address. `theory.md` rule 5 and `memory.md`
  point here (`a7 r20`, `a4 r42`).
- Blocks: "Where paths meet" (1.10). The written type of a local rebound
  in branches is the type of the local (`a2 r38`). A block with no value
  where a `T` is expected is `T` with every entry left out; Tuple types'
  "a body that ends with no value leaves every field out" and `values.md`'s
  `name.break()` point here (2.2).
- Application: written and implicit entries, for calls, patterns and
  tuple values (`a2 r39`, `r60`). "A proposition left out is answered by
  a hypothesis" (`a5 r19`). A `_` of a proposition is a hole, an
  instance's law included (`a5 r41`). `_` in the place of a token is a
  request to the search, said once (`a1 r36`). A hole of a function type
  into a goal points to `proofs.md` (`a6 r14`).
- Application, Some value of a type: `memory.md`'s "written without
  them", a path through a some-type, and `Pointer` of a some-type point
  here. Tuple types' "a some-type is a tuple type" goes (`a4 r12`, `r28`,
  `a2 r62`, `a6 r87`).
- Records: "a path is not a pattern" (`a4 r32`).
- Termination: may not end and LUS5003 (`a7 r13`). Recursion, the line in
  Functions, goes (`a2 r26`).
- Grammar: the grouping error of `(e)`, LUS0001 (`a2 r65`). Where `...`
  may stand. Its meaning is in `compilation.md` (`a1 r31`).
- Definitions, The top level: one LUS2031 rule (3.2).

**`values.md`**
- Literals, Parts and rationals: the part literal and `3/4`. Grammar and
  `memory.md` point here (`a1 r30`, `a4 r54`).
- Literals, Strings: a string literal's `Frozen`, and `.pointer` of a
  constant. `tokens.md` points here (`a5 r34`).
- `loop`: LUS5002, a call of a loop's name elsewhere or inside a lambda.
  `syntax.md` and `compilation.md` drop theirs (`a2 r25`, `a7 r34`). A
  local with an address that a loop writes (`a4 r26`). An invariant that
  runs is LUS2022, as a binder of Application (`a3 r42`). The translation
  (`a7 r35`).
- Constants and keys:
  - `constant` and LUS2029, and what is chosen at compile time: LUS6004,
    and a direct call through a key (`a1 r27`, `a7 r27`, `r33`, `r39`);
  - LUS2030, what is found for a key is closed (`a1 r33`);
  - `memory.static` (`a1 r29`, `a3 r58`).

**`memory.md`**
- `.Uninitialized` is never a value, LUS2024 (`a3 r25`).
- Forgetting, once (3.1). The cut and the mend of a record, and what a
  piece is (`a4 r20`, `a5 r27`, `r31`). When the search cuts is in
  `tokens.md` (`a4 r33`).
- `read`, `move_out` and `write` by their signatures. The table of uses
  goes (`a4 r18`).

**`tokens.md`**
- The search: LUS4022, a value that holds tokens opened only where its
  constructor is visible. `memory.md` and `syntax.md`, Modules, point
  here (`a2 r51`).
- Private constructors (`a1 r34`).
- LUS4008, a candidate proved the same (`a6 r70`).
- Traits and instances (1.6). The code of `Order`, `Addition` and the
  rest, `orders`, `decidable_orders`, `Allocator` and `Stream` go to their
  library files. Only the rule stays: a relation field is `-> proposition
  Type`, a trait with an operation that runs is `free type`, and
  `state: A.State(instance)` with `A` a key (`a5 r39`, `r43`, `r45`,
  `r46`).

**`proofs.md`**
- `Splits` and LUS4019. `tokens.md` and `memory.md` point here
  (`a5 r26`).
- Equal types: equal arrays when their lengths are decided equal
  (`a4 r44`).
- `Capturable`. `syntax.md` points here (`a6 r104`).
- Decided arithmetic for parts and rationals. `memory.md` points here
  (`a4 r54`, `r55`).
- Contents, as rules (1.8).

**`compilation.md`**
- Layout:
  - which constructors are built (`a4 r48`, read through 1.12);
  - `Text` has no layout and LUS6002 (`a1 r23`, `a7 r28`);
  - `Option(Pointer(T))` is one word (`a4 r15`);
  - a tuple's layout and one field (`a2 r61`);
  - which types have no byte (`a6 r77`).
- Declared functions: the backend's table, the C symbol, one symbol has
  one C type (LUS6006), two declarations of one symbol agree, the C types
  of declared types (`a1 r19`, `r20`, `r25`, `a7 r44`).
- Instances: monomorphization. `theory.md` rule 3 and `values.md` point
  here (`a7 r16`, `r32`, `a3 r55`).
- Control: a call of a loop is a jump and grows no stack. `values.md`
  keeps the guarantee and points here for how (`a3 r44`).
- Values: a mention of a top-level definition that is not a function is
  its value form (`a1 r28`, `a7 r40`). A function value is a code address
  (`syntax.md`, Functions, keeps "nothing stands behind a function
  value", `a7 r38`).

**`library.md`**
- The stack, `alloca` (`a7 r36`).
- Roles (1.1).

**`concurrency.md`**
- Invariants: the content at the lowest level, through the mark of 1.16
  (`a7 r23`).

**`errors.md`**
- Terms: how an error prints a definition with its module (`a2 r57`).
- Limits: every budget, LUS9002 once (1.17).

**The library files** own their own descriptions, and `library.md` says
so once ("what each definition is … is in its file"). What moves there:
- the laws and tables of `fixed_integers.lus`: `FixedInteger`'s laws,
  the table of operations, what each owes, `convert`, `checked_convert`,
  `wrapping_convert` (`a3 r16` to `r21`);
- the tables of `Natural` and `Integer` functions, to the prelude
  (`a3 r26`, `r28`, `r29`);
- `NaturalLessOrEqual`'s definition and `Quotient`'s declaration, to the
  prelude (`a7 r17`, `r18`);
- `Accessible` and the fuel lemmas, to the prelude. `syntax.md` keeps "a
  written fuel is a parameter with a default, part of the type", and its
  example writes a public order (`a2 r50`);
- the tables of floats and float arithmetic, to `floats.lus`; of vectors,
  to `simd.lus`; of the functions of parts and rationals, to `memory.lus`
  and `rationals.lus` (`a4 r50`, `r51`, `r54`, `r55`);
- the moves of the checker, to the files that declare them (`a5 r37`,
  1.3);
- the four moves of bytes, to `bytes.lus`. `tokens.md` keeps what each
  direction owes (`a5 r36`);
- the naming patterns of the library, to the library's `CLAUDE.md`
  (`a2 r58`).

---

## 5. What says how, not what

Where the text describes how the compiler finds an answer, and no program
can observe it, it goes to the module that does it. A module not written
yet takes it in its crate's `CLAUDE.md` until it is.

| Text | Where it goes |
|---|---|
| `values.md`: `replicate` kept as a call, and `[0; 100000]` costing what `[0; 4]` does (`a3 r24`) | The kernel module of lists, as a statement of cost |
| `values.md`: `Natural` stored in binary (`a3 r27`) | `numbers.rs`. The sentence on a stuck order call, which a hole sees, stays. |
| `values.md`: the bound of rounds `1 + N·(V + 2)` (`a3 r46`) | Goes. The rounds go (1.10). |
| `values.md`: the translation's lemma names and join points (`a3 r48`) | `measure.rs` and `compilation.md`. The meaning of a loop as a function stays. |
| `values.md`: a vector constant as `splat`/`insert` (`a3 r50`) | Goes. "A vector literal of closed items is one constant vector" stays. |
| `values.md`: two lambdas of one source lambda are one value (`a3 r51`) | `compilation.md`, Instances |
| `values.md`: the budgets and what a step is (`a3 r52`) | `constant.rs`, and `errors.md` for the budget |
| `values.md`: how a `constant T` is materialized (`a3 r53`) | `compilation.md`. LUS2035 stays. |
| `values.md`: LUS6004 for a function with an inferred measure (`a3 r57`) | Goes, since the join point passes its binders by construction. A self-calling local function is read as a cycle of one under LUS6004's cycle rule. |
| `syntax.md`: the name of a call bound in front (`a2 r47`) | `errors.md`, Terms |
| `syntax.md`: a refused entry binds to nothing; where LUS1003 is said (`a2 r55`, `r56`) | `errors.md`, What a run reports |
| `syntax.md`: the order of unification and of rows (`a2 r29`, `r43`) | **Stays.** It decides which branches are needed and which hypotheses a branch has, so it is observable. Agda fixes the same order. |
| `memory.md`: the printer shows `v` for `.Initialized(v)`; the quoted messages (`a4 r16`, `r40`) | `errors.md`, Terms, and the codes' texts. A fix such as `#[tagged(u8)]` stays, written as "LUS4018, whose fix adds …". |
| `memory.md`: the frame mark and LUS4031 (`a4 r24`) | The kernel's documentation (1.13) |
| `memory.md`: what a cut gives is bound first; a mend waits (`a4 r36`, `r38`) | The elaborator. The mend's rule becomes "the erased fields a mend leaves open are found from what the statement asks of the record". |
| `memory.md`: the search offers the named token first (`a4 r37`) | **Stays**, rewritten as a rule: "a mend takes the token the shell names where it is in scope". It is observable. |
| `memory.md`: an index proved "by cases" (`a4 r39`) | Goes |
| `memory.md`: the backend refuses where its layout differs from `layout`, LUS9003 (`a4 r49`) | `compilation.md` or the backend. The cross-check stays (`s3 f6`). |
| `tokens.md`: the lemma `full_content_is_initialized_filled_value` (`a5 r29`) | `memory.lus`, as a comment on the move |
| `tokens.md`: a fact is a hypothesis only where the hole speaks of what it speaks of (`a5 r33`) | The elaborator, as a bound of cost. The language says the five facts hold of the tokens in scope. |
| `library.md`: the lemmas of the trace and "never reduces `append`" (`a5 r52`) | The elaborator. 1.10 states what is found. |
| `library.md`: each index built over the one before is bound to an erased local (`a5 r54`) | `architecture.md`, as a bound of cost |
| `proofs.md`: the hypotheses a decided term holds, its evidence, its locals, who checks it, the certificate, the encoding of the problem, the reading orders, a quotient never another's unknown, `congruence_with`, the lemmas of `Valid`, the proof as `congruence` (`a6 r16` to `r19`, `r27`, `r35`, `r36`, `r40`, `r44` to `r46`, `r59`, `r86`, `r93`) | `luminus_decide` and `decided.rs`. `a6 r46`'s sentence goes, since it is false: the facts pin both unknowns. |
| `proofs.md`: advice that a slow goal wants a lemma (`a6 r42`) | Goes |
| `theory.md`: rule 6 inferred "over a whole cycle at once" (`a7 r22`) | Rewritten: "the actions are the least set these rules allow". |
| `theory.md`: a rule's definition above those before it "in the order of a run" (`a7 r25`) | Rewritten: "every definition of a module its own reaches". The tie-break never decides. |
| `compilation.md`: block copies, 4096 leaves and `sret`; the arm64 fences and the branch after a load; the LLVM attributes (`a7 r37`, `r41`, `r43`) | The backend's documentation. "A read whose order does not acquire never passes a later store" and the C11 order of each instruction stay. |
| `errors.md`: how the search spends its budget (`a7 r46`) | The compiler |
| `syntax.md`, Modules: the naming patterns "which the checker does not enforce" (`a2 r58`) | The library's `CLAUDE.md` |

---

## 6. What is missing and gets a rule

| What | The rule | Owner |
|---|---|---|
| A forward declaration followed by a typed definition | The definition may write its type, which must convert with the declaration's (LUS2001). Today `a: u64; a: u64 = 2;` gives LUS1006 and LUS1007 (`a1/p/d/forward_pair.lus`). | `syntax.md`, Definitions |
| A `type` written where nothing binds it | Two such types written alike are one type (equal by shape). It is a former over the names of the scope it mentions. It binds no label. | `syntax.md`, Inductive types |
| Hexadecimal integer literals | `0x` followed by hexadecimal digits and `_`. | `values.md`, Literals |
| A code for a lambda binder that is a refutable pattern | It is LUS1007's neighbour. The rewrite assigns the code. | `syntax.md`, Lambdas |
| `==` and `!=` where code runs at a type outside the table | Refused, with a fix that writes `instance.decide(a, b)` (1.6). | `values.md`, Operators |
| Which recursions get an inferred measure | Every definition that calls itself, alone or in a cycle of forward declarations, where no list goes down (1.18). | `values.md`, How it ends |
| The order of operands where one jumps | The binding in front of `syntax.md`, linked from `loop` once LUS5006 goes. | `values.md`, `loop` |
| Cells of no size | A cell of no size is at any address. `bounded`, `apart` and `expose` ask `sized`. | `memory.md` |
| An address after its cell ends | The number may be that of a cell made since. No access is at it. | `memory.md` |
| Whether a `tracked` binder held at `ghost` is a candidate | It is not. A binder held at `ghost` has no token to give. | `tokens.md` |
| How "taken first" repeats | To a fixpoint: a request that one candidate answers is taken, and this repeats until none is. This is unit propagation, and it never guesses. | `tokens.md` |
| Which order "in order" means for several open requests on one access | The order of the callee's binders. It is fixed by the declaration, so a call's entries cannot change it. | `tokens.md` |
| The class of a record with a field marked `tracked` over a `ghost type` | The class the binder gives: used once where the ghost type's fields, as applied, may be. The compiler makes it `ghost` and loses the token (`a7/p/tracked_tuple_class.lus`). | `theory.md`, rule 2 |
| The convention of a function value C calls | 3.1: every function used as a value follows the target's C convention. | `compilation.md` |
| The exit status of a wrong use of the command line | 2, as the compiler already does. | `errors.md` |
| Which hypotheses a judgment hole reads where its type holds an unknown | It waits on the unknown, as every decided hole does (1.9). | `proofs.md` |
| The trusted list | It gains `array_length`, the structural apartness of addresses (static memory, the frame, constants), `NoSize` as a judgment, and the assumptions of 1.14. Apartness becomes laws of `memory.lus`, proved in `model/` where the model has them (`a6 r69`). | `language/README.md` |
| The rule of waits | 1.14 | its chapters |

---

## 7. For the user

These are the decisions that change which programs are accepted, or how a
program is written. Each line has what it implies.

1. **Waits must be proved to end.** `Blocking` goes. A thread may wait
   only on a signal ranked below everything it owes. So a deadlock
   cannot be written outside `unbounded` code: `lock` and `join` need no
   mark, and a wait out of order is refused.
2. **A poll that fails does not count as progress.** A server loop with
   no measure is accepted only if each turn does a real read, write or
   put. So a loop that only gets `.WouldBlock` is refused, since it could
   spin forever. You confirmed this. A loop that polls states a limit on
   its turns, `tries < limit`, and its measure is the turns left.
3. **The library declares what the compiler reads.** A role such as "the
   sum of `Natural`" is an attribute in `std`, checked where it is
   written. So a wrong library declaration fails at its line, not 39
   seconds later in your program.
4. **A soundness hole is closed.** An `external` type former no longer
   counts as positive by default. So
   `Bad = ghost type { Make(n: Neg(Self)) }` stops proving `Empty`, and a
   former that should be positive says so on its binder.
5. **Your own types get instances found.** `#[instance]` beside your
   type fills the table. So `minimum(a, b)` works on your fixed-point
   type, while `a + b` stays limited to types where `+` is one
   instruction (no hidden call).
6. **More proofs close with `_`.** A hole now uses any contradiction,
   splits on cases, and decides "either … or". Example:
   `Equal(next(next(next(c))), c) { _ }` and lexicographic loop measures
   that today fail with LUS3001.
7. **Casts work along any function.** `b: G(n)` stands where `G(m)` is
   expected when `n == m` is in scope, even when `G` is a variable. So
   generic proofs no longer stop with LUS2001.
8. **Your own tokens split by part.** A token with a `Part` and a
   `Fractional` instance splits and joins as `Access` does. Example: a
   `Lease(at, part)` you declare, and an allocator's `Owned`.
9. **Entries stand in the order of the declaration.** Every entry is read
   by its place, and a name never moves one. At a function that runs, or a
   constructor of a type that runs, each written binder is named:
   `minimum(a = x, b = y)`, `read(at, access)` where the variables have
   those names, `.Some(value = x)`. At an erased callee the place is enough:
   `join(b, a)` means `join(a = b, b = a)`. Out of order is LUS2058, an
   unnamed entry where one runs LUS2059, and each has a fix that writes it
   as meant, but for a bare name that is another binder's.
10. **Loops carry history tokens.** A token whose index only grows (the
    `Effects`, a counter of items) keeps "what came before" across a loop.
    So the `Tally` example of `values.md` is accepted, and the `Effects`
    stops being an exception.
11. **Tokens leave inner blocks.** `inner = { kept = p; 1 }` hands `p` on
    to the outer scope. Today it is LUS4018 or LUS4001, so you no longer
    need to avoid naming a token inside a block.
12. **Function values cross to C.** `qsort` with a comparator, `atexit`
    and `pthread_create` become writable, since every function used as a
    value uses the C convention. Today LUS6011 refuses them.
13. **Smaller layouts.** A tuple takes the niches of its fields, and a
    field bounded by `f != 0` gives one. So `Option((value: u8, below:
    value < 200))` takes 1 byte, not 2.
14. **Small widenings:**
    - `make()[0]` indexes a value in hand;
    - `[0; 4]` builds a vector;
    - an array count may be a key;
    - `0x` literals;
    - a private constructor may be built inside its module.
15. **Small refusals:**
    - a `ghost` binding that may not end is LUS5003;
    - a root named like a prelude name is LUS1013;
    - `(d) = t` with no field `d` is LUS2011;
    - `mutable x = e` keeps `x`'s type.

    Each refusal already holds in the compiler, or stops a silent misread.
16. **LUS5006 and LUS4026 go.** A `match` that jumps inside an expression
    is simply bound in front, in order. A wrong memory order fails as a
    proof on the instruction's type.
17. **Recursion by a measure is accepted at the top level.** `self(n /
    2)` in a top-level definition, erased or not, gets its measure
    inferred as a loop's does, where today it is LUS5001. A definition
    that recurses structurally unfolds exactly as today, and code that
    runs is not narrowed.
