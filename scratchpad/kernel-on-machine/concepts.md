# The concepts of the language, against the elaborator

Read at 98ae5951 (`origin/explore/engine-rust`). The count is the one kept
for 4df256c7 (`~/.cache/luminus/core-counts/4df256c7…`): 110 of 389
programs pass, and 826 of the library's 1,175 blocks stand. Nothing was
built or run for this document.

**V** marks what was read in the code at 98ae5951. **I** marks what is
inferred from the code's comments, the commit log or `causes.md`, and not
traced.

## 1. The concepts of the language

### The core (`theory.md`)

The checker holds these already. `README.md` of this round says
`luminus_checker` checks every construct of `language/`, one feature to a
file. The elaborator does not write them again: it asks the checker.

| | Concept | The rule | Where | Rests on |
|---|---|---|---|---|
| K1 | Classes and counting | Every type has a class. A use counts 0, 1 or many by its position, and the counts must match the class. | Classes | — |
| K2 | Marks and kinds of function | A mark on a binder says how it holds the value. A function is erased, tracked or runs, by its type, or by the type expected. | Where marks are written | K1 |
| K3 | Actions and terms | A call is a term only if it takes or gives nothing used once and runs no action. Any other call stands in code only, bound in front of its statement. | Rules, rule 6 | K1, K2 |
| K4 | Matching with nothing to look at | A constructor whose field has no value is never built. A `match` on what is not in the program is allowed where at most one constructor fits. | Rules, rule 5 | K1 |
| K5 | Properties of a type | Class, one value, positivity, and the judgments are each one walk of a type, with leaves, parts and cycles. | What a type is made of | K1 |
| K6 | Universes and blocks | Levels are inferred, never written. A block is polymorphic in its levels, and every other mention is an instance. | Universes | — |
| K7 | Conversion | Two terms are one when computation brings them to one form. This holds up to eta, the irrelevance of proofs, lemmas that never unfold, arithmetic as linear forms, and the rules of computation. | Conversion and equality | K5, K6 |
| K8 | Equality, cast and ap | `Equal` is computed from the head of its type. A `cast` along it computes on types and values. | Conversion and equality, Equality to Indexed types | K7 |

### How the core is written from the source (`syntax.md`)

These are the elaborator's own concepts. The language states them in
`syntax.md`, and every form uses them.

| | Concept | The rule | Where | Rests on |
|---|---|---|---|---|
| S1 | Entries on binders | The entries of a call, a constructor, a tuple and a pattern fill the written binders in order. An implicit binder is left out or named at its place. | Application, Written and implicit, One order, Names at a callee that runs | names of binders |
| S2 | What is left out | Unification comes first. Then the binder is found by its type: a token, a decided hole, the table, a fact, a hypothesis. Then its default. What is still open is LUS2002. Unification is higher-order pattern unification. Two stuck calls of one function are unified argument by argument as a last step. Declared formers are injective, and a function defined by `match` is inverted. | Application, What is left out, A proposition left out, Defaults, Unification | S1, K7 |
| S3 | A value meets its expected type | Where a value of type `A` stands where `B` is expected, it is converted. Where the two are one function applied to arguments that differ, it is cast along equalities. A list of representation rules applies too (below). | `proofs.md` Equal types; `values.md` Numbers, A name standing unapplied; `memory.md` A cell and its content, Arrays; `syntax.md` Some value of a type, A written log, Constructors | S2, K8 |
| S4 | Inference with no type expected | A form that takes its type from context has one only where a type is expected. Where none is, the language gives a rule for each case: the motive is an unknown a branch solves, a tuple makes its own type, a loop's first exit gives the type, and a constructor is LUS2025. Otherwise it is "cannot infer". | `match` The motive; Tuple types; Constructors; `values.md` Literals | S2 |
| S5 | `match` | The indices are unified with the constructor's result, Agda's way with K. A scrutinee that is no name is first a binding with no name. A branch states the equations left, the last being the scrutinee's own. Coverage follows from unification. Rows nest into one tree. | `match` | S2, K7, K8 |
| S6 | Blocks and meetings | A binding is transparent unless its value is no term. A block with no value is the value of its type with every entry left out. Paths meet at the end of a block, at the branches of a `match`, and at a loop's entry and exits, with their tokens and written variables. | Blocks; Where paths meet | K3, S1 |
| S7 | Termination | Recursion goes down by lists of parameters and ranks. Otherwise it goes down by a measure the checker infers, or by a written fuel. | Termination | S5 |
| S8 | Names and modules | A name is in scope from the statement after it. Paths go through roots and modules. | Definitions; Modules and visibility | — |

### The extensions

| | Concept | The rule | Where | Rests on |
|---|---|---|---|---|
| E1 | Literals at a role | A literal is typed by the type expected, through the role of that type's head: a number, a float, a list, `[e; n]`, a string. Where nothing runs and nothing gives the type, it is a `Natural`. | `values.md` Literals | S3, S4 |
| E2 | Operators and the table | An operator is the operation of the instance the table gives at the operands' type. It is erased at the number systems and is one instruction at a word. A proposition over numbers meets in `Natural` or `Integer`. `decide(P)` gives a decision. | `values.md` Operators; `tokens.md` Traits and instances | S3, K3 |
| E3 | Loops | A loop is a join point of its written variables. It has invariants, carried values, exits and jumps, and it ends by a measure. | `values.md` `loop` | S6, S7 |
| E4 | Constants and keys | `constant e` is computed by the checker. A key is a binder chosen at compile time. | `values.md` Constants and keys | K3 |
| E5 | Decided holes | One value, one constructor, under parameters, contradiction, cases, disjunction. Then arithmetic, equality and the judgments. The proof is a `decided` term the kernel checks again. | `proofs.md` | S2, K5 |
| E6 | Tokens | A request is answered by the one token in scope whose head fits. Otherwise the search cuts, mends, opens or builds one. Meetings join tokens, and logs grow by a monoid. | `tokens.md` The search for tokens; `syntax.md` Where paths meet | S6, E5 |
| E7 | Places and memory | A path is a root and steps. It is read where a value is expected, written by `mutable`, and its address is taken by `.pointer`. Cells hold contents. Arrays hold cells. A local whose address is taken has a cell. | `memory.md` | E6, S3 |
| E8 | Concurrency | Invariants, masks, waits and atomics. | `concurrency.md` | E6, K5 |
| E9 | Compilation, errors, roles | Layout, instances and symbols. Which error is said, and where. Which library members play which role. | `compilation.md`, `errors.md`, `library.md` | — |

**How many.** There are 8 rules of the core, 8 judgments that write the
core from the source, and 9 extensions. The checker holds K1 to K8. The
elaborator's work is S1 to S8 and E1 to E7. One more concept comes from
the implementation, not the language: **writing a value back as a term**
(R). A hole's solution must be a term the kernel checks, while the walk
reads values. Every term former that a value can hide needs R.

S3 is the concept with the most rules attached. The representation rules
the language attaches to it are these:
- a word where `Natural` or `Integer` is expected is read by its view;
- a `T` where `Content(T)` is expected is its `.Initialized`;
- a `List(T)` where `List(Content(T))` is expected is `contents(items)`;
- a value of the full type where a some-type is expected is packed;
- a name where a function is expected is the lambda over the binders of
  the expected type;
- a function with a written log where entries are left to find is
  wrapped;
- `A` where `F(…)` is expected is cast argument by argument;
- the kind of a lambda comes from the type expected;
- a sort fits a higher level, and a function type fits by its result.

## 2. Each concept against the code

### S1 Entries on binders

- **Where it should live:** one loop for calls, constructors, tuples,
  formers and patterns.
- **Today, one copy:** `forms/entries.rs`, `arguments`/`placing`/`arguments_written`
  (`:365`, `:579`, `:440`). Patterns read their entries through the same
  placing (`forms/patterns.rs`). **V**
- **Missing:** names of binders. Values are interned by shape and keep no
  names (`luminus_checker` `holes.rs`; commit "a head holds no binder's
  name or default"). So every reader of names goes through
  `holes::written_type`/`binders_written` (`holes.rs:754`, `:769`). There
  are 7 call sites in 5 files: `entries.rs:142`, `:667`; `calls.rs:425`;
  `tuples.rs:132`; `patterns.rs:1350`; `functions.rs:220`, `:845`. **V**
- **Bypass:** none. In flight as "names beside the type".

### S2 What is left out (unification and stages)

- **Where it should live:** one place where a hole the source leaves out
  posts its ways, in the language's order, and one `Unify`.
- **Today, partly in one place:**
  - `holes.rs` `hole_typed` (`:1213`) posts the token search, the decided
    hole and the hypothesis for every `Stands::LeftOut` (`:1235`–`:1245`).
    **V**
  - The table item and the default are posted per call site in
    `entries.rs` `arguments_written` (`:490`–`:530`). A hole left out
    elsewhere gets neither: `left_out` is called from `functions.rs`,
    `patterns.rs`, `one_value.rs`, `tokens.rs` and `decided.rs` (`grep`).
    **V** for the sites. **I** for the effect.
  - Unification: `unify.rs` (the loop) and `rename.rs`
    (`unification`, inversion, pruning), with the checker's
    `convert.rs` posting `Unify` for pairs with a hole (`:576`). One copy.
    **V**
- **Missing:**
  - Two stuck calls of one function unified argument by argument as a
    last step: no code in `unify.rs` or `rename.rs` (`grep`, cause 14.a).
    **V**
  - The inversion of a function defined by `match`, in unification. It
    exists for decided equality only (`closure.rs`). **V**
  - The mechanisms of causes 7 and 12 are not traced (`causes.md`). **I**
- **Bypass:** the stages are 11 and `LAST`. Stages 1 (`MEETING`), 9
  (`OWN_TYPE`) and 11 (`SAID`) stand for no step of the language (§3).
  **V**

### S3 A value meets its expected type

- **Where it should live:** `forms/mod.rs`. `written` (`:381`) is where
  every form ends: 33 calls in 9 form files (`grep`), and no form fills
  its own node's hole otherwise. So the single point exists, as Coq's
  `inh_conv_coerce_to_tycon` ends each `pretype_*`. It has two sides. The
  exit, `met` (`:432`), coerces a node that has a type of its own. The
  entry, `expected` (`:352`), gives a checking form the type to read;
  that is where `Content(T)` must give `T` and a some-type its full type.
  **V**
- **Today:**
  - `met` writes one rule, the word read by its view. **V**
  - `T` as `Content(T)` is in `entries.rs` `content_argument` (`:706`),
    at a call's binder only. It chooses by the syntax of the entry
    (`Expression::Number`, `Constructor`, …, `:735`–`:748`) and by the
    binder's declared head (`binders.contents`, `:464`). It does not run
    at a tuple field, a binding with a type, a result or a constructor
    field. **V**
  - Everything else is missing. **V**
- **Missing:**
  - the cast along `Equal` (`closure.rs:1740` refuses "an argument cast
    along an equation");
  - the some-type pack (`entries.rs:515`, "a some-type");
  - `contents(items)`;
  - a name standing unapplied (no code: `grep` for it finds nothing);
  - the written log;
  - a list or `[e; n]` at an `Array` (`roles.rs:447`, `:489`), which is
    E1 at S3's entry.

  **V**
- **Bypass:** `content_argument` runs before `met` and outside it. The
  kind of a function from the type expected is its own action
  (`FindKind`, `functions.rs:158`). That one is legitimate: it decides a
  kind hole, not a value. **V**

### S4 Inference with no type expected

- **Where it should live:** `expected` in `forms/mod.rs`. For a form that
  only checks, the type should be its type hole, waited on, whatever the
  reading. The language's error is said where that wait never ends.
- **Today:** `expected` returns `None` for `Reading::Inferred` and
  `Subject` (`:359`–`:368`). Each checking form then refuses on its own:
  - "a constructor with no type expected" (`calls.rs:477`);
  - "a lambda with no type expected" (`functions.rs:212`);
  - the tuple's own type is a stage of its own (`roles.rs:508`
    `OWN_TYPE`, `tuples.rs`);
  - the rest of a block after a binding by a pattern is `Stands::Within`
    (`holes.rs:171`, `patterns.rs:1639`).

  That is four copies. **V**
- **Missing:** the motive with none expected, the loop's type, and the
  type of a binding whose value's type is still open (cause 7, **I**).

### S5 `match`

- **Where it should live:** one decision tree of rows, and the checker's
  rule for each split (`branchings`).
- **Today, one copy:** `forms/patterns.rs` serves `match`, a binding by
  a pattern and a lambda's patterned parameter. **V**
- **Missing:**
  - an or-pattern in a binding (`:1735`);
  - `as` and the name of the value taken apart (`:724`, `:811`, `:1812`);
  - a `match` on a quotient (`:1130`);
  - a tuple pattern on a proof of equality (`:1355`);
  - a row on two paths at a loop's end (`:213`, `:1747`).

  **V**
- **Refinement** says a scrutinee that is no name is first a binding with
  no name. The checker's rule has it: in the core the motive's name is
  that binding (`enter_in`). **V**, task 4. A `match` checked on a name
  and met where the name is a value is the read-back's, which writes it
  on that binding (R, the design).

### S6 Blocks, and the binding in front of a statement

- **Where it should live:** the statement loop of a block. It binds each
  part that is no term in front of its statement, left to right:
  - a call that is no term;
  - an operator of the machine;
  - a block, `match` or `loop` that writes or acts.

  The language states this once (Blocks; `values.md` Hoisting).
- **Today:** the join point and the label carry written variables out of
  nested forms (`joins.rs`, `labelled`). That covers the third kind.
  The first two have no code. An operator at a word is refused, "an
  operator of the machine, bound in front of its statement"
  (`operators.rs:245`). A call that is no term inside an expression
  reaches the checker, which refuses it (`NewValueInside`,
  `luminus_checker` `actions.rs:457`, `sequences.rs:203`). **V**
- **Consequence:** every `+`, `-`, `*`, `<` at a word in code that runs
  is unwritten (`operators.rs:236`–`:246`). **V**

### S7 Termination

- **Today:** lists are found by the try (`termination.rs`, `block.rs`).
  **V**
- **Missing:**
  - the inferred measure (`block.rs:279`, `INFERRED_MEASURE`);
  - a member of a cycle that holds what may not end (`block.rs:136`).

  **V**

### E1 Literals at a role

- **Today, one module:** `forms/roles.rs`. **V**
- **Missing:** arrays (above), strings (form `String` unwritten), and
  vectors. **V**

### E2 Operators and the table

- **Today:** `forms/operators.rs` and `table.rs`. **V**
- **Missing:**
  - operators at words (S6);
  - an operator at a type that is no number (`:254`);
  - a function of an operation by name (`calls.rs:215`);
  - `decide(P)` (`calls.rs:173`);
  - comparison of addresses (`:578`);
  - two systems meeting by a view (`:485`, `:552`).

  **V**

### E3 Loops

- **Today:** `forms/loops.rs` over `joins.rs`. **V**
- **Missing:**
  - invariants (`:67`);
  - a value used once carried (`:90`);
  - written variables read after the loop (`:82`);
  - jumps (`calls.rs:147`, `loops.rs:394`);
  - calls with entries (`:415`);
  - keys (`:200`).

  **V**

### E4 Constants and keys

- **Missing:** `constant e` is refused as a mark (`functions.rs:510`).
  **V**

### E5 Decided holes

- **Today:**
  - `decided.rs`, `one_value.rs`, `cases.rs`, `closure.rs`,
    `facts_applied.rs`, `views.rs`, `hypothesis.rs`, each posted from
    `hole_typed`. **V**
  - `luminus_decide` searches. **V**
- **Missing:** the deciders `causes.md` lists under 14.b, c, g:
  disjunction, cases on a stuck call, one constructor in some places,
  `Filled`, and `Solid`. **I**

### E6 Tokens

- **Today:** `tokens.rs` takes the one token whose head fits, and builds
  some. **V** (`:1`–`:150` and commit "the search for tokens builds").
- **Missing:**
  - several candidates, and none (`tokens.rs:526`);
  - cut, mend and open;
  - logs (`attributes.rs:243`).

  **I** for cut, mend and open, from `CLAUDE.md` of the crate: "The
  search builds, opens and moves no token" is older than the commit that
  builds.

### E7 Places and memory

- **Where it should live:** a reading of a path as a place: its root and
  every step, then its use (read, write, `.pointer`, `match` on an
  address).
- **Today:** none. `calls.rs` reads postfixes one at a time, each on the
  value before it (`:100`–`:150`). Each of these is refused:
  - index (`:140`);
  - `.dereference` (`:142`);
  - `.pointer` (`:145`);
  - a field through an address (`:429`);
  - writes through a path (`functions.rs:1268`, `:1277`).

  `path_written` (`calls.rs:254`) is the path through modules, not a
  place. **V**

### R Writing a value back as a term

- **Today, one copy:** `rename.rs` (2,952 lines). It refuses by name
  (`Unwritable`, `:806`–`:861`, `:1378`, `:2949`) each of these:
  - a cast;
  - a join point;
  - an array of one item repeated;
  - a move;
  - `ap`;
  - a family;
  - what an allocation made;
  - a field of a cell;
  - a proof with no term;
  - a sort at a `max` (`:382`).

  **V**
- **In flight:** a proof written back.

#### Task 4, the design (read at 3ecf8a80)

**What the base holds.** The count of 3ecf8a80 (114 pass, 870 blocks)
has these read-back lines and no other: a sort at a level no site writes,
7 programs; a proof the checker is not shown, 3 programs and `bytes.lus`
1893; `MATCH_REFINED`, `loops/measure`; a statement that takes a value
apart, `matching/two_stopped_sequences`. A cast, `ap`, a family, a join
point, a move, a repeated array, a field of a cell and an allocation are
in no line. The 43 programs of §4 went with P (`order_of_integer`).
Each of the 7 sorts is a `Say` (`SayValue`, stage `SAID`): the type as
written kept in a second hole, which N removes. **V**, traced.

**Refinement is in the checker's rule already.** `syntax.md`: a
scrutinee `e` that is no name is first a binding with no name; the
expected type reads it, and in the branch it is the constructor, not
its value; the branch states `Equal(e, .C(fields))`. In the core the
motive is written, under one name: that name is the binding. And
`enter_in` (`taking_apart.rs`) leaves the scrutinee's equation where `e`
is no variable, reads the motive at `.C(fields)`, and refines nothing
else. So the core's rule is the language's. **V.** What concepts.md
read as the checker lacking it (**I** above) is the read-back: a `match`
checked on a *name*, which the rule refined, met in a value where that
name stands for `e`, as a closure's environment gives it after a call is
unfolded. Written on `e`, the rule reads it another way.

**What the read-back does with it: the binding written.** The language's binding
with no name, whose value is `e` and which the branch reads as the
constructor, is in the core a function of one binder applied to `e`:
`(function (x: T) { match x as P { … } })(e)`, written where the rule
read on `e` leaves what no branch states, and a `match` on `e` where it
leaves what each states (a name a binding defines is read as its value,
so its `match` states its equation already). Its binder is a variable
with no definition, which the rule refines as it refined the name
checked. The closure's environment reads `x` where it read `e`, so the
motive and every branch are written as they were checked, and the rule
read on `x` leaves what their forms state. This is Lean's matcher (a
`match` is an auxiliary applied to its discriminants, so substituting one
keeps the term typed) and Agda's `with` (the expression abstracted into
an auxiliary that takes it). Rocq keeps the `match` on `e` and refines
nothing, which is the rule a substitution keeps only where no branch
reads a refinement. **I**, from what is known of their designs
(`causes.md`, How provers write it). Gone: the hypothesis the read-back
added, its `Equal` (`equation_written`, `NO_EQUAL`), the motive's own
abstraction, `reads_no_refinement` and `MATCH_REFINED`. `9c390bfc`'s
statement of the equation is not the rule: it was the reading a
substitution keeps, and goes with them. `MATCH_RESHAPED` stays only for
what is no refinement: the rule on `x` leaving another number of
equations than a branch states (an index of `T` that is no variable).

Invariants:
1. The environment's entries that are the handle `e` are the name the
   `match` was checked on (values are interned, so one shape is one
   handle). They read `x`. Any other entry is as it was.
2. `T` is `e`'s type where the walk stands, which `branchings` reads
   already; the rule read on `x` in the context bound with `T` is the
   rule at checking where `T`'s indices are what they were.
3. A local of the closure whose type held the name checked, and that
   the branch read refined, now holds `e` and is not refined: Lean
   generalizes it. Such a body would not check, and is refused by name
   ("a `match` whose locals depend on its scrutinee"), not written.
4. The function's kind is `runs`: it holds no action and is a term
   wherever the `match` was one.

**The other forms** (each a value the checker holds; what it is written
as):
- **A field of a cell** (`Elimination::Field`): `Form::Field`, its
  address and type written.
- **A repeated array, a move** (`Head::Repeated`, `Head::Moved`): the
  value keeps the closure of its form, so it is written as that form,
  each part read under the closure's environment, folded, and written.
- **A join point** (`Head::Join`): its name is no value, and it opens
  where it is called (`join_opened`). It is written as what it opens
  to. A loop's join point calls itself in a branch, which the walk
  reads folded and does not open again: that call stays refused, and
  needs the join point written as a statement of the solution.
- **A statement that takes a value apart** (`Elimination::Take`): as a
  `match`, a `Take` of a sequence written around the rest.
- **A cast, `ap`**: the value keeps no proof (`values.rs`, `Cast`;
  `Node::Ap`), and the term needs one. As for a decided term (P), the
  folded reading must keep the term. Not built: no line needs it.
- **A family**: a function no term writes; `Binder` is a function over
  the binders after `given` whose body is the binder's type. Not built:
  no line needs it.
- **A sort at a `max`**: `table.rs` defines a `type`'s sort as a `max`
  of parts (`defined`, `definable`). A sort a solution holds at a `max`
  or a step is written at a site of the solved hole's own, defined the
  same way, so the pair reads it as that `max`. Not built: every line is
  a `Say`, which N removes.
- **A proof with no term** (`Node::Proof`). Traced with prints at the
  walk (`propositions/classical`, `arithmetic/in_a_loop`,
  `equality/quotients_errors`), then removed. Two shapes:
  - *The whole side is a proof* (`classical.lus` 94, 102). Two proofs of
    one proposition are one value (`theory.md`, Propositions), so the
    pair holds whatever the hole is told, and tells nothing: the hole is
    found by its own way, as a proposition left out is. Rocq accepts such
    a pair without assigning (`evar_conv_x`, `is_term_irrelevant`), and
    Agda compares it by nothing (`compareIrrelevant`). Built: `solve`
    answers `Same` where the value is a proof or `ap`.
  - *A proof inside the solution*, at no binder of it (every one met):
    `classical.lus` 54 and 73, `in_a_loop.lus` 7, 12 and 18,
    `quotients_errors.lus` 11, `quotients.lus` 77, `bytes.lus` 1893. Its
    design is the next part below.

#### A proof inside a solution, the design (read at b4b2276f)

**Where each proof comes from.** One build tagged every place the
checker makes a `Proof` with a print, and matched them by proposition to
the proofs the walk refuses, then the prints were removed. In `in_a_loop`,
`classical`, `quotients_errors` and `quotients`, every such proof was
made by a `decided` term read opened: `decided_opened` (`evaluate.rs`,
the goal) and then a proof applied to the locals and hypotheses
(`eliminated`, the result). No other source (a branch's hypothesis that
computation took, a `match` on a proof, an external's result) is in any
line. **V.** So the term exists: it is in the source, a `decided` term,
and the opened reading drops it as soon as it is evaluated
(`Form::Decided` under `Reading::Opened`), while the folded reading keeps
it as `Head::Decided` (P). The walk is handed values the opened reading
made.

**How provers do it** (a sub-agent read Agda `MetaVars/Occurs.hs`,
`MetaVars.hs`, `Conversion.hs`; Lean 4 `Meta/ExprDefEq.lean`,
`MetavarContext.lean`; Rocq `pretyping/evarsolve.ml`, `evarconv.ml`,
`retyping.ml`, at master, 2026-11-26; this document has its report and
quotes, not the files):
- All three keep the proof term in a solution and apply their usual
  scope rule to it. Agda walks into `DontCare` (`Occurs.hs` 619–620);
  Lean's `checkAssignment` has no proof case (`ExprDefEq.lean`
  1206–1260); Rocq's `invert_definition` imitates the whole term
  (`evarsolve.ml` 1681–1834).
- None rebuilds a proof: none makes a fresh hole for a proof it cannot
  write, and none searches. Agda's `compareIrrelevant` says of that
  "Certainly not the systematic solution, that'd be proof search"
  (`Conversion.hs` 1247–1288).
- Irrelevance is a rule of comparison, not of writing: Rocq accepts an
  equation of two irrelevant terms after unification fails, assigning
  nothing (`evarconv.ml` 861–862, `is_term_irrelevant`); Lean decides
  two proofs one by their types (`isDefEqProofIrrel`, assigning
  nothing); Agda compares them by nothing where the sort is `Prop`.

**The three ways, weighed.**
1. *The term kept by the reading* (proposed). The opened reading reads a
   `decided` term as the folded one does: a head that waits,
   `Head::Decided`, applied to its locals and hypotheses. It opens to
   its `Proof` where a head is read (`open`, `Head::Decided`, as today),
   as a call or a hole opens where its head is read. The term then
   stays in the source, in one place, and the value points at it; the
   walk writes it as P does. Nothing is made that nothing reads: a
   `Proof` is made where a reader asks for a head. This is what the
   three provers do: the term is kept.
2. *The `Proof` node keeps its witness beside its proposition*
   (`Proof { proposition, of }`). The same term is kept, in a second
   shape: every `Proof` maker must give one, and an opened proof is
   made where nothing asks for it, as today. Two proofs of one
   proposition become two handles here as in 1. 1 is the same with one
   reading of a decided term in place of two.
3. *A hole for the proposition*, made by the rule as a pruned hole is,
   decided by the stages. It searches again for a proof the block's
   decider already found and left as a `decided` term, which `CLAUDE.md`
   asks never to do (whoever checks repeats no search). The new hole
   stands at the solved hole's scope, which may lack the hypothesis the
   first search used, so it can fail where the program is right. No
   prover does it. Set aside here, for these reasons.

**What 1 needs besides the reading, confirmed in one build.** The
experiment (the reading changed, the prints gone; kept as a patch, not
committed) ran the library and `arithmetic/in_a_loop`, `propositions/`,
`equality/` and `matching/`:
- 900 blocks stand, as at b4b2276f; `bytes.lus` 1893 moves to 1897,
  "a binder left out that unification leaves open". No line says "a
  proof the checker is not shown". The 21 programs of those folders that
  pass still pass.
- Every reader that asks whether a value is a proof, or of what, must
  read a `decided` head as its proof. They read through `holes_read`
  (`type_of`, `is_proof`, `evaluate.rs`), which reads a hole at the head
  as its term: it reads a `decided` head as its `Proof` too. Read in the
  code (`is_proof` sees no proof in a `decided` head otherwise); the two
  builds, without it and with it, said the same of the programs, so its
  effect is not shown apart.
- The elaborator's unifier must hold two proofs one before it splits
  them by heads. With the reading changed, `classical.lus` 54 and 73
  report LUS2001 where no mark asks: the pair `objective(?)` against
  `decided(…)(…)`, two proofs of one proposition, goes to
  `Unification::Rigid` and is compared by heads. Today a decided proof
  is a `Proof`, which the walk refuses before this pair is reached. This
  is Rocq's rule: a pair whose two sides are proofs, by their types
  (`is_proof`), holds and tells nothing. It is task 4's rule (`solve`
  answers `Same` where the value is a `Proof`), read by type in place of
  by node, for both sides, in `unification_of`. Not yet built or run.
- `in_a_loop.lus` 7, 12, 18 and 24 end "uncoded: JoinPoint" in place
  of the proof. The test says why it is a test: the hole inside the loop
  is decided from its own scope, and "a proof found through it would be
  a call of the loop inside its own body". The term the proof keeps now
  reaches the join point that the `Proof` hid. Not traced: whether the
  `decided` term was decided through the loop's result (E5 or S6) or the
  walk reaches the join point another way (R).

**Invariants.**
- Two proofs of one proposition are one: conversion reads heads, and a
  `decided` head opens to its `Proof` there (`Stage::Proofs`,
  `known_proof`, through `holes_read`); unification holds a pair of two
  proofs, by type, and tells nothing.
- A hole holds only what its scope sees: the `decided` term is closed,
  and its locals and hypotheses are written through the inversion as
  any argument is. One that escapes is a conflict, as for any value.
- What a value holds is what was written: no `Proof` is made where no
  head is read, and the store holds one node for each `decided` term
  applied, where it held one for each proposition.

**Cost.** A `decided` term applied is a value that waits, one node and
its spine, where it was one `Proof`; conversion opens it where it
compares heads, once per comparison that reaches it. The library's
check in the experiment: 354×10⁹ instructions for the run of the
library and 78 programs together. Its share against b4b2276f is
not yet read. The build measures it once.

**Not in this part.** The other sources of a `Proof` with no term (a
branch's hypothesis computation took, a `match` on a proof, an
external's result) meet no line. Each would keep its term the same way,
as a head that opens where it is read, when a line needs it.

- **What moved** (`core.py compare 3ecf8a80` at f6503389): 114
  programs pass and 870 blocks stand, as before. `loops/measure` 40 ends
  at the new name below; `equality/quotients` 77 now reaches a proof
  inside a solution (a failing program before and after, `library:
  LUS7001`). Seeds 1 to 8 agree.
- **What is left of the `match`.** `loops/measure.lus` 40 ends "a
  `match` whose locals depend on its scrutinee": a local of the closure
  holds the value bound deeper than an entry, or than an entry of the
  scope of a hole that is one (traced: a hole whose scope holds it
  inside a value). Lean generalizes such a local. And
  `matching/two_stopped_sequences` ends at a statement that takes a
  value apart, not built.

## 3. Mechanisms that stand for no concept

| Mechanism | Where | What it works around | What removes it |
|---|---|---|---|
| `AsWritten`, stage 1 `MEETING` | `forms/mod.rs:501`, `:517`, `:547` | `met` posts a choice for every node with a type of its own, so a node whose types never come is written as it stands. The language has no such step. Lean returns `.undef` and postpones the coercion (`mkCoe`). | S3 done once, with the read with a default (in flight): `met` reads both heads with a default "as it stands", and no choice is posted. |
| `SayValue`, stage 11 `SAID`; `Stands::Said` | `holes.rs:166`, `:534`–`:640` | Interned values keep no binder names, so a node's type as written is kept in a second hole, decided by a trial. | Names beside the type (in flight). |
| `Stands::Within` | `holes.rs:171`; `patterns.rs:1639` | The type of the rest of a block after a binding by a pattern, where no type is expected. | S4: a node read with no type expected has its type hole, told from inside, as the motive is. |
| `MATCH_RESHAPED` | `rename.rs`, `match_written` | A `match` whose rule on the scrutinee written leaves another number of equations than a branch states: an index of its type that is no variable where the name checked had one. `MATCH_REFINED` went with task 4: a `match` checked on a name is written on the binding the rule makes of the value (R, the design). | The binding over the indices too: each index of `T` that is no variable bound as the scrutinee is, Lean's generalization of indices (`cases`). |
| `read_at_the_barrier` | removed at f7f9dafc | A settled read waited for every later choice, so defaults nested trials two deep. | The engine's order of settled reads. Ended by the read with a default. |
| Settled reads in rules | `forms/mod.rs:555` (`AsWritten`); `unify.rs:292`, `:464` (`Taught`); `decided.rs:454` (`not_proved`); `table.rs:357` (an instance that failed); `block.rs:836` (a hole read at freezing) | Each asks "did anything decide this hole?", a read of an absence. Two are the language's own absences: a default "where nothing fixes the binder" and LUS2002 "what is still open". The others are guesses. | The read with a default for the language's two. S3 for `AsWritten`. S2's order of stages for `Taught`. |
| `content_argument`'s test of the entry's syntax | `entries.rs:706`–`:760` | Whether a node is "taken at `T`" is decided by its `Expression` kind and by the binder's declared head, at calls only. | S3: the entry side gives a checking form `T` where `Content(T)` is expected. The exit side wraps a node whose own type is `T`. |
| `OWN_TYPE`, stage 9 | `roles.rs:508`, `tuples.rs` | A tuple whose expected type stays open takes its own as a default. The language makes a tuple's own type only at a loop's exit and a binding with no type. | S4. |
| The node kinds of `has_a_type_of_its_own`, and `written_by` | `forms/mod.rs:572`, `:596` | The bidirectional mode of a node, by its kind. This is legitimate. But `written_by` writes "a block with no statement only groups" again (`values.md` Hoisting). | Each form says whether it checks or infers. `written_by` belongs to S6. |
| "A binder left out that unification leaves open" | `faults.rs:58`, `:125` | A stuck group is named by its first hole in the source. That is often not what stopped it (`causes.md`). So 58 lines of the count say nothing of their cause. | Naming the hole a stuck group *waits on first*, by the rule that waits, which the engine already records. This is a fix of diagnosis, not a concept. |

## 4. The count by concept

The count at 4df256c7, mapped by the kind of each line (script in
`/tmp`, not kept). "Programs" is the failing programs holding the
concept. "Alone" is the programs where it is the only kind that is not
a missed mark. "Library lines" is the library's own `library: FILE, line N`
lines.

| Concept | Programs | Alone | Library lines | Kinds |
|---|---|---|---|---|
| S2 What is left out | 54 | 28 | 34 | binder left out (58 lines), `_` left open (33) |
| R Read-back (proofs, matches, sorts) | 43 through the library, 7 own, 7 sorts | 13, 2, 5 | 8 | a proof not shown, `MATCH_REFINED`, a sort at a level no site writes |
| E7 Places and memory | 27 | 6 | 7 | address, write through a path, field through an address, index, dereference, list or `[e; n]` at an array |
| S3 The meet | 13 | 5 | — | some-type, a cast, a block with no value, constructors not found |
| S6 In front of a statement | 12 | 5 | — | `NewValueInside` (8), an operator of the machine (4) |
| E2 Operators and the table | 12 | 6 | — | a function of an operation, at no number, `decide`, a role not played |
| E6 Tokens | 11 | 7 | — | none answers (7), several (3), `log` |
| S5 Patterns | 9 | 8 | — | or-pattern, names of the value, eliminations |
| E4 Constants | 8 | 2 | 3 | a value the checker computes |
| E3 Loops | 7 | 2 | — | invariants, carried, jumps, calls of loops |
| S7 Termination | 7 | 3 | — | inferred measure, a cycle holding what may not end |
| a `type` in a block | 5 | 5 | — | form `Type` read as a value, a `type` nothing binds |
| S4 No type expected | 4 | 3 | — | lambda, constructor |
| LUS2001 said, no mark asks | 44 | 19 | 36 | below |
| LUS2002 said, no mark asks | 16 | 8 | 5 | below |
| LUS3001 said, no mark asks | 13 | 3 | 19 | E5 deciders, hypotheses (`switch.md` E) |
| A mark not said | 153 | — | — | the program stops before the check, or the check says another code |

**LUS2001 and LUS2002 where no mark asks.** `causes.md` traced them at
cbd904b7, earlier than this count. These are the ranks it gave:
- casts not written, 13 programs (S3);
- a given-up hypothesis trial, 11 (E5, errors);
- a word by its view, 11 (S3, landed);
- names in the head key, 6 (S1);
- a name standing unapplied, 14.d (S3);
- a tuple's own type at a hole, 14.e (S4);
- a positional tuple at a named tuple type, 14.f (S1);
- a marked type as an argument, 14.m (S3 or K2);
- LUS2002 where a hole left open is counted apart, cause 8 (errors).

So S3 holds about a third of the unasked LUS2001 **(I)**.

**The library's 36 LUS2001.** 21 are in `memory.lus`. 18 of them are
reported at a binder of a signature (lines 923 to 2155): 14 at `at:
Pointer(T)`, 3 at a `Pointer(Array(T, n))` and 1 at an `Access`. The other
3 are at an `#[instance]` external whose type names `Pointer(T)` and
`Content(T)` (866, 872, 917). One cause is likely, not traced **(I)**.
Under them stand the blocks that read them. 282 blocks rest on another
that did not stand. One trace of `memory.lus` 923 is the first step of
S3's task.

**The 58 lines "a binder left out".** By `causes.md`, about 10 are wrong
programs where LUS2002 is right (cause 8). Some 5 are an entry not taken
up (cause 12), and the rest are deciders and small causes. The line names
the first hole of a stuck group, not its cause (§3, last row). So S2's 54
programs are an upper bound for S2.

## 5. The plan by concept

Each task writes one concept once, in general, at its place, for every
form, and removes the per-form versions. Its specification is the
language's section. Its check is the programs and library blocks of that
section, then the count once.

### In flight (placed, not planned again)

- **N. Names beside the type** (`holes.rs`, `Said`): removes `SayValue`,
  `SAID`, `Stands::Said`, and the 7 `written_type` reads.
- **P. A proof in a solution, written back** (`rename.rs`, the checker's
  values): R's first part.
- **D. A read with a default in the engine** (`known_by`): the primitive
  that replaces the settled reads of §3.

### The tasks, ordered by dependency, then by what they hold

| # | Task | Rests on | Holds (programs alone / with others; library) | Size | Files |
|---|---|---|---|---|---|
| 1 | **S3 The meet, both sides.** Every rule of the list in §1 at `expected` and `met`. The cast waits for both types known, then reads the arguments that differ, proved by hypothesis, arithmetic or the closure. Remove `content_argument` and `AsWritten`. Start with one trace of `memory.lus` 923. | D, N | 5 / 13; casts 13 and Content 7 programs (`causes.md`); about a third of unasked LUS2001; possibly the 21 `memory.lus` lines | 600–900 lines added, 200 removed | `forms/mod.rs` (or a new `forms/meet.rs`), `entries.rs`, `closure.rs` (the cast's proof), `tuples.rs` |
| 2 | **S4 No type expected.** `expected` gives a checking form its type hole whatever the reading. A wait that never ends says LUS2025 or LUS2002. The motive, a loop's type and a tuple's own type are by the language's rules. Remove `Stands::Within` and `OWN_TYPE`. | 1 (same file) | 3 / 4; cause 7 (10 programs); 14.e | 200–350 | `forms/mod.rs`, `calls.rs`, `functions.rs`, `tuples.rs`, `patterns.rs` (Within) |
| 3 | **S6 Bound in front of the statement.** One pass of the block's statement loop. It binds each call that is no term, each operator of the machine, and each acting block in front of its statement, left to right, with its equation as a hypothesis. It reads whether a call is a term from the checker (`actions.rs`), waiting on the callee's type. | — | 5 / 12; and every operator at a word, hidden behind earlier stops | 400–600 | `forms/functions.rs` (blocks), `operators.rs`, `calls.rs`, `joins.rs` |
| 4 | **R Read-back, whole.** Refinement in the checker's `match` rule: a scrutinee that is no name is a binding with no name. Then write back every form `Unwritable` names: cast, `ap`, family, join point, move, repeated array, a field of a cell, a sort at a `max`. Remove `MATCH_RESHAPED` and `MATCH_REFINED`. | P | 20 / 57; library 8 lines and what rests on them (`order_of_integer`: 43 programs) | 500–800 | `rename.rs`, checker `taking_apart.rs`, `features/matches.rs`, `written.rs` |
| 5 | **S2 Unification, whole.** Two stuck calls argument by argument as the last step. The inversion of a `match`-defined function, shared with `closure.rs`. The table item and the default posted from `hole_typed` for every hole left out, not per call site. A stuck group named by the hole it waits on first. | 4 (`rename.rs`) | 28 / 54; library 34 lines | 400–600 | `unify.rs`, `rename.rs`, `holes.rs`, `entries.rs`, `faults.rs`, `closure.rs` |
| 6 | **E2 Operators at every type.** At words, through S6. Functions of an operation by name with their keys, `decide(P)`, addresses, two systems by a view. | 3 | 6 / 12 | 300–500 | `operators.rs`, `calls.rs`, `table.rs` |
| 7 | **E6 Tokens, whole.** Several candidates and none, cut, mend, open, build, meetings at every join, logs. | 3 | 7 / 11; most missed LUS4xxx marks | 800–1,200 | `tokens.rs`, `joins.rs`, `attributes.rs` |
| 8 | **E7 Places.** A path read whole as a place, its use deciding read, write, `.pointer` or a `match` on an address. Reads through the access by E6. Arrays at a list literal. | 7, 3, 1 | 6 / 27; library 7 lines | 1,000–1,500, a new `forms/places.rs` | `calls.rs` (the postfix loop hands a path to places), `functions.rs` (writes), `roles.rs` |
| 9 | **E3 Loops, whole.** Invariants, carried values, jumps, calls with entries, keys. | 7, 2 | 2 / 7 | 300–500 | `loops.rs`, `joins.rs` |
| 10 | **S5 Patterns, the rest.** Or-patterns in a binding, `as`, quotients, a tuple pattern on a proof of equality. | 4 | 8 / 9 | 250–400 | `patterns.rs` |
| 11 | **S7 Termination by a measure.** The inferred measure, and a cycle that holds what may not end. | — | 3 / 7 | 400–700 | `termination.rs`, `block.rs` |
| 12 | **E4 Constants and keys.** `constant e`, functions the checker runs. | 3 | 2 / 8; library 3 | 300–500 | a new `forms/constants.rs`, `functions.rs` (marking), checker `compile_time.rs` |
| 13 | **E5 The deciders left.** Disjunction, cases on a stuck call, `Filled`, `Solid`, `Plain` of words. | — | part of LUS3001 (13 programs, library 19) and of `_` left open | 400–700 | `decided.rs`, `cases.rs`, `closure.rs`, `luminus_decide` |
| 14 | A `type` in a block | — | 5 / 6 | 150–300 | `functions.rs`, `types.rs` |

Errors at the right place and code (`switch.md` F) go on beside these as
a stream. They are no concept of the elaborator but `errors.md`, and
most missed marks move as the tasks above let programs reach their
checks.

**Side by side.** These lanes touch disjoint files and can run together:
- **A:** 1 then 2 (`forms/mod.rs`, `entries.rs`, `tuples.rs`);
- **B:** P, then 4, then 5 (`rename.rs`, `unify.rs`, checker
  `taking_apart.rs`);
- **C:** 3, then 6, then 12 (`functions.rs`, `operators.rs`, `calls.rs`);
- **D:** 7, then 9 (`tokens.rs`, `joins.rs`, `loops.rs`);
- **E:** 10 (`patterns.rs`), after 4;
- **F:** 11 (`termination.rs`, `block.rs`);
- **G:** 13 (`decided.rs`, `cases.rs`).

Where lanes meet in a file, the second rebases:
- 1 and 13 meet in `closure.rs` (the cast's proof);
- 2 and 10 meet in `patterns.rs` (`Within`);
- 8 waits for A, C and D, and touches `calls.rs` after C.

## 6. Where the organization by form is the obstacle

**What established elaborators do.** A sub-agent fetched and read
these at `master` on 2026-11-26:
- Lean 4: `Elab/Term/TermElabM.lean`, `Elab/App.lean`,
  `Elab/SyntheticMVars.lean`, `Meta/Coe.lean`;
- Agda: `Rules/Term.hs`, `Rules/Application.hs`, `Conversion.hs`,
  `MetaVars.hs`;
- Coq: `pretyping/pretyping.ml`, `coercion.ml`.

I read its report and quotes, not the files. Coq's `evarconv.ml` and
Dunfield and Krishnaswami's survey are recalled, not read.

All three dispatch by syntax form, as this crate does by `NodeKind`.
None is organized by concept. What they centralize is this:
- **One meet.** Lean's `ensureHasType` (`TermElabM.lean:1361`) unifies,
  then `mkCoe` coerces, or postpones when it is `.undef`. Coq's
  `inh_conv_coerce_to_tycon` (`pretyping.ml:480`) ends each of 14
  `pretype_*` functions. Agda's `coerce` (`Conversion.hs:1334`) is called
  at about 17 sites. The coercions themselves live in one module in each
  (`Meta/Coe.lean`, `coercion.ml`).
- **One application routine.** Lean's `ElabAppArgs`, Agda's
  `checkArgumentsE'`. Implicit arguments are inserted there, for every
  callee.
- **One postponement structure.** Lean's `SyntheticMVarKind` and the
  fixed schedule of `synthesizeSyntheticMVars`: the pending list, then
  defaults, then errors. Agda's postponed problems with blockers.

**This crate already has the three.** `written`/`met`/`expected` is the
meet, and every form passes through it. `entries.rs` is the application
routine. The engine's stages are the schedule. The organization is
therefore not the obstacle in general. The obstacle is that the meet is
nearly empty (one rule of nine), and each missing rule was written where
a failing program met it:
- `content_argument` at the call;
- the view, in comparisons first (until fe873575);
- the tuple's own type as a stage of tuples.

The fix is to fill the funnel that exists, not to move files.

**Two places where the form is the obstacle:**

1. **Paths (E7).** `calls.rs` reads an operand as a primary and then one
   postfix at a time, each on the value the one before wrote. A place is
   not a value. `x.f[i].pointer` must be read whole, root and steps, and
   its last step and its context decide whether it is read, written, or
   has its address taken. So the postfix loop cannot express it. The
   concept calls for a `places.rs`: the postfix loop collects the steps
   of a path and hands them to it, and reads, writes, `.pointer` and the
   `match` on an address call it. Lean reads `x.1.2` as projections of
   values. It has no places, so no model there. Rust's MIR builds
   `Place { local, projection }` once, and every use reads it (recalled).
2. **The binding in front of a statement (S6).** A form writes one layer
   and a hole for each part. Whether a part must be bound in front of the
   statement is known only once the callee's type is (rule 6), and the
   binding belongs to the block, not to the part. So each form refuses on
   its own (`operators.rs:245`, `NewValueInside` in the checker). The
   concept calls for one pass at the block's statement loop. It is the
   A-normal form Lean's `do` and Rust's MIR make. It waits on each part's
   callee type and binds in order.

**The cost of moving code.**
- Tasks 1 and 2 move about 200 lines (`content_argument`, `AsWritten`,
  `OWN_TYPE`, `Within`) into the funnel, and delete more than they add
  elsewhere.
- Tasks 3 and 8 are new modules. The postfix loop changes in one place.
- No other file needs to move. Reorganizing the forms into concept
  modules would cost the history and the structure test
  (`a_form_asks_another_and_runs_none_of_its_functions`) for nothing the
  plan needs.

**Briefing by concept.** The defect `switch.md`'s waves show is in how
work was chosen, by the most frequent failing line. That line names the
first hole of a stuck group (`faults.rs`), which points at the form where
the program stopped, not at the concept. A task briefed as "the language's
section X, written once at its place for every form, checked against the
programs of that section" cannot end in a per-form fix.
