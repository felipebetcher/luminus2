# The elaborator by feature, on the engine

A design, shown to the user before anything is built. Read at dcc11181
(`origin/explore/engine-rust`). One number was measured there with a
probe that was reverted (§7). Nothing else was built or changed.

## In short

- **A question has one owner, and the engine finds it.** The engine
  already picks a rule by the subject of a question or an action, the
  more precise first (`Of<K>` over `Any`, `rules/DRules.v`, `rule_of`).
  The checker uses this for every form. The elaborator uses it for forms
  only. This design uses it for the rest: a value meeting its type, an
  argument that differs, a hole left out.
- **The meet is a funnel that dispatches and holds no rule.** Every form
  still ends in `written`. It posts `Meet`. The owner of `Meet` reads
  both types and posts `MeetAt`, whose subject is the class of the type
  expected (`Natural`, `Content`, a some-type…). The feature that owns
  that class writes the layer. With no owner, the value is written as it
  is, and the checker's check says LUS2001. This is Lean's
  `ensureHasType`, with coercions that live where their language lives.
- **Where the two types have one class and differ, what failed finds the
  owner.** `Mismatch` has the class of the expected type at the first
  argument that differs as its subject. Casts own it, and their default
  is the cast along `Equal`. Functions own the function class (a name
  standing unapplied, a written log). Memory owns `Content` (a `List(T)`
  where `List(Content(T))` is expected).
- **The elaborator is organized as the checker is**: `features/`, one
  feature for each section of the language, a few shared modules with a
  reason each. The structure test holds every rule of the crate, not only
  `forms/`.
- **The order of stages is one enum in one file.** A collision cannot be
  written.
- **Cost.** One action at every meeting costs 40,811 steps (+0.80%) and
  +0.30% instructions on the library, measured. No decision moves.
  `known_by` removes the `AsWritten` choices, which cost more than that.

## 1. What using the engine means here

These are the rules a writer of a rule follows. Each says whether the
structure test can hold it, and how.

**R1. One owner for each question.** A question, an action and a choice
are each declared in the feature that owns them, with `type Owner` set
to that feature. Another feature gives a rule to it only for subjects of
its own kinds (`answer_for`, `perform_for`). Where nobody owns a subject,
the owner's rule for `Any` answers.
- *The engine holds* that a feature gives no rule to another's question
  except by subject, and that one question has no two rules for one
  subject. Both are refused when the crate compiles (`Within`, `once`).
- *The test can hold* that each question, action and choice in a feature
  names the feature of its own module as `Owner`. Today nine of the
  elaborator's actions name `Forms` from other files (`decided.rs:108`,
  `tokens.rs:166`, `table.rs:272`, `entries.rs:895`…). The test reads
  `impl Feature for X` and `type Owner = Y` in each file, as
  `apart_modules` reads functions.

**R2. A rule asks its parts and answers its own question.** A form asks
for a part by making its hole (`part`), and fills only its own node's
hole, through `written`. A choice decides only its own hole.
- *The test can hold* part of it: `decide(` stands in a feature only in
  `features/mod.rs` and in the functions the feature lists with
  `perform` or `choose` (`FindKind` decides a kind hole). "Asks its
  parts" is held by R3: a rule cannot reach a part but by asking.

**R3. No call across features.** A feature names another's types, its
questions and the world's methods that make them, never its functions.
- *The test holds it today for `forms/` alone* (`FORMS`,
  `structure.rs:2208`). Of the crate's lines outside that root, 5,414
  are the rules of tokens, the table and decided holes (`tokens.rs`,
  `table.rs`, `decided.rs`, `closure.rs`, `hypothesis.rs` and four
  more), which call one another freely. The end state moves the root to
  `features/` (§5).

**R4. A shared module is syntax plumbing, and says why.** It reads the
syntax, the scope and the holes. It owns no question, no action and no
choice, and names no role of the library.
- *The test holds* the list and the reasons (`Apart::shared`).
- *It can hold* that a shared module defines no `impl Action`,
  `impl Question` or `impl Choice`. That would have refused `AsWritten`
  in `forms/mod.rs:501` and `Defaulted` in `entries.rs:881`.

**R5. What is not known is waited on.** A rule reads a head and waits
for it. Where the language gives a default for what nothing tells, the
rule reads with `known_by::<K>` (`reads.md`, being built), and goes on
from "not known" at the stage of `K`. No rule reads an absence any other
way.
- *The test can hold* a list, as `AS_IT_STANDS` does
  (`structure.rs:2047`): the files that call `settled_value` or
  `hole_as_it_stands`. The list holds the language's own absences, a
  default and LUS2002. Today it would hold three reads of
  `settled_value` (`forms/mod.rs:555`, `decided.rs:454`, `unify.rs:464`)
  and three files that call `hole_as_it_stands` (`entries.rs:787`,
  `holes.rs`, `tokens.rs`).

**R6. The order among stages comes from one list in one place.** The
stages are an enum, `Way`, whose order is the language's order, in
`ways.rs`. A choice and a fallback take their stage from it
(`const STAGE: Stage = Way::Tokens.stage()`). Two kinds cannot have one
stage, since two variants are two numbers, and adding one renumbers the
rest.
- *The types hold* it once every stage is a variant.
- *The test holds* that `Stage(` is written in no file of the crate but
  `ways.rs`.
- Today ten stage numbers are written in eight files (`forms/mod.rs:517`,
  `tokens.rs:152` and `:156`, `decided.rs:94`, `table.rs:65`,
  `hypothesis.rs:46`, `unify.rs:222`, `roles.rs:504` and `:508`,
  `entries.rs:68`). The listing refuses two kinds at one stage, but only
  when a machine starts. fe873575 moved `DEFAULT` to stage 10, where
  0807aba5 had put `SAID`. Both compiled, and every block then stopped
  (`reads.md`, What was found).

**R7. A role of the library is named by the feature that owns it.**
`library.md` says no rule names a definition of the library: it names a
role. The feature that owns the section a role links to is the one that
writes it.
- *The test can hold* a table of roles and owners: `Role::Content` only
  in memory, `Role::NaturalOf` only in numbers. Today `Role::Content`
  stands in `entries.rs:733` and the views in `forms/mod.rs:464`. An
  entry the test still allows is listed with the task that removes it,
  as the checker's crossings are listed.

## 2. The checker against those rules

The checker is the better model. Its dispatch is right, and it has hubs
of its own.

**Where it follows them.**
- R1: `Infer`, `Check` and `Count` are owned by `Typing`, and their
  subject is the form of the term (`questions.rs:82`–`:108`). Each
  feature answers its own forms (`lib.rs:293`–`:361`). A form with no
  rule is refused by `typing::unread`, and `Check` falls back to
  `check_by_type` (`lib.rs:272`–`:273`). This is the engine's precision
  doing the work. It is the pattern this design copies.
- R2: a rule places each part and answers through `answers::answer`. The
  analyses take their share at one joint (`answers.rs`, the header).
- R3 and R4: held by `FEATURES` (`structure.rs:2149`), four shared
  modules, each with its reason.
- R6: the checker has no choices, so no stages.

**Where it departs.**
- *Six crossings are listed* (`structure.rs:2179`–`:2205`): functions
  and matches run `typing::check_by_type` as the last step of their
  `Check`; functions and uses run `typing::kind_of`; block runs
  `copies::own_copy`; uses runs `properties::needs_tag`. The first two
  are the default rule run inside another's rule. `needs_tag` is a
  property of a type, which the checker asks everywhere else.
- *Questions owned by a feature they are not declared in.* `KindAt` is
  declared in `features/functions.rs:197` and owned by `Typing`, and the
  elaborator answers it. `FaultMet` is declared in `features/uses.rs:2633`
  and owned by `Typing`.
- *`typing.rs` is a hub of reads.* It exports `played_at` (`:426`, what
  a head plays), `instance_slot` (`:350`) and `binder_slot` (`:317`, the
  table of instances), `type_former` (`:275`) and `value_at` (`:68`). The
  elaborator runs them (`played_at` eight times in `roles.rs`). They are
  reads, so they are allowed, but the table's reads and the roles'
  reads sit in the feature of typing.
- *Evaluation knows every construct.* `evaluate.rs` matches on 49 forms.
  Memory's values are in `cells.rs` and the numbers' in
  `number_values.rs`, beside it, not in `features/memory/` or
  `features/numbers.rs`. No test looks at these files. This is the same
  hub as `met`, one level down. The kernel of today has an answer to it,
  a table of each extension's rules joined when the compiler is built
  (`architecture.md`, "The rules have an engine and extensions"). It is
  outside this design: evaluation is a computation inside a run, and a
  question for each step would cost a run for each node it opens.

## 3. The elaborator's features

The core is the language of `theory.md` and `syntax.md` written from the
source. The extensions are the other chapters. Each feature lists its
sections, its forms (`NodeKind`, and the reading where it matters), the
classes of type it owns, what it answers and what it asks. "Elaborate"
is the action of a node (§4).

**A class** is what the head of a type is, read once by one classifier,
`class_of`. It is `played_at` (`typing.rs:426`) made whole, and it
moves out of `typing.rs` to the checker's reads. Its classes are the
sort, a function type, a tuple type, a some-type, each role of a type
(`Natural`, `Integer`, `Content`, `List`, `Pointer`, `Equal`…), a word,
a part, a rational, a float, an array, any other former, and a head
that is a variable or a stuck call. Each class is a kind, and each kind
has one owner. This is Coq's `cl_typ` (§10).

### The core

| Feature | Sections | Forms; classes | Answers | Asks |
|---|---|---|---|---|
| **meeting** | the meet of S3 in general; S4, no type expected | — | `Meet` (its rule reads both types and dispatches); `MeetAt` for any class (as written); `Enter` for any class (the type itself) | the checker's type of a term (`type_written`); `class_of`; the comparison in place; `MeetAt`, `Mismatch` |
| **left out** | `syntax.md` Application: What is left out, A proposition left out, Defaults, Unification (the order), Holes | the hole `_` | `Find` (posts the ways of the one list); `Default`, the last way | each way's choice, in the order of `Way` |
| **functions** | `syntax.md` Functions, Lambdas; `theory.md` Where marks are written (kinds); `values.md` A name standing unapplied; `syntax.md` A written log | `Function` and `Marked` as signature and as value, `Lambda`, a lambda's patterned body; the class of a function type | `Elaborate` of its forms; `FindKind`; the checker's `KindAt`; `Mismatch` at a function type | the parts' holes; `Find` for the arguments the wrapper leaves out (the table, tokens) |
| **blocks** | `syntax.md` Blocks (Writes, Bindings, A call that is no term, Patterns in a binding), Where paths meet; `values.md` Hoisting | `Block` as value, rest and end; a block with no value | `Elaborate` of its forms; what a statement binds in front of itself (S6) | the checker's rule 6 of a callee's type (`actions.rs`); the meeting of tokens at a join |
| **calls** | `syntax.md` Application (The callee), Constructors, A constructor with its type; `memory.md` Records (a field) | `Operand` and its postfixes, `Constructor`, `UnnamedConstructor` | `Elaborate` of its forms | `Enter` (a constructor checks); `Place` for a path that reads memory |
| **mentions** | `syntax.md` Definitions (names), Modules and visibility | `Name`, `SelfValue`, `Sort` | `Elaborate` of its forms | — |
| **types** | `syntax.md` Inductive types, Some value of a type, Parameters left out | `Type` as signature, `ConstructorDeclaration`, `SelfType`; the class of a some-type | `Elaborate` of its forms; `Enter` and `MeetAt` at a some-type (the full type; packed) | — |
| **tuples** | `syntax.md` Tuple types | `Binders`, `Tuple`; the class of a tuple type | `Elaborate` of its forms; a tuple's own type where nothing tells it (a fallback of `Way::OwnType`) | — |
| **matches** | `syntax.md` `match` | `Match` as value and as end | `Elaborate` of its forms | the checker's `branching`; the meeting of tokens at a join |

What stays outside the features is what reads and drives, as the
checker's crate-level modules do: `holes.rs` (descriptions, names beside
the type), `unify.rs` and `rename.rs` (unification and the read-back),
`block.rs` (members and the try), `frame.rs`, `paths.rs`, `marks.rs`,
`attributes.rs`, `termination.rs` (S7, found by the try), `faults.rs`,
`proposed.rs`, `said.rs`, `measure.rs`, `readable.rs`, `runs.rs`, and
`ways.rs`, the one list.

### The extensions

| Feature | Sections | Forms; classes | Answers | Asks |
|---|---|---|---|---|
| **numbers** | `values.md` Literals (Numbers, Integers, Floats, Parts and rationals), Operators: Numbers, Propositions over numbers; the roles of the number systems and the views | `Number`, `Float`; the classes `Natural`, `Integer`, a word, a part, a rational, a float | `Elaborate` of its forms; `MeetAt` at `Natural` and `Integer` (a word by its view); a literal's type where nothing tells it (`Way::LiteralType`) | the table's `InstanceAt` (`convert`); `Find` for a fit left out |
| **literals** | `values.md` Lists and arrays, Strings | `List`, `[e; n]` (`Array`), `String`; the class `List` | `Elaborate` of its forms | `Enter` (a literal checks) |
| **operators** | `values.md` Operators; `tokens.md` Operators | `Comparison`, `Sum`, `Product` | `Elaborate` of its forms | the table's `InstanceAt`; numbers' type where nothing tells it |
| **table** | `tokens.md` Traits and instances | — | `InstanceAt` (the instance at a slot); `FromTable`, a way; an instance a member states | — |
| **tokens** | `tokens.md` The search for tokens; `syntax.md` Where paths meet (tokens, logs) | — | `TokenAsked`, `FromTokens` and `FromFacts`, ways; the meeting of tokens at a join | the scope's tracked values (a read) |
| **proofs** | `proofs.md` Decided holes, Decided arithmetic, Decided equality, No size, `Valid`, Depth, `Splits`, `Objective`, `Capturable`; `syntax.md` A proposition left out (the hypothesis) | — | `Decide`, `NotProved` and `FromHypothesis`, ways | the checker's `goal_read`; `luminus_decide` (a crate, run as a call) |
| **casts** | `proofs.md` Equal types; `theory.md` Conversion and equality (`cast`, `ap`) | — | `Mismatch` for any class (the cast) | `Find` for each equation, a hole left out of `Equal` type, which proofs decide |
| **memory** | `memory.md` (A cell and its content, Paths, A local with an address, Records, Arrays, An index, Views); `syntax.md` Writes, A `match` on an address | the classes `Content`, `Array`, `Pointer` | `Enter` and `MeetAt` at `Content` (`T` and `.Initialized`); `Enter` at `Array` (a list's contents); `Mismatch` at `Content` (`contents(items)`); `Place` (E7) | tokens' search for an access |
| **loops** | `values.md` `loop` | `Loop`, its `End` | `Elaborate` of its forms | the meeting of tokens at a join |
| **constants** | `values.md` Constants and keys | `constant e` | `Elaborate` of its form | the checker's computation (`compile_time.rs`) |
| **concurrency** | `concurrency.md` | none yet | none yet | — |

E9 (compilation, errors, roles) stays crate-level: `faults.rs`,
`said.rs`, `attributes.rs`.

**The shared modules** (`features/`), each with its reason:
- `mod.rs`: what a form reads of its hole and writes into it: where its
  node stands, the type expected (asking `Enter`), a hole for each part,
  the end `written` (posting `Meet`), a node written as it stands.
- `entries.rs`: the one loop of S1, which places the entries of a call,
  a constructor, a tuple and a pattern on the binders of a callee. It is
  Lean's `ElabAppArgs`. It keeps the placing and nothing else (§5).
- `names.rs`: what a name written at a node stands for.
- `joins.rs`: the join point, which functions, matches, loops and blocks
  are written over.
- `patterns.rs`: the decision tree, which a `match`, a binding by a
  pattern and a lambda's patterned parameter are written by.

## 4. The questions

**How a question finds its owner.** Two steps, both the engine's.
1. *By its type.* Each question, action and choice names one feature,
   `Owner`. Only that feature gives it a rule for `Any`, its default.
2. *By its subject.* A question names a kind, `subject()`. Each kind
   names one feature. That feature gives the rule for that kind, and the
   engine takes it over the default (`Of<K>` is more precise than `Any`).
   Two rules for one kind do not compile (`once`).

So the owner of a subject is found by a lookup of its kind, in the
listing. No rule decides who answers.

**The subject must be in the datum.** A subject is read when the action
is posted, before anything waits. So a dispatch by what a type is takes
two runs: one reads the type, then posts the action whose subject is the
class. `Meet` is the first, `MeetAt` and `Mismatch` the second.

| Question | Kind | Posted or asked by | Subject | Owner and its default | Rules for subjects |
|---|---|---|---|---|---|
| `Elaborate` | action, exists | the making of a node's hole | the form: its kind and how it is read | the core (`Forms`): refused as unwritten | each feature, for its forms |
| `Enter` | question | `expected`, for a form that checks | the class of the type expected | meeting: the type itself | memory: `Content(T)` gives `T`, `Array` gives the list it holds; types: a some-type gives its full type |
| `Meet` | action | `written`, for a node read where a type is expected, with a type of its own or one `Enter` changed | none | meeting: reads both heads under `known_by`; written as it is where either is not known; else posts `MeetAt` or `Mismatch`, or writes it as it is | — |
| `MeetAt` | action | meeting, where the two classes differ | the class expected | meeting: written as it is (the check says LUS2001) | numbers at `Natural`, `Integer`; memory at `Content`; types at a some-type |
| `Mismatch` | action | meeting, where the classes are one and the comparison in place finds an argument that differs, with no hole met | the class expected at the first difference | casts: the cast along each equation, where one former is applied; else written as it is | functions at a function type (the lambda over the expected binders); memory at `Content` (`contents(items)`) |
| `Find` | action | the checker's question of a hole left out, asked at a type (`holes.rs`, `hole_typed`) | none | left out: posts each way, in the order of `Way` | — |
| the ways | choices, exist | `Find` | none | tokens (`TokenAsked`, `FromTokens`, `FromFacts`), proofs (`Decide`, `NotProved`, `FromHypothesis`), table (`FromTable`), unification (`Taught`), numbers (`LiteralType`), tuples (`OwnType`), left out (`Default`) | — |
| `FindKind` | action, exists | a function type with no mark | none | functions | — |
| `InstanceAt` | question | operators, numbers, the `FromTable` way | none | table | — |
| `Place` | action | calls, for a path whose step reads memory | none | memory | — |

**Who answers where two could.**
- *A class and a cast cannot meet.* `MeetAt` runs only where the two
  heads are of different classes, and `Mismatch` only where they are of
  one. So `u64` at `Natural` is numbers', `T` at `Content(T)` is
  memory's, and `Vector(T, a)` at `Vector(T, b)` is casts'.
- *Unification comes first*, as the language says. Where a head is a
  hole at the meeting's stage, the node is written as it is, and
  unification decides. The comparison in place finds a difference only
  with no hole met. `proofs.md` says the cast is made "once both types
  are fully known".
- *Two sections that touch one class*: the class has one owner, and that
  owner asks for what it needs. A name standing unapplied and a written
  log are both a lambda over the binders of the type expected, whose
  call leaves out what the source does not give. Functions writes the
  lambda. The table and the tokens find what is left out, through
  `Find`, as for any call.
- *The ways of a hole left out* are not a partition of types: one value,
  a judgment and a slot of the table can be one type. The language gives
  them an order instead, and `Way` is that order.
- *A literal at a role*: the form checks, so it asks `Enter` first. `5`
  where `Content(u64)` is expected is read at `u64`, then meets
  `Content(u64)`, and memory writes `.Initialized(5)`. The form knows
  nothing of memory.

**A question no feature owns yet answers the value as it is written.**
That is the default of `MeetAt` and `Mismatch`. `Enter`'s default is the
type itself. The checker's check of the node then says what is wrong,
LUS2001 where the types differ. So a rule not written yet fails as the
language says it fails, and nothing is refused by name.

## 5. What leaves the shared modules

From `forms/mod.rs`:
- the view of a word (`met`, `:432`; `view_written`, `:479`) goes to
  numbers, as its `MeetAt` rule;
- `AsWritten`, `Meeting`, `MEETING` and `as_written_taken` (`:501`–`:560`)
  go: `known_by` replaces them;
- the ways listed under `Forms` (`listed`, `:181`: tokens, defaults,
  the table, decided holes, hypotheses) go to the listing of their own
  features;
- `has_a_type_of_its_own` (`:596`) goes: each form says at `written`
  whether it checks or infers, as `concepts.md` §3 says;
- `written_by` (`:572`) goes to blocks: "a block with no statement only
  groups" is `values.md` Hoisting;
- `NodeForm::kind` (`:121`) names each feature's kind of form. It
  becomes a type generic in the syntax's kind and reading,
  `Form<KIND, READ>`, and each feature writes `impl Kind for
  Form<…> { type Owner = … }` in its own file. Then the map from the
  syntax to a kind names no feature.

From `forms/entries.rs`:
- `content_argument` (`:726`) and its reads of the syntax go to memory,
  as its `Enter` and `MeetAt` rules at `Content`;
- `Defaulted`, `DEFAULT` and `default_required` (`:68`, `:881`, `:922`)
  go to left out;
- the posting of `table_item` and `defaulted` at each binder
  (`:512`, `:544`) goes to `Find`, which posts every way for every hole
  left out;
- the some-type refused at `:529` becomes types' `MeetAt`.

From `holes.rs`: the posting of the token, the decided hole and the
hypothesis in `hole_typed` (`:1362`–`:1374`) goes to `Find`.

From `forms/roles.rs`: number and float go to numbers, with
`LiteralType`; list and `[e; n]` go to literals; `OwnType` goes to
tuples.

**The structure test at the end.**

```rust
/// The elaborator's features (`luminus_elaboration`, `features/mod.rs`).
const ELABORATION: Apart = Apart {
    root: "luminus_elaboration/src/features/",
    path: "features",
    shared: &[
        ("mod", "what a form reads of its hole and writes into it: where its node \
                 stands, the type expected, a hole for each part, the end of every form"),
        ("entries", "the one loop that places the entries of a call, a constructor, \
                     a tuple and a pattern on the binders of a callee"),
        ("names", "what a name written at a node stands for, and the mention there of \
                   the member it finds"),
        ("joins", "the join point, which functions, matches, loops and blocks are \
                   written over"),
        ("patterns", "the decision tree, which a `match`, a binding by a pattern and a \
                      lambda's patterned parameter are written by"),
    ],
    analyses: &[],
    joints: &[],
    crossings: &[],
};
```

Beside it, six tests, one for each of R1, R2, R4 (no rule in a shared
module), R5, R6 and R7, each a scan of the text as the tests there are.
Each starts with the places that break it today listed, each with the
task that removes it. The list shrinks to nothing.

## 6. The meet, as a rule's writer sees it

**Before** (`forms/mod.rs`), abridged. One function holds the word's view
for every form, and memory's rule sits in a call's loop:

```rust
fn met(..) -> Result<Term, Refusal> {
    post(world.as_written(hole, at.scope, term)).await;   // a choice at every node
    let Ok(Some(found)) = type_written(own, checker).await else { return Ok(term) };
    let signed = match played_at(own, found, checker).await? {
        Played::Number(NumberType::Fixed { signed, .. }) => Some(signed),
        Played::Number(NumberType::Open) => None,
        _ => return Ok(term),
    };
    let view = match (played_at(asked, expected, checker).await?, signed) {
        (Played::Number(NumberType::Natural(_)), Some(true)) => return Ok(term),
        (Played::Number(NumberType::Natural(_)), _) => Role::NaturalOf,
        (Played::Number(NumberType::Integer { .. }), _) => Role::IntegerOf,
        _ => return Ok(term),
    };
    view_written((at, acting), (term, view), world).await
}

// entries.rs, inside the loop over a call's binders only:
Some(Given::Node(node)) if contents.read(world)[index] => {
    content_argument((at, acting), node, world).await?   // reads `Expression::Number`, …
}
```

**After.** The end of every form (`features/mod.rs`, shared):

```rust
pub(crate) fn written(at, term, meets: Meets, acting, world) -> Result<(), Refusal> {
    let hole = at.decided_hole(world)?;
    match (at.type_, meets) {
        (Some(expected), Meets::ByItsType) => post(world.meet(hole, at.scope, term, expected)).await,
        _ => written_as_it_stands(acting, hole, at.scope, term, world).await,
    }
    Ok(())
}
```

The owner of the meet (`features/meeting.rs`):

```rust
#[waits]
fn meet(action: Meet, acting: Acting, world: &Elaborating<'_>) -> Result<(), Refusal> {
    let meeting = world.meeting(action);
    // A head not known at the meeting's stage is unification's: the node is
    // written as it is.
    let Some(classes) = known_by::<Meeting>(acting, classes_of(meeting, world)).await.transpose()?
    else {
        return written_as_it_stands(acting, meeting.hole, meeting.scope, meeting.term, world).await;
    };
    if classes.own != classes.expected {
        post(world.meet_at(action, classes.expected)).await;        // its owner writes the layer
    } else if let Some(at) = differs(meeting, world).await? {       // compared in place, no hole
        post(world.mismatch(action, at)).await;                    // what failed finds the owner
    } else {
        written_as_it_stands(acting, meeting.hole, meeting.scope, meeting.term, world).await?;
    }
    Ok(())
}
```

Numbers (`features/numbers.rs`), its own file only:

```rust
impl Kind for ClassOf<NATURAL> { type Owner = Numbers; }
impl Kind for ClassOf<INTEGER> { type Owner = Numbers; }
// listed: .perform_for::<ClassOf<NATURAL>, _, _, _>(viewed).perform_for::<ClassOf<INTEGER>, _, _, _>(viewed)

/// A word where a number system is expected is read by its view
/// (`values.md`, Numbers); a signed word at the `Natural` is not.
fn viewed(action: MeetAt, acting, world) -> Result<(), Refusal> {
    let meeting = world.meeting_at(action);
    match view_of(meeting.own, meeting.expected) {
        Some(view) => role_applied_into(acting, meeting, view, world).await,
        None => written_as_it_stands(acting, meeting.hole, meeting.scope, meeting.term, world).await,
    }
}
```

Memory (`features/memory/contents.rs`), its own file only:

```rust
// listed: .answer_for::<ClassOf<CONTENT>, _, _, _>(entered)
//         .perform_for::<ClassOf<CONTENT>, _, _, _>(initialized)
//         .perform_for::<ClassOf<CONTENT>, _, _, _>(contents)   // for `Mismatch`

/// A form that checks where `Content(T)` is expected is read at `T`.
fn entered(question: Enter, world) -> Result<Value, Refusal> { content_of(question, world).await }

/// A `T` where `Content(T)` is expected is its `.Initialized` (`memory.md`).
fn initialized(action: MeetAt, acting, world) -> Result<(), Refusal> {
    let meeting = world.meeting_at(action);
    constructor_into(acting, meeting, Role::Content, INITIALIZED, world).await
}
```

Casts (`features/casts.rs`), the owner of `Mismatch`:

```rust
/// `A` where `F(…)` is expected, one former at both heads and arguments
/// that differ: cast along each, left to right (`proofs.md`, Equal types).
/// Each equation is a hole left out of `Equal` type, which the ways find.
fn cast(action: Mismatch, acting, world) -> Result<(), Refusal> { … }
```

No file of numbers names memory, and no file of memory names numbers.
`written` names neither.

**Adding an extension's rule.** The some-type is packed where it is
expected (`syntax.md`, Some value of a type). Its writer touches:
- `features/types.rs` alone, for the rule: `impl Kind for
  ClassOf<SOME_TYPE>`, an `Enter` rule (the full type) and a `MeetAt`
  rule (the pack);
- the classifier, one line, only if the some-type is not yet a class.

A new extension, such as concurrency's invariants, touches:
- its own folder, `features/concurrency/`;
- one line in the listing, as a new checker feature does;
- the classifier, for a class of its own;
- `ways.rs`, one variant, only if it finds a hole left out.

Those three lines are shared by design. They are the vocabulary of
classes, the order of the ways, and the list of features. Each is one
place.

## 7. Cost

**Measured** at dcc11181. The library was checked in the engine's order
with `LUMINUS_MEASURE`, the sum over its statements' lines. Then a probe
posted one more action at the point where `met` posts `AsWritten`, a
node with a type of its own read where a type is expected. The action's
subject was a kind of its own, so its rule was found by subject. Its rule
did nothing. The probe was reverted.

| | Before | With an action at every meeting |
|---|---|---|
| steps | 5,121,367 | 5,162,178 (+40,811, +0.80%) |
| barrier decisions | 65,022 | 65,021 |
| instructions in the runs | 254.65×10⁹ | 255.41×10⁹ (+0.30%) |
| blocks that stand | 870 of 1,175 | 870 of 1,175 |

The probe's rule ran 20,959 times. That count includes the runs that
explain refused blocks, so a dispatch costs about two steps at most.

**What this design adds.** `Meet` is that action, so +0.8% of steps.
`MeetAt` and `Mismatch` are a second run only where the classes differ,
or where one class compares unequal with no hole. That is a part of the
meetings, not counted here. `Enter` is a question, asked by a form that
checks where the class expected is no plain former. It is of the same
order.

**What `known_by` takes away.** At f5a97a8a, `AsWritten` cost 16,783 of
56,663 barrier decisions, and only 277 of its reads waited (`reads.md`).
With the frame, a head known in propagation costs no decision. So a
meeting pays for its default only where a type is still open at the
meeting's stage.

**What is still open.** The meet reads the type expected of every
meeting, where today it reads it only for a word. Cause 9's note says
that wait cost 45% more where it was tried. The frame bounds the wait at
the meeting's stage, but the wait is there until a barrier comes. It is
measured first when task 1 is built, as `reads.md` says.

The question per node is no new kind of cost: every node is already an
action (`Elaborate`). Per-node questions are never shared, so the engine's
memo saves nothing on them. That is why the meet dispatches only after
reading, and costs one run where nothing is owned.

## 8. How the work in flight fits

- **`known_by` (A, building; `build/known-by`, 19d14854).** The meeting
  is its first user. `Meeting` is a `Fallback` whose stage is
  `Way::Meeting`. A changes `met` in `forms/mod.rs`, so the move of
  files (§9) waits for A to land.
- **The read-back whole (R, running; `rename.rs`, the checker's
  `match`).** R stays where it is: `rename.rs` is crate-level, and the
  checker's `match` is the checker's feature. The cast writes `cast`
  terms, and a hole solved with a value that holds one needs R's
  write-back of a cast (`Unwritable`, `concepts.md` §2 R). So the cast
  part of task 1 lands after R writes casts back.
- **Names beside the type (landed, 96d129a9 to dcc11181).** `written_type`,
  `binders_written`, `Stands::Said` and `say` read the syntax of a
  binder. They stay in `holes.rs`, plumbing that entries, tuples,
  patterns and functions read. Nothing moves.

## 9. The migration

**Step 0, the move, once A has landed.** One commit, mechanical:
- `forms/` becomes `features/`, each file moved whole;
- the extensions' files move whole into their features: `tokens.rs` and
  `table.rs`; `decided.rs`, `one_value.rs`, `cases.rs`, `closure.rs`,
  `facts_applied.rs`, `views.rs` and `hypothesis.rs` into
  `features/proofs/`; `roles.rs` whole into numbers for now;
- each action names the feature of its file as its owner, and is listed
  under it;
- the ten stage numbers become `Way`, in their order of today;
- the structure test's root becomes `features/`, with the new tests and
  their lists of today's exceptions.

No rule changes, so the count does not move. Git follows a whole-file
move, so history stays and a branch that edits a moved file rebases.

**Then the tasks of `concepts.md`, each moving its own part as its
work.** The parts that leave the hubs are not moved as they are: each is
written again as the rule of its owner (`content_argument` becomes two
rules of memory). So moving them first would be done twice.

| Task | Its feature | What leaves a hub |
|---|---|---|
| 1. S3 the meet | meeting; numbers, memory, types, casts, functions | `met`, `AsWritten`, `content_argument`; the cast after R |
| 2. S4 no type expected | meeting, tuples | `OwnType` becomes a fallback; `Stands::Within` |
| 3. S6 in front of the statement | blocks (split out of functions) | `written_by` |
| 4. R the read-back | crate-level, the checker's `match` | `MATCH_RESHAPED`, `MATCH_REFINED` |
| 5. S2 what is left out | left out | the posting in `entries.rs` and `hole_typed` |
| 6. E2 operators | operators, table | — |
| 7. E6 tokens | tokens | — |
| 8. E7 places | memory (`places.rs`) | the postfix loop hands a path to `Place` |
| 9. E3 loops | loops | — |
| 10. S5 patterns | matches, `patterns.rs` | — |
| 11. S7 termination | crate-level | — |
| 12. E4 constants | constants | — |
| 13. E5 the deciders | proofs | — |

**Side by side.** After step 0, a task touches its feature's folder, and
these can be written at once: tokens (7), proofs (13), loops (9),
termination (11), constants (12), and places (8) once task 1 has written
the `Content` class. They meet in four shared places, each named:
- `features/mod.rs`, which tasks 1 and 2 change;
- `entries.rs`, which tasks 1 and 5 change;
- `ways.rs`, which task 5 and any new way change;
- the classifier, which tasks 1 and 8 change.

A feature also needs the questions it asks to exist. Casts ask `Find` of
an `Equal` hole, which proofs answer today, so that one is met already.

**Whether moving first pays.** It does, for the whole-file move. Today
the rules of tokens, proofs and the table are outside the structure
test, and each task chose where its code went: that is how the hubs
grew. After step 0 every task is held to R1 to R7 from its first commit,
for one mechanical commit. Splitting files first does not pay, for the
reason above.

## 10. What established elaborators do

A sub-agent fetched these files at their default branches on
2026-11-26 and quoted them with lines: Lean 4 at 3740f8b5, Agda at
734425281, Rocq at eaf2ee56. I read its report and its quotes, not the
files. What it did not read is marked.

- **Lean 4.** An elaborator is registered per syntax kind
  (`@[builtin_term_elab]`, a `KeyedDeclsAttribute`,
  `Elab/Term/TermElabM.lean:640`, `:658`). Several may share a kind. The
  newest is tried first, and one that throws `unsupportedSyntax` passes
  to the next, the state restored (`:1726`–`:1740`). `ensureHasType`
  unifies first and calls `mkCoe` only where that fails (`:1361`–`:1367`).
  `mkCoe` searches the instance `CoeT α a β` (`Meta/Coe.lean:77`–`:90`),
  which any library declares (`Init/Coe.lean:247`–`:259`). Where the
  search is stuck on a metavariable it answers `.undef`, and the
  coercion is postponed as a pending metavariable that keeps the whole
  question (`TermElabM.lean:1334`–`:1337`). The order of what is retried
  is one `else if` chain in one function (`SyntheticMVars.lean:639`–`:672`):
  resume, resume without postponing, defaults, then report. Default
  instances carry a number each, on each declaration
  (`Meta/Instances.lean:472`–`:519`): the numbers this design removes. How
  instance resolution orders candidates was not read.
- **Agda.** `checkExpr'` is one closed `case` on the expression
  (`Rules/Term.hs:1282`–`:1400`), and inference is apart (`inferExpr'`,
  `:1694`). `coerce` inserts hidden arguments and size subtyping only
  (`Conversion.hs:1329`–`:1334`). A blocked check is postponed with its
  blocker. An instance goal is a constraint that keeps its narrowed
  candidates when it waits (`InstanceArguments.hs:385`–`:412`).
- **Rocq.** A coercion is found by the pair of classes of its source and
  its target, `cl_typ` (`coercionops.ml:25`–`:31`, `:261`–`:295`): the sort,
  a function, a section variable, a constant, an inductive, a
  projection. The class is the head after reduction (`:173`–`:191`).
  `inh_conv_coerce_to_fail` unifies first, then looks up the path, then
  the hooks plugins register (`coercion.ml:691`–`:757`, `:549`–`:568`).
  `pretype` is a record of one function per form, which a variant
  overrides by field (`pretyping.ml:615`–`:686`). How a path is added to
  the graph, and the registry of `GGenarg`, were not read.

**What this design takes from them.**
- Dispatch per form, as all three do. The engine adds what Lean does by
  hand with `unsupportedSyntax`: the more precise rule first, and two
  for one key refused.
- Unify first, coerce where that fails, as Lean and Rocq do. Here,
  "fails" is read without a conflict: classes that differ, or a
  comparison in place with no hole.
- Rocq's classes as the key of a coercion. Rocq keys by the pair of
  classes. This design keys by the class expected alone, and the owner
  reads the other side, because a subject is one kind and the engine's
  patterns have no wildcard inside a pair.
- Lean's one chain for the order of retries, as `Way`. Not Lean's
  numbers on each default.
- Lean's coercions live with what they are about, as instances of a
  library. Here they live with the section of the language that states
  them. The language has no coercion a program declares.

## 11. For the user to decide

1. **The meet as a run of its own** (proposed), at +0.8% steps measured.
   The other way classifies both types inside `written` and posts only
   where the classes differ. That saves the 0.8%, but the shared module
   then holds the reads of S3, which is the hub this design takes apart.
2. **The key of a coercion.** The class expected alone (proposed), or
   the pair of classes, as Rocq does. The pair needs a pattern with a
   wildcard in the engine (`Of<(K, _)>`), a change of `rule_of` in
   `rules/DRules.v` and of its proofs.
3. **Step 0 once A lands** (proposed), or no move, with each task
   placing its files under `features/` as it goes. Without step 0 the
   structure test holds only what has moved.

## 12. What in the premise does not hold

- **"Runs them in parallel."** Blocks run on several threads
  (`luminus_cli/src/parallel.rs`, `in_order`). Inside a block one task
  steps at a time. Threads inside a block are designed
  (`waiting-and-threads.md`) and not built. What rules that stand apart
  buy inside a block today is an answer the same in every order, and
  answers shared through the engine, not speed.
- **"Should be a question."** In this engine a question cannot act. The
  meet makes holes (the binders the view leaves out, a cast's
  equations), so it is an action. An action also has one owner by its
  subject (`perform_for`), so the principle holds; the engine's word for
  it is an action.
- **"Files stay isolated, so work goes side by side without
  dependencies."** Side by side, yes, after step 0. Without dependencies,
  no. A feature that asks another's question needs the question to
  exist, and four places stay shared by design (§9).
- **"Stage numbers by hand in nine files, and two changes collided
  silently."** Ten numbers in eight files. The collision was silent when
  it compiled and when it was read. It was not silent when it ran: every
  block stopped at once with "two kinds of choice at stage 10".
- **"The checker is the better model."** For its dispatch, yes. It has
  hubs of its own (§2): the reads of the table and of roles in
  `typing.rs`, evaluation that knows every construct, two questions
  declared in one feature and owned by another, and six crossings.
- **`concepts.md` §6 said to fill the funnel, not move files.** This
  design keeps the funnel, `written`, as the one place a value meets its
  type. What it moves out of the funnel is the rules, to their owners.
  Lean does the same: `ensureHasType` is one function, and the
  coercions are instances elsewhere. The cost §6 gave for moving files
  (history, the structure test) does not hold for a whole-file move.
