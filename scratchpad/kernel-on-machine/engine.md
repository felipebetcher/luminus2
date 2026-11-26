# The engine: one design

This is the design of the rule engine the checker and the elaborator run
on: the traits a language implements, the verbs a rule awaits, what the
engine keeps, and how it steps. It is built at once, from its model,
`../proof/Engine.v`, which the Rust follows definition by definition.
`RUST.md` is the plan of building it.

The engine must give every program the same verdict and the same frozen
terms in every order it runs its rules. That holds where each rule only
tells, reads by threshold, and decides at a barrier
(`../proof/NECESSARY.md`). The design makes those three the only things
a rule can write.

## What this rests on

- `../proof/Engine.v`, the model: the relation the statements are about,
  the evaluator the search runs by extraction, and the reference the Rust
  follows. Its notes on what the Rust keeps are this design's;
- `../proof/EngineStatements.v` and `../proof/NECESSARY.md`: what is
  proved of the model, and what rests on the search;
- `../proof/fixpoint/FINDINGS.md`: the causes the design closes;
- `../proof/search/README.md`: the search, its programs, and what it
  covers;
- `scratchpad/engine-prototype/README.md` on
  `origin/explore/engine-prototype` (acce90bf), which measured the reads,
  the heads of a class and the order by structure on the library;
- in `design.md` on `origin/explore/one-store`: Holes, Questions and
  actions, Instants, Order, Faults, The names, and the order of the work,
  whose step 8.3 builds this engine;
- the code at `explore/one-store`, counted for sections 3 and 12.

Recalled, not read again: LVars and LVish (Kuper, Newton et al., FHPC
2013, POPL 2014), Hydro's `NoOrder` collections and `NonDet` token,
Salsa's tracked structs and Nominal Adapton (Hammer et al., OOPSLA
2015), egg and egglog (Willsey et al., POPL 2021; Zhang et al., PLDI
2023), Statix's "Knowing When to Ask" (Rouvoet et al., OOPSLA 2020), Oz's
computation spaces (Schulte), de Kleer's ATMS (1986), provenance
semirings (Green, Karvounarakis, Tannen, PODS 2007), Huet's imitation.

## What depends on the order, and what does not

The engine runs rules in whatever order suits it. The program's answer
must not change with that order. This section says why it does not.

Take `x = 5; y: u64 = x;` in code that runs. The literal `5` has a type
nobody has said yet: a hole, `?t`. Checking `y: u64 = x` says `?t` is
`u64`. The language's rule (`language/values.md`): a literal whose type
nothing gives is "cannot infer" (LUS2002) in code that runs, and a
`Natural` where nothing runs.

**Propagation only adds.** Checking the first statement adds "`x` has
type `?t`". Checking the second adds "`?t` is `u64`". Neither takes
anything back, and neither asks what is missing. Whichever runs first,
the store ends with both. This is the LVars result (Kuper and Newton,
FHPC 2013): rules that only add, and read only "is this at least that",
reach one final state in every order. Propagation needs no order at all.

**A decision reads that something was not said.** "`?t` was given no
type, so it is LUS2002", or, where nothing runs, "so it is `Natural`".
"No instance but this one fits, so take it." "Nothing else decided this
hole, so try the default." Each reads an absence, and an absence can
end: if the engine read "`?t` has no type" right after the first
statement, before the second, it would refuse a good program, or take
`Natural` and then conflict with `u64`, in that order only. So a
decision is taken only at a barrier: when propagation can add nothing
more inside the definition. By then `?t` is `u64`, and the decision
never comes up. Without the second statement, the barrier finds `?t`
open, and the decision is the same in every order, because the barrier's
state is.

A barrier comes where a block's try is stable: nothing in it can move,
and nothing outside can still tell what it waits on. There the engine
takes one decision, the first that applies (`design.md`, Instants): the
least choice opens its trial; else the facts read whole and the holes'
settled values are frozen; else a decider still waiting answers "not
proved"; else the stuck spaces at the least place are refused.

**Two decisions at one barrier.** The engine takes one at a time, the
least first, and lets propagation run before the next.
- *Independent decisions commute.* Two defaults of two holes that do not
  read each other: either first gives the same final state, as two tells
  do.
- *Dependent decisions need a rule.* Where one reads what the other
  decides, or both decide the same hole, which goes first changes the
  result. The rule is: the lower stage first, then the earlier place in
  the text, then the order by structure (section 4). It reads only what
  the barrier's state holds, never when something was made.

Today's choices, by kind (`language/syntax.md`, What is left out, gives
the stages):
- **Defaults** (`Defaulted`, `DefaultTerm`): independent where they
  default holes of separate calls; dependent where one binder's default
  reads an earlier binder of the same call (`default_required` reads the
  arguments before its hole). The earlier binder stands at the earlier
  place, so it goes first.
- **The table** (`FromTable`): an instance chosen for one call is
  independent of another call's. Within one call a slot can depend on
  what fills another. The 244 ties at one place differ in their scope or
  callee (`design.md`, entry 5).
- **What a branch taught** (`Taught`): dependent. Two at one place decide
  the same hole from two pairs (16,682 ties), and the first taken decides
  it, so the other is kept with no change or given up.
- **Decided holes** (`Decide`) and **hypotheses** (`FromHypothesis`):
  dependent through the holes their goals read; each stands at its own
  hole, and their ties went once holes were named by description
  (`design.md`, entry 5).

**Why induction over barriers gives one result.** Between two barriers,
propagation reaches one state in every order (LVars). At a barrier the
decision is a function of that state: the least choice by a rule that
reads only the state. So the state after the decision is one. Propagation
from one state again reaches one state, and so on, barrier by barrier, to
the end. That is the induction `design.md` (Instants) and the model's layer 2
rest on (`every_order_ends_alike`); the search checks it on programs whose choices wait on each
other. One decision per barrier is what keeps two decisions that each
read the other's absence from both firing: the second sees what the
first caused.

## The doors: how a rule can break it today

The induction holds for rules that only tell, read by threshold, and
decide at a barrier. Today a rule can do more, through
six doors:
1. a hole read through the value told first (`lead`, `Lead::told_first`);
2. a hole read as it is, now (`as_they_are`, `any_filled`, `Absence`);
3. an order written by hand (`OrderOfRuns`, `Equation::order`,
   `order.rs`, the checker's orders of sites and scopes);
4. a number of creation (`Half`, `Id<T>::word`, `index`, `Ord` on
   `Site`, `ValueId(word)`, `Handle::of`);
5. a join told which value came first (`Join::join(old, new)`);
6. a node read as it stands, branching on "a hole here"
   (`node_as_it_stands`, `Head::Hole`, `identical`).

Every order bug so far came through 1, 3 or 6. The design closes each
door by a type, or by a check that turns what would follow the order
into a fault that does not.

| Door | Closed by |
|---|---|
| 1. lead | `head(hole)`: the hole's imitation, one per hole and head, the same in every order (section 2) |
| 2. as it is | gone: the unifier tells, and the engine's equation goes through a told hole (section 3) |
| 3. hand orders | gone: a place in the source for a choice, and an order by structure the derive writes from every field where places tie (section 4) |
| 4. numbers | no order and no word on a handle; a value's word is derived and private (sections 2, 4) |
| 5. old and new | a join of two values in no order, checked both ways by the net (section 5) |
| 6. as it stands | the checker's reads of a value: at its weak head, which waits through holes, or by a walk that never sees a hole (section 3) |

## 1. The traits a language implements

### Their fates

| Today | Fate | Why |
|---|---|---|
| `Value` (`id`, `of`) | renamed `Datum`; its word derived by `#[derive(Datum)]`, `id` and `of` private | 60 hand impls forge words (`Handle::of(id)`); the checker's `Value` is the value of its store |
| `ValueId`, `ValueId(word)` | private to the engine | a word read is a number of creation |
| `Half` | private: the engine's impls for handles, `u32`, `bool`, `()` | its one language impl (`ElaborateBlock(Order)`) goes with `Order` |
| `Identity`, `#[derive(Identity)]` | kept; `#[derive(ContentOrder)]` beside it gives the order by structure (section 4) | the same walk of every field gives identity and order |
| `Question` | kept; `join` gets a default, `admits` and `order` go, `LAW` goes | no override of `admits`; no `Contribution`; `order` goes with `Order` |
| `Law` | gone | `Contribution` has no user |
| `Action` | kept; `stage` and `holds_to_end` move to `Choice` | |
| `OrderOfRuns` | replaced by `Placed`: a place, no order | section 4 |
| `Choice` | new: an action of a later stage, with its place | section 6 |
| `Equation` | replaced by `Solution` (what the holes read of a value) and the listed equation | section 2 |
| `Leads` | gone | `head` |
| `ReadsAbsence`, `Absence` | gone | section 3 |
| `Fact`, `FactLaw`, `ReadAsTold`, `ReadWhole` | kept as they are | |
| `Join` | renamed `Lattice`: `join(self, other)` in no order; `holds_a_hole` goes | section 5 |
| `Union` | renamed `Total`: `union(self, other)` in no order; `holds_a_hole` goes | section 5 |
| `Shape` | kept, with four cases: a hole, a head over parts, a value no head takes apart, a value that waits | section 2 |
| `Feature`, `Kind` | kept as they are | |
| `Runs` | kept; `failed` becomes `fault`, of a conflict and its sources | section 10 |
| `Declares`, `Declared`, `Performed` | private to the engine | the listing's own |
| the verbs of scope (`under`, `depth`, `variable_type`, `variable_value`, `in_force`, `ask_on`, `post_on`), `Uses`, `ScopeChange`, `ActionOnView`, `ViewBinding` | gone | no language uses them, the old kernel included, which has its own |
| `Rule<A>` | renamed `Request<A>` | "a rule" names a listed function |
| `Order`, `attempt_in`, `Met` | gone | faults come from the explanation run (section 10) |

A language now implements, per kind of thing it declares:
`Datum` (derived), `Question` and `Action`, each with `Placed`, `Choice`,
`Fact` with a `Lattice` or a `Total`, `Feature`, `Kind`, and once for
its holes `Solution` and `Description`. It writes no order, no word and
no lead.

A run comes to an answer, a rule's refusal, or the engine's refusal
(`Refusal::TakenBack`): an attempt that failed or was stuck, or a
question asked inside itself with nothing assumed. A rule passes the
engine's refusal on as it passes any result, and cannot make one:
`TakenBack` is a token with no constructor outside the engine's crossing
(`boundary.md`).

### The signatures

```rust
/// What the engine holds: a word it reads back, derived. Equal values
/// give one word; a word has no order and no reader outside the engine.
pub trait Datum: Copy + Identity + 'static { /* id, of: private */ }

pub trait Question: Datum {
    type Answer: Datum;
    type Owner: Feature = Unowned;
    /// What it is about: the kind a rule's pattern names.
    fn subject(self) -> Option<TypeId> { None }
    /// Two answers given to it, in no order: where it runs in rounds,
    /// the answer joined with what it assumed.
    fn join(self, one: Self::Answer, other: Self::Answer) -> Option<Self::Answer> {
        /* the two are one value, or one is the assumption, which it gives */
    }
    /// What it assumes of itself: it then runs in rounds, and an ask of
    /// it while answering it reads the assumption.
    fn assumption(self) -> Option<Self::Answer> { None }
    const BLOCK: bool = false;
    const REQUIRED: bool = false;
}

pub trait Action: Datum {
    type Owner: Feature = Unowned;
    fn subject(self) -> Option<TypeId> { None }
}

/// Where a run stands in the source: the place a fault, a stuck space and
/// a choice are reported at and taken in. A question or an action about a
/// node of the source is placed at it; a run stands at the innermost one
/// it runs that is placed (section 10). None for a run about no node,
/// which stands after every run that names one.
pub trait Placed<W: ?Sized>: Datum {
    fn place(self, world: &W) -> Option<Place>;
}

/// An action of a later stage: taken at a barrier, the least first, in a
/// trial the engine opens.
pub trait Choice<W: ?Sized>: Action + Placed<W> {
    const STAGE: Stage;
    /// Kept only once no choice is left inside its trial.
    const HOLDS_TO_END: bool = false;
}

pub trait Fact: Datum {
    type Holds: Datum;
    type Owner: Feature = Unowned;
    type Read: FactLaw = ReadAsTold;
}

/// How a fact read as it is told joins: in no order; `None` refuses.
pub trait Lattice<W: ?Sized>: Datum {
    fn join(self, other: Self, world: &W) -> Option<Self>;
    fn is_final(self, world: &W) -> bool { let _ = world; true }
}

/// How a fact read whole joins: a union, which never refuses.
pub trait Total<W: ?Sized>: Datum {
    fn least() -> Self;
    fn union(self, other: Self, world: &W) -> Self;
}

/// A value a hole may be told, as the engine's holes read it.
pub trait Solution<W: ?Sized>: Datum {
    /// What a head is, besides its parts: a constructor and its data.
    type Head: Datum;
    /// What a maker says of a hole of these values.
    type Described: Description<W>;
    /// The value that is `hole`.
    fn hole(hole: Hole, world: &W) -> Self;
    /// What the holes read of `self`: a function of the value alone,
    /// which never reads through a hole.
    fn shape(self, world: &W, parts: &mut Vec<Self>) -> Shape<Self::Head>;
    /// `head` over `parts`: the imitation of a hole.
    fn with_parts(head: Self::Head, parts: &[Self], world: &W) -> Self;
    /// How deep a value goes: each of its parts lies below it. Every walk
    /// of the engine down a value ends on it; a value whose parts do not
    /// lie below it is the fault `Unmeasured`.
    fn depth(self, world: &W) -> u32;
    /// What the part `index` of the imitation of `of` at `head` is: its
    /// scope, its type and its place, as the language keeps them.
    fn part(of: Hole, head: Self::Head, index: u32, world: &W) -> Self::Described;
}

pub enum Shape<H> {
    /// The value is this hole.
    Hole(Hole),
    /// A head over parts, pushed in order, which the language's
    /// conversion takes apart: two values of one head are one exactly
    /// where their parts are one (section 2).
    Head(H),
    /// A head the conversion does not take apart, such as a call stuck on
    /// a variable: only the language's equation compares it.
    Other,
    /// A value whose head waits on a hole, such as a call stuck on one:
    /// the language's equation compares it, and tells its hole its head
    /// once the value has one.
    Waits,
}

/// What a maker says a hole is: its name, its place, and whether its rule
/// alone decides it, by its type (`Hole` or `DecidedHole`).
pub trait Description<W: ?Sized>: Datum {
    type Made: Made;
    fn place(self, world: &W) -> Option<Place>;
}
```

The listing keeps `.answer`, `.answer_for`, `.block`, `.fact`,
`.whole_fact`, `.feature` and `.lifted` as they are. `.perform` and
`.perform_for` need `Placed`. `.choose` is new, for a `Choice`.
`.equation` lists the language's equation of a `Solution`, its function
handed the class and the value (section 2). `.perform_reading_absence`
goes.

### `#[waits]` stays

A rule is a `#[waits]` function, as today. A trial copies a paused run
as bytes, and a run keeps its frames on the engine's flat stack, so
every frame must be `Copy`; rustc's clone of a coroutine is unsound
(rust-lang/rust#152463), and an `async fn` gives a future that is
neither. What would replace it is a run taken up again by replaying its
replies from the start, which pays the run again at every trial and
every wake, or a state machine written by hand for each rule. The
design adds no attribute: everything new is a trait, a verb, or the
derive `Datum` beside `Identity`. No cost was measured for this choice, since
nothing changes.

### Before and after, on two real rules

**The default of a binder left out** (`forms/entries.rs`, `Defaulted`).
Before, the language writes the value's word by hand, an action of the
default's stage, an order of its runs by place and then by its
arguments' terms (`runs.rs`, 14 lines through `runs_of!`), and a
function that opens its own trial:

```rust
pub struct Defaulted(pub(crate) Handle<(Scope, CalleeBinders, Box<[Term]>)>);
impl Value for Defaulted {
    fn id(self) -> ValueId { self.0.id() }
    fn of(id: ValueId) -> Defaulted { Defaulted(Handle::of(id)) }
}
impl Action for Defaulted {
    type Owner = crate::forms::Forms;
    fn stage(self) -> Stage { DEFAULT }
}
runs_of!(
    Defaulted,
    |run, at| { let (_, _, arguments) = at.world.defaults.get(run.0);
                term_place(*arguments.last()?, at) },
    |a, b, o| all_terms(&o.world.defaults.get(a.0).2, &o.world.defaults.get(b.0).2, o)
);
#[waits]
pub(crate) fn defaulted<'w, 'b>(action: Defaulted, acting: Acting, world: &'w Elaborating<'b>)
    -> Result<(), Refusal> {
    let _ = attempt(acting, default_required(action, world)).await;
    Ok(())
}
// listed: .perform(entries::defaulted)
```

After, it says what the value is, where it stands and its stage; the
engine opens the trial and orders two defaults at one place by their
structure:

```rust
#[derive(Clone, Copy, Debug, Identity, Datum)]
pub struct Defaulted(pub(crate) Handle<(Scope, CalleeBinders, Box<[Term]>)>);
impl Action for Defaulted { type Owner = crate::forms::Forms; }
impl Placed<Elaborating<'_>> for Defaulted {
    fn place(self, world: &Elaborating<'_>) -> Option<Place> {
        world.term_place(*world.defaults.get(self.0).2.last()?)
    }
}
impl Choice<Elaborating<'_>> for Defaulted { const STAGE: Stage = DEFAULT; }
// listed: .choose(entries::default_required); `defaulted` goes.
```

`default_required` does not change: it reads the arguments, asks the
callee's default and requires the hole to convert with it.

**What a tuple type is** (`luminus_checker`, `features/tuples.rs`,
`infer_tuple_type`, a rule of `Infer`). Its body does not change: it
asks a question per part, requires the marks and the defaults, and
keeps its levels in an `Array`. What changes is what it is declared
with, and what its reader reads of a hole.

Before:

```rust
pub struct Infer(pub(crate) Handle<Asked>, pub(crate) Tag);
fn word(id: Handle<Asked>, tag: Tag) -> ValueId { (id, tag as u32).id() }
fn read(id: ValueId) -> (Handle<Asked>, Tag) {
    let (asked, tag) = <(Handle<Asked>, u32)>::of(id);
    (asked, Tag::ALL[tag as usize])
}
impl Value for Infer {
    fn id(self) -> ValueId { word(self.0, self.1) }
    fn of(id: ValueId) -> Infer { let (asked, tag) = read(id); Infer(asked, tag) }
}
impl Question for Infer {
    type Answer = Typed;
    type Owner = Typing;
    fn subject(self) -> Option<TypeId> { Some(form_kind(self.1)) }
    fn join(self, first: Typed, second: Typed) -> Option<Typed> {
        (first == second).then_some(first)
    }
}
// the reader, where a value waits on a hole (waiting.rs):
Wanted::Hole(cell) => {
    let hole = cell.hole().ok_or(Refusal::Reason(Reason::NoEntry))?;
    lead::<crate::holes::Lead>(hole).await.id()
}
```

After:

```rust
#[derive(Clone, Copy, Debug, Identity, Datum)]
pub struct Infer(pub(crate) Handle<Asked>, pub(crate) Tag);
impl Question for Infer {
    type Answer = Typed;
    type Owner = Typing;
    fn subject(self) -> Option<TypeId> { Some(form_kind(self.1)) }
}
// the reader:
Wanted::Hole(cell) => {
    let hole = cell.hole().ok_or(Refusal::Reason(Reason::NoEntry))?;
    head::<Solved>(hole).await.id()
}
```

`head` gives the hole's value at its head with a hole for each part,
the same in every order, where `lead` gave the value told first. The
reader opens it as it opened the lead.

## 2. Values, identity and holes

### A value's word

The engine holds a value as a word. Today a language writes the word by
hand in 59 types, most by `Handle::of(id)`, which makes a value from any
word. Two of them pack an index of the source with a flag by
arithmetic.

**Design.** The trait is named `Datum`, what the engine holds, since
`Value` is the checker's name for a value of its store. A datum says what
it is made of, its parts, and `#[derive(Datum)]` writes them: a fieldless
enum is its position, in the fewest bits its variants need; a structure
of at most four fields is its fields' parts, packed by their bits into one
word of 64 bits. A wider one is interned in the world, as today, and its
type holds the handle. Only `luminus_rules` turns parts into a word and
back, and `ValueId` is opaque, so no rule reads a word or makes a handle
or a hole from a number.

**Weighed.**
- *The engine interns every value itself, by identity.* No derive, but a
  hash and a lookup for each value that crosses, where a handle crosses
  free today.
- *Keep the hand impls, with the word private.* `Handle::of(id)` must
  then stay public, which is the door.

**Cost.** None at run time: the derived word is the word written today.

**The old kernel** takes the derive too: its conductor's `AdmitBlock`
writes its word by hand as `ValueId(0)` today (section 12).

### How a hole is named

A hole is named by its block and its description, what its maker says it
is (`design.md`, A hole is named by what its maker says it is). Every
maker in the block that says the same makes that hole.

**Design.** Kept, with three changes.
1. **A description is typed by what it decides.** `Description::Made`
   is `Hole` or `DecidedHole`. `decide` and `bound` take a
   `DecidedHole`. A read of the binding of a hole its rule does not
   decide, today `Fault::NotDecided` at run time, does not compile where
   the rule made the hole. A hole found inside a value (`Shape::Hole`) is
   a `Hole`, which carries whether its maker decides it, and
   `decided(hole) -> Option<DecidedHole>` turns it into one. The engine's
   tell stops at a decided hole, and a second decision is a conflict of
   the innermost group whose view holds both (section 8).
   `Equation::decided` goes.
1. **A description gives its place** (`Description::place`), which the
   engine reads for a stuck space and a fault. Today the language reads
   it back from `Met::Stuck`.
2. **A description too coarse is a fault, not an order.** Two spaces
   beside each other that make one hole and tell it values that do not
   convert (the search's `makers/two_attempts_make_hole_two_values`)
   end in an order: which space fails follows the order. The engine keeps where each hole was made
   (`made_in`). Where a conflict meets a hole made in two spaces neither
   of which holds the other, and each told it, the run ends at the fault
   of the rules (`Fault::OneHoleTwoUnknowns`), naming the description.
   Both orders meet it, so the fault is the same in every order. It is
   for a description a maker wrote: a part of an imitation is made in
   every space that made its hole, and two spaces that tell an outer hole
   two lists of two types conflict on the outer hole, as any two spaces
   that tell it do, which is a type error and no fault.

**Weighed: a hole named by the run that makes it and an occurrence,**
as Salsa names a tracked struct and Nominal Adapton names an allocation.
It needs nothing of the language: two runs make two holes, two makes in
one run two holes. But the core uses the description as a meeting
place: the rule that writes a node's term and every rule that reads the
node's type each make "the type hole of node N", and get one hole. Named
by run, each would get its own, joined only by equations. The count that
shows it: when holes became named by description, the solutions the
language's order found equal fell from 1,861 to 387, 1,474 of them two
holes their makers said the same of (`design.md`, entry 5). The fault
of two makers side by side keeps the one risk of the description, a maker that says too
little, from being silent.

### The imitation

**Design.** A group's view holds the equations told of its holes as a
set, and a class is their closure: every read of a hole reads its class
and nothing else, so what was told first never shows. A tell that joins
two classes meets their canonical members, each the least value of the
class's head, or the least value where it has no head:
- two values of one head are taken apart by the tell itself, in the same
  step, part by part, down through every head, with no rule run and no
  task;
- two heads that differ, or one head at two numbers of parts, are
  unequal there and then: the language's equation of them refuses at
  once, reading nothing (the law below), so the tell meets the conflict
  it would meet, from the same sources;
- only a pair the tell cannot take apart becomes the language's
  equation, run as a task: a value of `Other` or `Waits` shape, the two
  in the order by structure (section 4);
- a value that waits, in a class with no head, is equated with the
  class's least hole: the language's rule waits on what the value waits
  on, by threshold, and tells the hole the value's head once it has one.
  So `shape` never reads a hole as it stands, and what it says of a value
  never changes.

So a class meets each value told it once, through its canonical member:
one taking apart or one equation for each value, not one for each pair.

The imitation is made where a rule reads a hole by its head (`head`):
`head(h)` answers `H` over parts, the part `i` the hole named `(h, H, i)`,
the same value in every order, and makes the parts in every space that
made `h`, so a part is outer wherever `h` is, but no further out than
the innermost trial around the reader (section 11). What the language keeps of
a part, its scope, type and place, is its description
(`Solution::part`), made from the first part to the last, each handed
the parts before it: a part under a binder of the head stands where
the binder is of the type an earlier part is, the mention of that
part's hole, so its scope is written with no evaluation. The imitation then meets the class as any value
does: its parts are taken apart against the canonical member's. A hole no
rule reads by its head gets no part holes.

**What a head is.** `Shape::Head` declares that two values of that head
are one exactly where their parts are one, as the language's conversion
compares them. That is every value conversion compares by its head and
then its parts:
- a constructor and a type former;
- a variable with its eliminations;
- a definition not applied, and a call that conversion does not open
  (held, opaque, external), which today's conversion compares by the
  callee and the arguments.

`Other` is only what conversion does not compare by heads: a value that
opens to a `match` stuck on a variable, and a value compared at a stage
other than heads. A call that opens to a stuck `match` is `Other`:
`g(x, a)` and `g(x, b)` convert for every `a` and `b` where `g` ignores
its second argument in the branch stuck on `x`, so taking them apart
would choose `a = b`, a solution no conversion chose. A value whose head
waits on a hole is `Waits`.

The prototype measured why the line stands there. Of the checker's
920,619 reads by head, 84,133 (9%) meet a class of values that a wider
`Other` (every call and every definition) would hold: 41,760 a
definition not applied, 23,746 a call that does not open, 1,615 a call
of the block in work, 17,006 a variable taken apart by a `match`. With
the line drawn as above, only the last, 1.8% of the reads, meets a class
with no head and waits for a barrier.

**One head to a class.** `head(hole)` answers once the class holds at
least one head. A head at another number of parts is another head. That is a threshold read only where every value of the
class has one head: then "the class has head `H`" for each `H` are
thresholds no two of which hold at once, which is what makes an LVar's
read deterministic. The language's conversion breaks that where it takes
two heads as one. The prototype counted it over the whole measure: 304
of 70,172 classes with a head get two or more.

| Cause | Classes | What `shape` does |
|---|---|---|
| an `Equal` beside what it stands for (its row) | 156 | an `Equal` is `Other`: conversion compares it by its row, and the row is no term of the store, but a value read by the head of its type |
| a proof beside a variable whose type is a proposition | 116 | a proof is `Other`, two proofs of one proposition being one whatever they are: one a decider or a hypothesis tells, which read its type a proposition, and one its head says is a proof, read at once (a member stated to give a proof, a constructor of a former that is a proposition, a variable whose binder is marked `Proposition` or whose type is such a former) |
| an equation in scope (two variables, two constructors) | 17 | a variable a branch taught a value is `Other`: conversion reads it through the refinement, so it is never a head beside its value |
| a number (`Natural` beside `Offset`) | 10 | a number, an offset and the constructors of the `Natural` are its zero or the successor of the number one less, a number counting its magnitude in its depth |
| eta (a function beside another head) | 5 | a function is `Other`: conversion compares it by eta |

A fold to one head is written where it is a function of the value: the
`Natural`'s. An `Equal`'s row and a proof's type are not: the one is
read by the weak head of a type, the other by inference, and a proof
has no head to fold to, since the imitation writes one term for a head
of no part and the proofs of one proposition are many terms. Those are
`Other`, so a class of them has no head and a read of it waits for the
barrier that settles it. A variable a binding defines is the mention of
the binding's hole (form C), so it waits, and is never a head beside the
value it is defined as. What is left is a proof whose head does not say
so at once: a variable whose type is a hole, a call, or a former of the
block in work, and a value that names no scope (an imitation, a settled
value). Before folding, 1,454 reads met a class of two heads, in 211
classes.

The law closes what is left (`Engine.v`, `value_laws`): two heads, or
one head at two numbers of parts, are never one. Each type has a
comparison kind, and `shape` gives each value its canonical form under
it, so that the law holds of every value (`language/theory.md`). The
language's equation of two heads then refuses at once, reading nothing,
and the tell meets them as unequal in the step that joins them, as the
equation's task would have met them: the attempt they are in fails, and
a class at rest holds one head in every order (`rests_with_one_head`).
Where two makers side by side meet at a hole, the task runs all the
same, so that its refusal is the fault `OneHoleTwoUnknowns` at the end
of a step.

**A part has one hole.** A node's hole is decided by its form, which
writes the node over holes of its own, one for each part. `head` of a
decided hole reads its decision: it waits for it, and where the
decision is a head, answers it as it is, so its parts are the holes the
form wrote. Only a hole that is not decided, or whose decision is no
head, is answered with its imitation, whose part holes the engine names
(`reading.rs`, `Imitated`, which only `head_read` makes). Named again,
a part would stand at two holes, and every scope under its binders at
two handles, which the language's equation refuses as two scopes.

**A class with no head.** A class that holds a value and no head has no
imitation. `head` of it waits; at a barrier the class is settled at its
least value in the order by structure (section 4), and the read is
answered with it. What a read at a barrier saw of a hole stays: every
read of it at a barrier after, in the view of the group that froze it,
reads the same (`frozen_now`), and a value told the class after meets it
by the language's equation, which refuses where the two are not one. So
a head that comes later, from an equation's run or from a rule that
waited on the read, never moves what was read, and the read waits for
no run that may yet tell one: the rule that would tell it is often the
one that waits on the read (a function's form waits on its result type,
then tells the same proposition at its own scope). The
unifier goes through no such hole (section 3); what waits is the
checker's reader where it needs the head of a value that opens to a
stuck `match`: the 17,006 reads above.

**What the engine derives.** From `Solution` alone: the imitation, the
part holes and their names, taking apart two values of one head, the
occurs check, whether a value holds a hole (today `holds_a_hole`, three
copies), and the settled value of a class: its canonical member, each
part read through, recursively. A class with one head needs no order of its values
to settle; a class of `Other` values settles at its least by structure.
Today the core orders every class by `order.rs`, 398 lines.

**Weighed.**
- *The engine unifies, with the language's conversion folded into
  `shape`.* `design.md` gives four reasons the engine
  never unifies; the design keeps each. Conversion with computation
  stays the language's: the tell takes apart only what the language
  declared a head, and every other pair, a value that waits among them,
  goes to the language's equation, which may wait. The proof stays
  independent of the language: `Engine.v` reads `shape` as its four
  cases. Waiting stays the language's: a value that waits is
  the equation's. And every pair is still equated, through the
  canonical member: two values of one class have their parts in one
  class, part by part (`one_head_parts_one`), and the search finds every
  program alike in every order (`../proof/search/holes.sh`).
- *The imitation made in the tell*, every hole told a value of a head
  bound to its imitation: what a read sees is the
  same, a function of the classes alone, but every hole told a head gets
  part holes, read by a rule or not (14,377 in the library), where the
  imitation made by `head` gives them only to the holes a rule reads.
- *A wider `Other`, every call and definition:* sound too, but 9% of
  the reads by head would wait for a barrier, where 1.8% must.
- *An action per hole that reads every value of its class and imitates
  it.* Built and measured: 9.3% more instructions on the library, one
  action for each of 60,407 holes where 22,016 pairs of a hole and a head
  are ever imitated, and a group left waiting on a hole nothing tells.

**Cost** (the type-holes measure, with the imitation in the tell).
22,016 imitations, one per hole and head; 14,377 part holes; 39,028
rigid values told, each taken apart in its tell with no rule run, where
today the pairs come to about 2.5 equations a class: about a quarter
fewer equations, and no task for them. Made by `head`, the imitations
and part holes are at most these, as many as the holes a rule reads by
head; the meetings are the same, one per value. The part holes are a few hundred kilobytes in a heap near 113 MB.
In the search the join's programs take a tenth of the states of an
action per hole (732, 86, 5,661 and 3,497 states against 147,162 to
221,876).

**Engine.v.** The holes' store, the meetings and the imitation are
`../proof/Engine.v`, "the holes" and "the tell": `class_of`,
`canonical`, `equate`, `meet`, `meet_one`, and `HeadOf`.

## 3. Reads

### What a rule can read

| Read | Who | Answers |
|---|---|---|
| `ask(question)` | any rule | its answer, a function of thresholds |
| `require(question, answer)` | any rule | nothing; another answer is a conflict |
| `at_least(fact, value)` | any rule | once the fact holds at least the value |
| `final_value(fact)` | any rule | the fact's value once it is final |
| `head(hole)` | any rule | the hole's imitation, once its class holds a head; until then it waits in place |
| `bound(decided)` | any rule | what its rule decided, once it has |
| `description(hole)` | any rule | what its maker said; never changes |
| `settled(acting, hole)` | an action, at a barrier | the imitation read through, once the class holds a value; until then it waits in place |
| `known_by(acting, until, body)` | an action | what `body` gives; none where a barrier finds it still waiting at the stage `until` names |
| `whole_value(acting, fact)` | an action, at a barrier | the fact frozen |

`lead`, `every_value`, `Absence`, `ReadsAbsence`, `as_they_are` and
`any_filled` go. `every_value` has no user. The others serve the unifier
alone (one site each in `unify.rs`, `Absence` in its six signatures,
`lead` in four sites and the checker's reader).

### The unifier reads no absence

The core's unifier already tells only from the pair as it stands, every
hole taken as flexible: a hole at a head is solved, a hole met written
as its mention or pruned, told or not, and a hole solved that was told
meets what it was told as an equation (`unify.rs`, "Why the rule tells
the same in every order"). Only where the pair as it stands tells
nothing does it go on, through the holes its reading has told, read as
they are at one instant (`as_they_are`), and wait on any
(`any_filled`).

Of what it does there, one outcome reads an absence a later tell could
undo: `left_out` reads a value of a scope that opens to a second hole
not yet told as no variable, and the choices that read its inversion
follow (which of two holes is solved, a pattern solved, a prune, an
escape). Every other outcome reads only what no tell can change: an
escape is a conflict only where the variable is rigid, a prune drops
only variables met rigidly, `scope_kept` waits where a value is no
variable, and a pair of rigid heads is taken apart into a `Unify` for
each part (the prototype, `scratchpad/engine-prototype/README.md`).

**Design.** Two changes, measured together by the prototype
(`origin/explore/engine-prototype`, `unify::WAITING = Blocked` with
`luminus_checker::LETS`):
- **A read of a hole waits in place.** Where the pair as it stands
  tells nothing, the unifier reads the holes it needs by `head`, one at
  a time: `head(hole)` gives the hole's imitation where its class has a
  head, and where it has none the rule waits there and goes on from
  there once it has. A pair is taken apart first, so each stuck part is
  a rule of its own and waits on its own holes alone. The prototype
  measured this as `stable(body)` with `peek` (`Waiting::Blocked`): a
  body that peeks holes, gives back `Blocked` where it found one open,
  and runs again once any of them is filled. Waiting in place on the
  first open hole answers the same: a body that may not answer after an
  open peek answers nothing while the first hole it found open stays
  open, so a wake on any other hole runs it again only to block again
  (`no_answer_while_the_first_is_open` and
  `waiting_on_the_first_is_enough`, `../proof/Necessity.v`). It also
  needs no bracket, runs no reading twice, and leaves no fault to check:
  an answer after an open peek cannot be written.
- **A binding is a variable with its definition beside it** (form C).
  A scope after `x = e;` or `p: P = _;` keeps `x` and `p` as variables,
  and what the binding gives each is a definition beside it, which a
  weak head opens (`scope_given`); a hole's own scope leaves the
  definitions out (`scope_taught`). This is how Lean keeps a
  let-declaration in its local context and Agda a let-binding. Then
  `left_out` decides from the scope alone: a place the scope defines is
  left out, by what the scope says, never by whether a hole is told yet.
  The inversion maps a place left out to the variable the mention gives
  it there, where it gives one.

**Measured** (against the base at 45cfb3dd: 1741 G instructions, the
library 471 G and 109.5 MB, two differences between orders,
`excluded_middle` and `rational_sum_of_integers_is_integer_sum`):
- 0 differences between orders; the base's two are gone;
- no barrier needed, and no step blocked where `left_out` reads a hole;
- no program needs a binding's value to invert;
- the folders `propositions`, `traits`, `loops` at 43.09, 40.94 and
  37.99 G against 43.55, 40.94 and 37.93; library steps 1.019 of the
  base's.

**What C costs, and what is left of it.** A reader of a binding's value
now reads its definition. The library moved 47 definitions, none by a
read of absence:
- 35 to "a goal not decided": a decider reads a binding's name as a
  local with no value. The deciders read the definition.
- 2 to the bound of steps or of the clock, and the library at 605 G
  and 795.3 MB (`niche_value_is_exact_window` alone holds 818 MB): the
  prototype's weak head opened every definition wherever it read the
  variable. A definition is opened lazily, only where conversion needs
  what it stands for, as Lean opens a let-variable of its local context
  only where it needs its value (recalled).
- 5 `Mismatch` in `fixed_integers.lus`, not explained yet.
- 2 better, 3 for other reasons.

**Weighed** (each measured by the prototype, 0 differences between
orders for all):
- *A `Through(pair, hole)` action for each hole a pair waits on*
  (LVish's handler, one per hole). With the holes the run read carried
  along, 6.06 times the instructions, the library 19.1 times: 404,765
  waiting readings posted 508,008 actions, 445,425 of which ran. With
  the pair and the hole alone, about 48 definitions in three folders
  refused as stuck.
- *`left_out` taken at a barrier* (form B): the library 1.034 of the
  instructions and 1.18 of the steps, 14 definitions moved (5 to the
  bound), and 1,521 barriers in one block (`part_less_is_transitive`).
- *Stable or blocked without C* (A' alone): the library 0.74 of the
  instructions, but 104 more definitions refused, `left_out` blocked on
  a hole no tell reaches.

**Engine.v.** `HeadOf` is `head`: it answers the hole's own imitation at
its class's head, or waits in place. `AsItIs`, `AnyFilled` and `Each`
are not in the model.

The two reads of `Lead::told_first` (`unify.rs`, `type_told` and
`pruned`) read a hole's type as a term, to rename it under the scope a
solution or a prune keeps. They read it through `head` instead, part
by part, as the renamer reads any value: a part that is a hole is a
mention, pruned where its occurrence is rigid and waited on where it is
not. Where the type told first was `List(x)` with `x` out of the scope,
the imitation `List(?p)` with `?p` told `x` fails the same way, through
the prune of `?p`.

### The checker's reads of a value

The checker's store holds values that may wait on a hole (`Head::Hole`).
A read of a node as it stands sees "a hole here", which stops being
true once the hole is told. The census found 169,737,688 reads, 745,401
of them (0.44%) acting on an answer that later changed, and none of
them changed a result in any order it drew.

**Design.** A value of the checker is read in one of three ways:
- **at its weak head** (`Reader::weak_head`), which reads a hole through
  `head` and waits where it has none: the head is the same in every
  order;
- **by a walk that writes it again** (canonical forms, renaming), which
  is handed no hole: a hole is kept as it stands, with its scope
  renamed, by the walk itself, and a visitor has no case for it;
- **by the unifier**, which tells only what every later filling keeps.

`node_as_it_stands` stays private to those three. `identical` of two
values that may hold a hole is the private shortcut of conversion: a
"no" goes on to compare, so it can change no answer (C.13 lists five
places outside conversion where a "no" changes the outcome; each reads
`converts` instead).

### The 40 sites of the census

| What the code does with the answer | Places | Form after |
|---|---|---|
| waits, or reads through once told | 15 | `head` (the lead read, `task.rs:1273`, among them) |
| an identity shortcut: "no" goes on to compare | 3 | conversion's private shortcut |
| writes the hole as a mention | 5 | the walk that never sees a hole |
| the same branch, told or not, by an invariant | 5 | the weak head, which never shows a hole there |
| the unifier solves the hole or hands the pair on | 9 | tells as it stands; goes on through `head` |
| decided outside that protocol | 3 | below |

Of the 40, 22 are in `rename.rs`, 3 in `convert.rs`, 7 in
`evaluate.rs`, 6 in other files of the checker, 2 in the machine.

The three that decide outside the protocol:
- **`left_out`** (`rename.rs`, 7,006 changed answers): it opens each
  value of a hole's scope one step, and a value that opens to a second
  hole not yet told counts as no variable. With a binding kept as a
  variable and its definition beside it (section 3, form C), it decides
  from the scope alone and reads no hole: the prototype blocked on none.
- **`scope_kept`** (`rename.rs`, 3,301): a value of the scope that is no
  variable as it stands is taken as bound. It waits where a value is no
  variable, by `head`.
- **`Parts::answer`** (`actions.rs`, 958): a type that is a `Sort` as it
  stands makes the answer's acting erased. Waiting there would make a
  typing wait on its own type hole. Whether the answer is erased is read
  where it is read (`place` and two more readers), once the type is
  known, as `count` already replays a share once it is.

### Cost of the reads

A read of a value with no hole (109,291,909 as it stands, 6,002,159 with
a hole only deeper) costs what it costs now. A read through a told hole
(10,790,115) reads the imitation where it read the lead: the class's
root and one lookup of the hole and head. Of the checker's 920,619 reads
by head, 237,269 meet a class of values that wait, and wait by
threshold as today; 17,006 meet a class of `Other` values alone and wait
for a barrier (section 2). The prototype's unifier with stable
or blocked and form C runs the library in 1.019 of the base's steps; waiting in place on one hole
runs no reading twice.

**Engine.v.** `HeadOf` reads a hole's imitation; no other read of a
hole is in the model.

## 4. Order

### Where an order is needed at all

| Decision | Needs | Order |
|---|---|---|
| the least choice at a barrier | which first | stage, then place, then the order by structure |
| the stuck spaces refused | which first | the least place; every stuck space at it, at once |
| a fault | which conflict is the error | the least place among its sources, then the order by structure (section 10) |
| the value a class settles at | which value | its imitation; a class of `Other` values, its least by structure |
| which of two holes is bound to the other | nothing reads it | the engine's own; reads see the class |
| the side of a pair the equation gets first | which is which | the imitation, then the value; in a class with no imitation, by structure |
| a run of a propagating action, a task | nothing | none; its place only names it in a report |

Today every run of every action stands at a place and an order of its
kind (`OrderOfRuns`), so that an attempt in the order of the source can
take the earliest task and a barrier the least choice. The attempt in
the order of the source goes (section 10), so a run of propagation needs
no order: only choices are ordered. Every run keeps a place, which a
stuck space and a fault are reported at. A choice with no place stands
after every choice that has one.

### Places

**Design.** A place is the engine's type: a position in the text,
compared as the text is, `Place { statement: u32, node: u32, within: u32 }`.
The language gives it for a question and an action about a node of the
source (`Placed`), for a choice, and for a hole (`Description::place`);
a run stands at the innermost question or action it runs that is placed
(section 10). It writes no comparison: the
engine compares places, then two data by their structure where two
choices stand at one place.

### The order by structure

Two choices of one kind at one place are real: two `Taught` differ only
in their pairs (16,682 ties over the measure), two `FromTable` in their
scope or callee (244). Today the language orders them by `runs.rs` and
`order.rs`, walks written by hand; a walk that left a field out was one
of the measured causes of order bugs.

**Design.** `#[derive(ContentOrder)]`, beside `#[derive(Identity)]`,
walks every field of a structure, as the identity does, and writes its
order (`ContentOrder`): two data compare by their variant, in the order
the type declares them, then field by field, in the order written. It is
derived only where an order is read: a choice, a value of a `Solution`,
a head, a description, and what they reach. A handle
compares what it points to, and two handles that are one handle are
equal at once, with no walk. A hole compares by its description. A
number compares as a number, a place and an id of the syntax as the
text. A term, whose content is a walk of its own store, writes its order
by hand, listed by the structure test. So the order reads
content, never a number of creation, leaves out no field, and is the
same in every build and every version of the compiler: it is what the
types say, and can be explained in a sentence.

The derive needs one thing of the world: where the content of each kind
of handle is (`contents!`, one line naming its stores), so it can follow a
handle. A term or a site is a number of its block alone, each block a
store of its own, so the datum that holds one names its block in an
earlier field (`#[store]`, a `Source`), and the fields after it compare
inside that block: only where the two names were equal, so one block
serves both sides. A rule that reads in order a set that may hold a hole
hands it to the engine (`in_order`), which alone compares a hole. What a handle points to never changes: a node of a store is
interned once and never written again, a site keeps where it was made,
and a hole is compared by its description, never by what it is told.

Two data the order finds equal are one datum where every store they
reach interns by content, as the stores of terms and values do. A store
that adds without interning (an `Arena`) can hold two entries alike; two
choices that differ only there would end the run at the fault of the
rules (`Fault::Alike`), naming both. It never fires: every store a
choice reaches interns by content (the checker's values, the terms that
grow, frozen blocks; a site is one per place made), and the prototype
found no two distinct values the order calls equal.

**Cost.** A comparison costs the common prefix of the two data, and
stops at the first difference or at the first handle they share. The
prototype counted it over the whole measure, against about 170 million
reads:

| What it orders | Comparisons | Nodes walked |
|---|---|---|
| ties of choices at one place (`Decide` 17,199, `FromTable` 24,630, `FromHypothesis` 10,570, `Taught` 6,455, `Defaulted` 62) | 58,916 | about 1 each |
| the value a class with no head settles at | 137,876 | 146,882 |
| the sides of a pair in a class with no head | 10,581 | 26,557 |

The last two rows take a class with no head as the prototype drew
`Other`, wider than section 2 draws it, so they are at most what the
design walks. Today's order leaves 4,745 `Taught`
ties and 75 `FromTable` ties equal, which the order by structure tells
apart; their walk was not counted, and each is two values of the stores
above.

**Weighed.**
- *A content digest* (BLAKE3 over the same walk). It too reads every
  field. But an order by a hash depends on the hash function, cannot be
  explained ("this default first because its hash is smaller"), changes
  when the function or the encoding does, and needs a fault for two data
  that collide. It costs a hash of each datum reached and a memo of it,
  where the comparison costs the prefix two data share. The digest stays
  in the design for what only it does: a name of content that holds
  across runs, for the cache keyed by content (`luminus_cache`). No
  decision reads it, and `Fault::Collision` is the cache's alone. It is
  built with the cache, not now.
- *Places unique per choice, and a tie a fault.* The language must then
  write a place fine enough to tell two `Taught` apart, which is the
  order of their pairs again, by hand.
- *The language's order, as today.* The door.
- *Take every choice at the least place at once.* It breaks "one choice
  to a barrier" (section "What depends on the order").

`order.rs` (398 lines) and the orders of `runs.rs` go; `runs.rs` keeps a
place per kind of action, about 80 of its 269 lines. The tasks are no
longer kept in a list sorted by place, which today costs a comparison of
places, and of two runs by the language's order, at each task written
(`design.md`, E); only the choices waiting in a space are, by stage,
place and structure.

### Handles with no order

**Design.** A handle of a store (`Handle<T>`, a site, a cell) has no
`Ord`, no `word` and no `index` outside `luminus_structures` and the
engine's crossing. A number that is a place in the source (a member, a
statement, a node of the syntax) keeps its order, as a place. Today
`Id<T>` is both: it splits into `Place`-like ids and handles (C.13, "A
number in the order of creation"). Where the checker sorts by a handle to
get one form for equal values (the atoms of a level, `at_order`,
`instance_order`), it sorts by the order by structure, which reads a site
by where it was made.

A `Dictionary` is read by lookups, or walked by a key the reader gives
from content (`entries_by`): its walk by handle order goes. This is
Hydro's `NoOrder`: an unordered collection is read only by what does not
depend on its order.

**Engine.v.** `place_of_action` and `opened_at` place choices and
groups only. `value_before` and `action_before` stand for the order by
structure, read only where two choices of one stage stand at one place,
where a class of `Other` values settles, where two of its values meet,
and where a fault or a root is named.

## 5. Facts

**Design.** A fact's value is a lattice whose join takes two values in
no order: `Lattice::join(self, other)` for a fact read as it is told,
`Total::union(self, other)` for one read whole, which never refuses.
The library gives `Single<T>`, a fact told one value, where a second
that is not the same refuses: all five joins of the checker and the core
are that one, word for word ("Told once"). The two facts read whole are
sets of the world's interned sets (`ActionsTold`, `LevelsTold`), each a
`Total` of three lines. `holds_a_hole` goes: every one of its seven
impls says `false`, and the engine derives it for a `Solution`.

**What a custom lattice must satisfy:** the join commutative,
associative and idempotent, and the least value its identity. The
engine checks each on the values met: in the net (section 11) it joins
every pair both ways and compares, and the audit checks the least value
on each layer, as today.

**Weighed.** A lattice of a `Max` or a map of lattices, as Datafun
gives: no fact of the two languages needs one. A type that holds a hole
refused as a fact's value by an auto trait: `Term` is one type for the
growing store and the frozen one, so the type cannot say it until a
frozen term is a type of its own.

**Cost.** None. In the net, twice the joins.

**Engine.v.** `join`, `is_final` and `whole` of the language, read by
`told_in`, `view_join` and `held`; where a block's fact is taken and
read, section 11.

## 6. Choices

**Design.** A choice is an action of a later stage (`Choice`). It is
posted as any action is. At a barrier the least, by stage, then place,
then the order by structure, runs: the engine opens its trial and runs the choice's
function in it. A refusal gives the trial up; an answer keeps it, at once
or, where `HOLDS_TO_END`, once no choice is left inside it. The language
no longer opens the trial (`let _ = attempt(acting, body).await`). A
choice that tries several candidates in order, a hypothesis, opens an
attempt for each inside its trial, in the order of its candidates.

The barrier takes one decision at a time, as Instants says: every read
of a value no choice can move; else the least choice, or the least
frame's "not known" where no choice before its stage is left; else
every other freeze (facts read whole); else the stuck spaces at the
least place. A space's place is its opener's run's.

**Weighed.**
- *A choice as a request inside a rule (`choose(place, body)`),* not a
  kind of action: no trait, but two posters of one choice would give two
  places, and the least of them is a function of every post.
- *Each stuck space refused one at a time, the earliest first:* needs a
  total order of spaces, and refusing all at the least place at once
  costs no order.

**Cost.** As today: one barrier for each choice and one for each freeze.

**Engine.v.** `barrier_step`, `open_trial`, `open_candidate` and
`refuse_stuck`; the steps of a trial, section 12.

## 7. The engine's state

**Blocks.** Each block's question runs in a group of its own under Root,
and Root's layer holds the facts given and the facts blocks give. A
block reads another block's fact once that block has left (`seen`), and
nothing else of it. A block that answers leaves with its facts alone,
each value read through its own store (`value_settled`) and given as a
value, with nothing of where its work told it; its holes, its equations
and what it posted end with it (`leave`). A block refused gives nothing:
it ends as any group refused, and a block that reads its fact waits on
it. So Root holds values alone, and no block's explanation reads where
another block's work told. So the store is one per block: no
view reads another block's store, and a barrier inside a block reads
nothing another block writes but the facts it waits for. Where Root
refuses a fact a block gives, the block meets the conflict and leaves no
verdict.

**Groups.** A group is a unit of work with a layer of its own:

| Kind | What it is | Opened by |
|---|---|---|
| `Root` | the facts given and given back | the start |
| `OfBlock` | a block's work | the start, one per block |
| `Try` | a block's try: its facts are told here | an attempt that is the first step of the block's question |
| `Frame` | an attempt | any other attempt |
| `Trial` | the trial of a choice, a clone of its frame | a barrier, for the least choice; an attempt of a choice's run, for a candidate |
| `Round` | a question that assumes something of itself, run until its answer stops moving | asking it where it is not open above |

A trial and a round are seen through: their work is their frame's
(`through`, `frame_of`). An attempt is the innermost group that is not a
round (`attempt_of`): a conflict fails it. A group keeps its place in the
source (its opener's run's), its outcome (`Answered r` or `Failed`, the
top of its lattice), where its body ended, what it froze at a barrier,
the holes a rule read by head in it, and the holes a maker described that
a group kept into it made (`kept_makers`).

**Layers and views.** A layer holds, of a group, the facts told in it
(one entry per fact, its join), the equations told in it as a set, the
holes made in it, and what it posted. A group's view is the layers of its
chain, from Root in. Every read reads a view, never a layer: two orders
that tell the same equations read alike, whichever was told first.

**What the Rust keeps for the holes.** Per view, a union-find over the
values told. Each root keeps the class's canonical member: the least of
its values with a head where it has one, else the least of its values
(which member is canonical no read sees, so the Rust may keep any value
of the class's head). Each root keeps too whether the class holds a
second head (a head at another number of parts is another head), whether
it holds a value that waits and no head, and the groups inside the view
that hold equations of their own on it. A merge costs the union and one
comparison of two members, a comparison the prefix two values share. A
read of a hole's head is one find and the class's head. A read of a
settled value is one find per part read through, with the roots of the
classes it is inside on the way down; a class met again is not read
through, and settles at its canonical member.

**Names.** A task, a group and a waiter are named by where they stand in
the run (`name`, `gid`): a position read from the right, the run's own
name and then the position in it. Each step that names advances the
position by two, so a position is even; an action's run is named under
the odd mark 1, an equation's under 3, a trial under 5. No two runs share
a name, and every group a step opens has a name no group holds
(`names_owned`). A name is the engine's: only the engine's own choices
read its order (`earlier`): the earliest candidate a group opens, and the
one order the explanation takes. A rule reads no name.

**Tasks.** A task is a paused run: its program (a verb and the rest),
its frames, the questions open above it with what each assumes, its
group, its name, the block it works for, what started it (a block's
question, an action, an equation), and, while explaining, what its run
read. Its frames: a continuation of a question it asked (`Back`), a
round run inside an equation's run (`RoundOf`), the body of a group
(`MainOf`), a check of a required answer (`RequireOf`), an equation's run
with what it keeps (`EquationOf`), an action's run (`ActionOf`), a
block's question (`BlockOf`). In the Rust a run is a `#[waits]` function
on the engine's flat stack, its frames `Copy`, so a trial copies it as
bytes.

**Waiters, choices and copies.** A waiter is an attempt waiting for the
group it opened, keyed by that group. A choice is an action of a later
stage posted in a group and not yet taken. A trial sets aside a copy of
what it took from its frame (`Aside`), to give back where it fails.

**Measures.** Every walk ends on its own measure, never on a count of
the state: a walk down a value on the language's `depth`, whose law puts
a value's parts below it; a walk through classes on the values the
store names, with every value below them (`universe`). A value whose
parts do not lie below it is the fault `Unmeasured`. Where the model
writes a fuel, it is that measure; a meeting it would cut short goes to
the language's equation (`meeting_depth`), so none is dropped.

**What every state keeps** (`well_formed`). Each part is an invariant
the Rust holds by its types where it can, and else checks in its debug
net (section 11) on every state:
- names: no two groups share one, nor two tasks, nor two waiters a
  group, and no choice is held twice; the group a task's step opens has a
  name no group holds; no two holders own a name in common
  (`names_owned`);
- the tree: Root is a group and its own parent, every other group is
  inside another, its chain ends at Root, and every task is in a group;
- every trial set aside is a group: a trial ends with what it set aside
  (`asides_held`);
- bodies: a group whose body has not ended keeps no end, and a task
  returns to a group's body only where the group has no outcome yet, or
  has failed (`bodies_unanswered`); no round has failed;
- the store: a layer holds one entry of a fact; Root holds no cycle, and
  every other group whose view holds a cycle its group around does not has
  failed; a decision names its hole, and the decisions of a hole a view
  holds agree, and so do the values of a fact, outside a failed group;
- the explanation: a run that is not explaining keeps no conflict, in its
  groups or in what its trials set aside (`running_keeps_none`).

## 8. The tell

**`equate`: `a = b` told in a group.** Where the group's own layer joins
the two already, nothing more (where it is explaining, the tell is kept
for where it comes from). Where the view joins them and the group's own
layer does not, the tell is kept in the group's layer all the same, and
meets the two classes as that layer joins them: so which groups run an
equation follows what each told, never which told first, as a group runs
what its own layer posts. Else the equation is added to the group's
layer, and the two classes meet: in the group, through their canonical
members, and in each group inside it that holds more of either class
than the group does (`holds_more`, which reads a class by what it holds,
never by its length). The groups inside are walked outside-in, by the
length of their chain (`outside_in`): a group inside sees what the groups
around it took, so which layer holds a copy follows the nesting, not the
order the groups are listed in. A class that met a conflict of the
equation (`Unequal`, explaining) takes in what is told of it and meets no
more (`absorbed`). A decision is added whatever the view holds.

**`meet` and `meet_one`.** Two classes meet through their canonical
members alone. Two values of one head over as many parts are taken apart
in the same step, part by part, down through every head, with no task;
the pair is posted (`Equated`) so it is met once in the group. Two heads,
or one head at two numbers of parts, are unequal at once: posted too, the
conflict met as the equation's refusal would meet it, but where two
makers side by side meet. Any other pair, a value of shape `Other` or
`Waits`, is the language's equation, run as a task. A class left with a value that waits and no
head meets its least hole by the equation, which waits on what the value
waits on and tells the hole the value's head. So a class meets each value
told it once, one taking apart or one equation for each value, never one
for each pair, and no consequence walks a class.

**The equation's run.** The language's equation of `a` and `b`, the two
in the order by structure, runs as a task of the group whose own layer
posts it (`posted_here`), named under the mark 3. A group runs its own
copy where its own layer joins the two classes, whatever the layers
around hold; two groups on one chain may each run a copy at once, and
each copy's frame is its own. A copy reads its own view, which may hold
more than its frame's, so it may accept where the frame's copy waits.

Its run writes nothing until it accepts. What it would write is kept in
its frame (`EquationOf`, its `kept_write`s): a tell, a hole made, a head
read (with the head and its number of parts, which make the imitation),
a fact told, an action posted, a decision. A question the run asks runs
in the same task, under the frames of the questions it asks (`Back`); a
question that assumes something of itself runs as a round in the same
task (`RoundOf`), which notes how many writes the run had kept when it
began and drops those since when it goes again. A write of a rule asked
from the run is kept in the innermost equation's frame under those frames
(`keeping`). Every reader finds the run the same way, through the frames
of the questions it asks (`equation_run`): `alike`, the premise of
`one_head_parts_one`, and the search's key. So
a run partway through a question is read as the run it is. A verb that
would open a task or a group (`Require`, `Attempt`) waits for ever in it,
and its group is refused as stuck; a barrier never answers it "not
proved".

Accepted, the run tells `a = b` and writes everything it kept at once,
into the layer of its group, and nothing into a group around it or
inside it. Refused, it is a conflict `Unequal` of the class of `a`, or,
where the tell met two makers, the fault `OneHoleTwoUnknowns`. A run
partway has written nothing a run not begun has not. In the Rust the
writes live in the run's frame, a list per run, until it accepts.

The law the language promises of its equation (`equation_law`): an
equivalence, read by the two classes it joins, for members that are
values; an equation with a hole member is that hole told the other side,
and reads nothing of the hole. It agrees with taking apart, only rises as
the view grows, and an equation of two values of one class does not
refuse; what reads a class holds of the views where no class holds two
heads, a view that holds one being in the middle of the tell that meets
them. Of two heads it refuses at once, reading nothing (`value_laws`). The checker's conversion keeps it:
where it requires, a hole at a head is given to `Unify` unread; where it
tests, it reads the hole's head and waits. So an equation task is read by
the two classes it joins, and one with a hole member by its hole.

**The imitation's parts.** A read of a hole's head answers the hole's
own imitation at its class's head, `H` over the parts `(x, H, i)`, and
tells the hole that value where the class does not hold it yet. The
parts are made in the reader's group and in every group that made `x`,
but not outside the innermost trial around the reader: a trial writes
nothing of its frame while it is open, and kept, it gives the frame
what it made.

**Two makers.** A hole a maker described may be made by two groups side
by side, neither inside the other. Where an equation kept into a group
names such a hole and the group inside made it too, the tell carries the
hole to every equation it posts; where one refuses, the run ends at the
fault `OneHoleTwoUnknowns`, in whichever order the makers met.

**Decisions.** A decided hole is bound only by its rule (`decide`) and
read only by its decision (`bound`); its class is any class. A decision
reaches its group's view and the view of every group inside. Two
decisions of one hole are a conflict of the innermost group whose view
holds both, which fails the attempt around it. No decision is taken at
Root, which runs no task and is kept no group into: a block leaves Root
its facts alone. A decision of a kept layer is told
into the group around by the same rule, whichever side of its equality
the hole is on.

**Facts.** A fact told in a group is joined with the whole view
(`view_join`). Where the view refuses, it is a conflict `Clash` of the
group. Where it fits, the layer holds the join, with where every tell of
it comes from, whether or not it raised the value; and every group
inside whose view now clashes meets the conflict, the innermost whose
view holds both. The groups inside are walked outside-in, as a meeting
walks them, so a group inside one that failed or met the clash already
meets it no more, whatever order the groups are listed in. A block's fact is told where it is taken: in the
block's try, or, for a fact read whole, in a try inside the frame
(`takes_tell`). Another block's fact told is a conflict; the block's own
fact told in an attempt inside its try is asked, and waits until the
view holds at least the value.

## 9. Steps, barriers, trials and rounds

**A step.** The engine steps one task, or takes one group's decision.
After each step, every group whose view holds a cycle its group around
does not meets it as a conflict `Cycle`, the earliest first
(`refuted`). Before each step, a fault the state holds ends the run
(section 10). Running takes the steps in any order; explaining takes one
(section 10).

**A task's step.** A read by threshold answers or waits in place
(section 3). A tell waits until its hole and every hole in its value is
made around its group. A decision waits until its hole is. A question
open above answers at once: what it assumes, or the engine's refusal
where it assumes nothing; else its rule runs under the asker, or, where
it assumes something of itself, in a round. A required answer is a check
run under the requiring point. An attempt opens a group, a try where it
is the first step of the block's question, else a frame, with the rest
of the run waiting for it; an attempt in a choice's run is a trial,
opened by its group's own step once the group is settled. A post runs an
action once where it is posted and in each group inside that posts it
itself (`posted_here`); a later stage is a choice. An action's run is
the work of the group it runs in: where it refuses, that group meets
`Unanswered`, as a required answer answered otherwise meets `Unmet`.
Nothing in a failed group steps but its group's own end.

**The index of readers.** A task that cannot step waits on targets
(`waits_on`): a fact, the holes of a class, a decided hole, the holes of
a tell not made yet. A read of a class goes on once any hole of it is
told; any other wait needs all it names. A task that cannot step stays so
until a target it waits on changes (`waits_on_is_enough`), so the Rust
keeps, per target, the tasks waiting on it, and wakes those alone.

**Stability.** A group is stable where nothing inside it can step and
nothing outside its home can still wake a task inside it
(`stable_in`): each task waits on what is made inside the home, or of a
block that has left, or on what met a conflict; or it answers a group,
or opens a candidate, or waits for ever in an equation's run. The home of
a group is its frame (`frame_of`): itself, or, for a trial or a round,
the first group around it that is seen through by neither. A group's
script must hold too: every equation of its own layer on holes made
outside it, which the store around does not entail and holds no value
for, names only holes made inside the home (`script_of`). A group is
settled where it is stable and no group inside it has a step to take.

**A group's own step**, taken where it is settled, the first that
applies (`own_step`):
1. the earliest candidate an attempt of a choice's run opens: a trial in
   the attempt's group, which the attempt waits for;
2. a failed group ends, refused (`TakenBack`);
3. a block whose question has answered leaves, once nothing else of the
   block runs and no choice is left in it;
4. a trial whose run answered is kept, at once, or, where it holds to the
   end, once no choice is left inside it; one whose run refused ends with
   that result where an attempt waits for it, else the group around meets
   `Unanswered`;
5. a round settles: its answer joined with what it assumed is what it
   assumed, so it is kept; or the join moved, so it starts again from the
   join (`again`); or the answers do not join, so it ends refused. One rule
   serves a round group and a round inside an equation's run
   (`round_end_of`); a round that cannot take its step yet is deferred
   until it is stable alone;
6. any other group whose body answered is kept, once nothing inside it
   runs and no choice is left; one that refused ends with that result.

To keep a group joins its layer into the group around: its facts, fact by
fact, then each of its equations told there, a decision as its rule's;
what it made, posted and marked; and what is still inside it moves there.
A join the group around refuses is that group's conflict. To end a group
clears it and everything inside it, writes a block's verdict, gives the
frame back what a trial took, and resumes what waits for it. A copy given
back tells its layer again, facts then equations, so it meets what was
told around its frame while the trial was open (`given_back`).

**A barrier's decision.** A block's group, its try and a trial are
barriers. A settled barrier with no own step takes one decision, the
first that applies (`barrier_step`):
1. every read of a class that holds a value is answered: a hole's
   settled value, and the head of a class that holds a value and no head
   and that no equation's run on the reader's chain settles, each frozen
   at the innermost group on the reader's line where it was told or made
   (`freeze`);
2. else the least of a choice and a frame: the least choice inside it,
   by stage, then place, then the order by structure, starts its run or
   opens its trial; the least frame (`known_by`) is answered "not known"
   where no choice before the stage it names is left: a choice's run
   names its own choice, so it reads what the choices before it decided;
   a run that is no choice's names the stage after every choice; a kind
   of fallback names a stage of its own (`reads.md`);
3. else every fact read whole is frozen; a frozen value that moves after
   is the fault `FedBack`;
4. else the stuck groups inside it are refused, every one at the least
   place at once: those with nothing open inside, a trial counted whole
   (`refuse_stuck`).

**Trials.** A trial takes everything inside its frame, sets a copy aside,
and runs the choice in it; nothing of the frame runs beside it (Oz's
search runs a clone). Its own steps write nothing of its frame outside it
(`frame_untouched`). What is told around the frame reaches the frame as
it reaches any group, and the frame keeps it whether or not the trial is
kept: it holds in either case. A barrier further out may open a trial
around the whole frame, which takes the frame in as it is. Failed, the
trial is cleared and the copy given back; kept, its layer is joined into
the frame.

**The start and the end.** The start asks each block's question once, in
a group of its own; Root holds the facts given, a fact given twice at
its first value. A run ends where no step is left. Every order the
engine may take reaches one end (`every_order_ends_alike`): between two
barriers propagation reaches one state in every order, and each decision
reads only that state.

## 10. Faults and the explanation

**Faults of the rules** end the run, in no order a rule can catch. Of
several a state holds, the least by structure is named (`fault_now`). A
fault reads nothing in a failed group, and nothing that met a conflict:
running, a conflict fails its group; explaining, it is kept on the class
or fact it met, the top of it, which a read waits on for ever and which
takes in what is told of it after, so a moved value there is the
conflict, not a fault.
- `FedBack`: a value frozen at a barrier moved;
- `OneHoleTwoUnknowns`: a conflict at a hole that two makers side by side
  each made and told;
- `Unmeasured`: a value whose parts do not lie below it by the language's
  measure.

**What a run comes to.** An answer, a rule's refusal, or the engine's
(`TakenBack`): an attempt that failed or was stuck, a question asked
inside itself with nothing assumed. A rule passes the engine's refusal on
as it passes any result. It cannot make one: `TakenBack` is a token only
the engine builds. So a `GivenUp` always rests on a refusal the engine
made, which the explanation finds; the model's `Ret TakenBack` written by
a rule has no Rust form. A rule that keeps a token it was given and
returns it later still returns a refusal the engine made, which `GivenUp`
explains as any other.

**Conflicts.** A conflict names what it met, never a value: a fact's join
refused (`Clash`), a class the equation refused or two decisions
(`Unequal`), a required answer answered otherwise (`Unmet`), a class that
holds a value that reaches it (`Cycle`), a group refused as stuck
(`Stuck`, with what it waited on), an action whose run found no answer,
a choice's or one of stage 0 (`Unanswered`), and a block that answered
the engine's refusal (`GivenUp`). Running, a conflict fails the attempt
it is met in. A conflict met because a run passed on the engine's
refusal rests on what its block met before, which made the refusal
(`passed_on`).

**The explanation.** A definition that fails runs again, explaining. The
same steps run; what changes:
- **One order.** The explanation takes one of the steps the run may
  take: the task of the earliest name that can step, else the decision of
  the earliest group that has one (`explaining_step`). Past a conflict,
  which conflicts a run meets depends on whether a read came before it or
  after, so no explanation of a run that may take any order is the same
  in every order.
- **Sources, only while explaining.** Each tell keeps where it comes
  from: the place of its run, a name of each thing its run read
  (`ReadOf`), and the kind of each conflict a decision it rests on was
  taken after (`AfterConflict`). Nothing copies another thing's sources:
  what was read is named, and read through the store at the end. A run
  that is not explaining keeps none (`kept_sources`), so which of two
  tellers told first is nowhere in its state.
- **A conflict of a block's own work is kept.** A conflict in an attempt
  or a trial fails it as running does, since the run gives it up and goes
  on. A conflict of a block's group or its try is kept there instead,
  with what it met (`met_here`): a read of that class or fact waits for
  ever, and what is told of it after is taken in. It rests on the
  conflicts met before it of what its run read, read from what it carried
  when met, so nothing told after it makes it rest on another. A block's
  conflicts stay on its own groups' chain until the block ends: every
  read of the explanation goes through the reader's chain, and no block
  reads another's.
- **A group that kept a conflict ends refused.** Once its work settles,
  a block's group or try that kept a conflict ends refused instead of
  being kept or leaving, as running fails it at the conflict. So its
  waiter, and its block's verdict, are the run's: a block refused running
  is refused explaining, and a block that reads another's fact waits on
  it in both, as the other leaves in neither.
- **A refused block meets a conflict.** A block that answers the
  engine's refusal meets `GivenUp`, from what its run read and resting on
  what the block met before (`given_up`), whoever made the refusal and
  whoever passed it on.
- **Read through the store.** Where a work's store is discarded, its
  conflicts are read through it (`resolved_here`): each name, a class or
  a fact, read through to the places of everything told of it, each once;
  this adds places alone. The entries of one kind on one class or fact are
  one conflict, which rests on another only where each of its entries
  does.

**Errors for each block.** Each block has the explanation of its own
work (`explanation_of`): the conflicts its groups hold, and those its
work discarded, each named by the block (`InWork`). Its errors are its
roots, the conflicts that rest on no other. The explanation goes on past
every conflict of a block's own work, so each part of the work that goes
wrong on its own leaves a root, and the world says each. Each block the
run refuses explains with a root of its own, and each block it answers
with none (`explains_every_refusal`, `explains_only_refusals`). A block
stuck because another block was refused has its own error: what it
waited on. An explanation ends at a fault only where every run ends at
it.

**What reports on its own.** A block's members run in its own work, not
each in an attempt. An attempt's conflict fails it, as running does, and
is never explained: a rule that catches an attempt's refusal and goes on
has handled it, as an alternative tried and given up is. So a member in
an attempt that fails would leave no root, and members are not put in
one.
- *Members of different blocks* report apart: each block's errors are
  its own, and a block reads another's facts only once it has left.
- *Members of one block*, a cycle of members that mention one another,
  each leave a root where each goes wrong on its own, and each reports
  its own error.
- *A member that reads what another member got wrong* (a class or a fact
  another member's conflict met) waits there for ever in the
  explanation, so a mistake of its own past that read is not found: it
  reports nothing, and the other member's error stands for both. This is
  the cost of the design, against running each member in an attempt,
  which went on past the other's failure with the other's work given
  back, at the price of an error that was the first in one order.

A cycle stays one block, whatever its signatures. A block is more than a
unit of report (`language/theory.md`, Blocks; `design.md`, The block):
it is polymorphic in its levels as one, every mention inside it at the
block's levels, and its levels' table is found from what every member's
rules tell, bodies with signatures; its actions are the least set over
the cycle, a member's questions asked again where another member is
found to act; its termination is over the mentions of the whole cycle.
Bodies split into blocks of their own would read the signatures only once
these had left, so their constraints could not reach the table and the
actions found in one could not be asked of another: the split would
change which programs are accepted.

**Where an error is placed.** A run's place is that of the innermost
question or action it runs that the language places (`run_place`): a
question's rule runs in its asker's task, so a tell made while answering
a question about a node stands at that node, whoever asked. A
`Question` is `Placed` as an `Action` is, and a question about no node
has no place. The place of a source, of a group (its opener's run's), of
a stuck group refused and of a read answered "not proved" are all read
so; an error is placed where its root's least source stands, which is
where the source is first wrong.

The world says each root of each refused block:
`Runs::fault(conflict: Conflict<'_>) -> Refusal`, where `Conflict` holds
what met and the places it comes from. Of the roots that stand in one
member, the world keeps the least by place, then by the order by
structure: a function of the roots, not of the order they were met in. This replaces `Runs::failed`,
`Met`, `Order::Source`, `attempt_in` and `Question::order`.

**Cost.** Only a definition that fails pays: running keeps no source.
Explaining, a binding and a fact value keep a handle to their sources, a
tell adds its own, and the read through the store at a discard walks the
names a conflict reaches, each class or fact once: at most the sources of
the view.

## 11. The net

**Design.** The census's four knobs (`LUMINUS_ORDER`, `LUMINUS_HASH`,
`LUMINUS_MAP_ORDER`, `LUMINUS_NUMBERING`) become one option of the
measure, `measure.py --permute=SEED`, which sets all four. Its lines are
compared with the base's, definition by definition: verdict, fault and
place, and `frozen:`, the digest of the terms frozen. With it on, the
engine also joins every pair of a fact both ways and compares, runs the
language's equation of a pair with no imitation both ways and compares
what each told, and checks that the order by structure finds no two
data alike among the choices it orders. A pair
against an imitation needs no such check: its sides are structural. It
runs beside the drawn orders of the engine (`Machine::draw_order`), which
permute the schedule.

After the redesign the knobs can reach only the old kernel and today's
elaborator, which keep `Ord` on handles until they go; a rule of the
checker or the core has no number to read. The net then guards what no
type can: a join or an equation that is not symmetric, and a rule that
orders by a formatted handle.

**Cost.** A run of the measure per seed. The census of reads cost about
50% more instructions; the knobs and the checks of the net were not
counted apart.

## 12. The migration

Counts are at `explore/one-store`, outside tests, in `luminus_checker`
(C) and `luminus_elaboration` (E).

### Declarations

| What | C | E | New form |
|---|---|---|---|
| `impl Value` by hand | 44 | 15 | `#[derive(Datum)]`; the old kernel's one too |
| `impl Question` | 24 | 0 | 22 lose a `join` that says the default; `KindAt` and `OfType` keep theirs |
| `Question::order` | 2 | 0 | gone |
| `impl Action` | 1 | 12 | `Owner` only; each gains `Placed` (the `place` of `runs.rs`) |
| actions of a later stage | 0 | 6 | `Choice`: `Decide`, `Defaulted`, `DefaultTerm`, `FromHypothesis` (`HOLDS_TO_END`), `FromTable`, `Taught` |
| `OrderOfRuns` (through `runs_of!`) | 0 | 13 | 13 `Placed`; the orders go |
| `order.rs`, the order of values | 0 | 398 lines | gone |
| `impl Equation` | 0 | 1 | `Solution` for `Solved`: `hole`, `shape`, `with_parts`, `part`; `equating` and `order` go; `decided` goes to the types of descriptions |
| `impl Join` | 2 | 3 | `Single<T>` as the fact's `Holds` |
| `impl Union` | 2 | 0 | `Total` |
| `Leads` (`Lead`) | 1 | 0 | gone |
| `ReadsAbsence` | 1 | 1 | gone |
| `Half` by hand | 1 | 0 | gone with `Order` |
| `Runs::failed`, `faults.rs` | 0 | 1 | `Runs::fault` of a `Conflict` |
| `#[derive(Identity)]` | 42 | 0 | kept; `#[derive(ContentOrder)]` beside it where an order is read, and each world a `contents!` line of its stores |

### Verbs

| Verb | C | E | New form |
|---|---|---|---|
| `lead` | 1 | 4 | `head` (C `waiting.rs`); E: `block.rs` reads the stuck hole, which the engine now reports; `unify.rs` 3, gone with the copy |
| `Lead::told_first` | 0 | 2 | gone: a hole is solved by a mention, never a copy |
| `as_they_are`, `any_filled` | 0 | 1, 1 | gone: the unifier reads each hole it needs by `head`, which waits in place |
| `Absence` parameters | 0 | 6 | `Acting` |
| `.perform_reading_absence` | 0 | 2 | `.perform` |
| `attempt_in` | 0 | 2 | `attempt`; the error from the explanation |
| `attempt` | 0 | 9 | 3 that open a choice's trial go (`defaulted`, `roles.rs`, `Taught`); 6 stay |
| `decide`, `bound` | 0 | 4, 1 | on a `DecidedHole` |
| `hole` | 0 | 3 | of a typed description |
| `settled_value`, `whole_value`, `final_value`, `owned`, `tells` | 0, 3, 4, 4, 4 | 2, 0, 3, 3, 3 | as they are; `settled_value` is since `settled` in a frame (`known_by`, `reads.md`) |
| `ask`, `require`, `post` | 118, 25, 1 | 23, 13, 15 | as they are |
| `every_value`, `ask_on`, `post_on`, `under`, `depth`, `variable_*`, `in_force` | 0 | 0 | gone, with `Uses`, `ScopeChange`, the views and the machine's tests of them; no crate calls them, the old kernel included |

### Reads and orders of the checker and the core

| What | C | E | New form |
|---|---|---|---|
| `node_as_it_stands` | 158 calls | 27 | private to the reader, the walk and the unifier; the 40 sites as in section 3 |
| `Head::Hole`, `Head::KindHole` matched | 24 | 14 | in the reader (`evaluate.rs`) and the unifier (`rename.rs`) alone |
| `identical` | 22 | 3 | conversion's shortcut; five places read `converts` |
| `#[derive(PartialOrd, Ord)]` on a type that holds a handle | 12 | 3 | the handle's order goes; a fact needs no `Ord` |
| `.word()` / `.index()` read as an order | 6 + 11 | 8 + 10 | a place, or the order by structure |
| hand orders (`values.rs` 1000–1120, `table.rs` `told_order`, `holes.rs` `scope_order`, `ActionTold::order`) | 4 | 0 | the order by structure, or a place |
| `world.rs:298`, a sort by a formatted string | 1 | 0 | the order by structure |
| a binding in a scope | `scope_given`, `scope_taught` | `left_out`, the inversion | a variable with its definition beside it (form C, `LETS` in the prototype); the deciders and conversion read the definition, opened lazily |
| the shape of a value | `solution_shape` | | folds an `Equal` by what it stands for, a proof by its type, a number by its value; `Other` only for a value that opens to a stuck `match` |

### Renamed

| Old | New | Why |
|---|---|---|
| `Rule<A>` (a coroutine of replies) | `Request<A>` | "a rule" is a listed function |
| `requests::Once<A>` | `Handed<A>` | made by `handed`; `Single` names the lattice |
| `Join` | `Lattice` | it is the fact's lattice |
| `Union` (trait) | `Total` | its join is total |
| `Shape::Refers`, `Shape::Rigid` | `Shape::Hole`, `Shape::Head`, and the new `Shape::Other` and `Shape::Waits` | what each is |
| `Equation` (trait) | `Solution` | what the engine reads of a value a hole is told |
| `luminus_checker::Solution` (the enum of a solution's content) | `SolutionNode` | the trait takes the word; `Solved` stays the handle |
| `luminus_elaboration::holes::Hole` (what a maker says) | `HoleDescription` | `Hole` is the engine's hole |
| `lead` | `head` | it reads the head |
| `Asked` (the engine's: a question or an action by type and value) | `Posed` | `Asked` is the checker's question context |
| `luminus_rules::Value` | `Datum` | the checker's `Value` is the value of its store; the checker's alias `RuleValue` goes |

### What the old kernel takes

`luminus_kernel` reaches the engine in one file and two bounds:
- `oracle/conductor.rs` imports `Arena`, `Kept`, `NothingIn`, `Reason`,
  `Refusal`, `Rules`, `Runs`, `Value`, `ValueId`, `asked` and `waits`.
  `AdmitBlock` writes its word by hand (`ValueId(0)`): it derives
  `Datum`. Its `Question::join`, `Some(())`, is the default and goes.
  `asked` becomes `posed`. Its `Runs` names no `failed`, so `fault`'s
  default serves it unchanged.
- `oracle/admit.rs` and `oracle/facts.rs` bound three types by
  `HoldsNoRegion`, which stays.
- `luminus_terms` loses `Ord` on `Site`. No type of the kernel that
  derives `Ord` holds a site: its thirteen order by `Id` handles, as
  they do today, until the kernel goes. In `luminus_terms` itself the
  levels (`Edge`, `One`, `Link`, `Atom`, `levels.rs`) derive `Ord` over a
  site to lay out arrays read by lookups; a map keyed by site takes
  their place.

Two structure tests go: `the_old_kernel_does_not_change`, the hash of
the kernel, and `only_the_old_kernel_calls_the_verbs_of_scope`, with the
verbs. The kernel still goes at step 8.5.

Other names that mean two things, found while reading and left to their
owners: the checker's `Shape` (a question in `declarations.rs`, and
private types in `equality.rs`, `known.rs`, `properties/mod.rs`),
`Told` (the engine's verb, `table.rs`, `member_facts.rs`), and
`reading::Hole`.

## The model

`../proof/Engine.v` is the one model of this design.

| What | Section | In Engine.v |
|---|---|---|
| the verbs a rule can write | 1, 3 | `prog` |
| what a language gives and promises | 1 | `language`, `laws` (`value_laws`, `equation_law`) |
| a store per block | 7 | `seen`, `leave` |
| groups, layers and views | 7 | `group`, `chain`, `store_at`, `class_of` |
| names as points | 7 | `advance`, `names_owned`, `earlier` |
| the tell, walked outside-in | 8 | `equate`, `meet`, `meet_one`, `outside_in`, `holds_more` |
| the equation's run | 8 | `equation_task`, `kept_write`, `keeping`, `RoundOf` |
| the imitation and its parts | 2, 8 | `HeadOf`, `imitation`, `make_parts` |
| decisions | 8 | `decided_in`, `two_decisions`, `kept_equation` |
| facts | 5, 8 | `told_in`, `view_join`, `takes_tell`, `clashed` |
| reads by threshold, waiting in place | 3, 9 | `read`, `waits_on` |
| stability | 9 | `stable_in`, `script_of`, `settled` |
| a group's own step | 9 | `own_step`, `keep`, `ended`, `given_back`, `round_end_of` |
| a barrier's decision | 6, 9 | `barrier_step`, `freeze`, `refuse_stuck` |
| trials | 9 | `opened_trial`, `open_trial`, `open_candidate` |
| faults | 10 | `fault_now`, `refuted` |
| the explanation | 10 | `explaining_step`, `kept_sources`, `met_conflict`, `given_up`, `resolved_here`, `explanation` |

## What the design leaves open

1. **The meeting's walk, in the Rust's form.** The model orders every
   group of the state by the length of its chain. The Rust walks only the
   groups inside the telling group that hold more of the class, which each
   root keeps, outside-in by their depth. That is the model's walk with
   the groups that do nothing left out. Its cost per tell, the groups that
   hold more, is not measured.
2. **What a trial's failure costs.** A copy given back tells its layer
   again (`given_back`), and a trial copies its frame's paused runs as
   bytes. Neither is measured on the library.
3. **The explanation's sources in memory.** The model keeps lists; the
   Rust keeps, per binding and fact value, a handle to an interned set of
   sources, and a tell adds its own. Its bytes on a failing definition are
   not measured.
4. **What the search cannot reach.** Values deeper than its programs and
   more than three blocks. The Rust's measure (`RUST.md`, step 8) is
   where they are met.
