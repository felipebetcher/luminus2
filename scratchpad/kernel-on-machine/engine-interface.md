# The engine's interface: one design

This is the design of the rule engine as the languages that use it see
it: the traits a language implements, the verbs a rule awaits, and the
semantics behind them. It is to be built at once, so that no piece is
built and then rewritten. It changes no code.

The engine must give every program the same verdict and the same frozen
terms in every order it runs its rules. `../proof/Machine.v` proves that
holds when each rule only tells, reads by threshold, and decides at a
barrier. The design makes those three the only things a rule can write.

## What this rests on

Read in full for this document:
- the root `CLAUDE.md` and `README.md`;
- `luminus_rules/CLAUDE.md`, `luminus_rule/CLAUDE.md`,
  `luminus_machine/CLAUDE.md`;
- `luminus_rules/src/declared.rs`, `values.rs`, the declarations of
  `verbs.rs` and `requests.rs`, `Runs` in `driving.rs`;
- in `luminus_elaboration`: `runs.rs`, the head of `unify.rs` and its
  `Equation`, `Defaulted` in `forms/entries.rs`, the head of `faults.rs`,
  `end_block` in `block.rs`; in `luminus_checker`: the head of
  `holes.rs`, the joins of the facts, `Infer` and the tuple rules;
- `scratchpad/order-census/README.md` on `origin/explore/order-census`;
- in `design.md` on `origin/explore/type-holes` (a95b1a8f): Holes,
  Questions and actions, Nothing reads what is not known yet, Instants,
  What the engine lacks (entries 5, 9, 10, 11, 13, 16, D, E, F), Order,
  Faults, The names; the imitation in `../proof/search/lang.ml` there;
- the head of `Machine.v` and its comment on the holes;
- in `language/values.md`, how a literal is typed.

Two counts were made for this document by reading the code at
`explore/one-store`: every use of the engine's interface in the checker
and the core (section 9), and the 40 read sites of the census, each
classed by the read that serves it (section 3).

Recalled, not read again: LVars and LVish (Kuper, Newton et al., FHPC
2013, POPL 2014), Hydro's `NoOrder` collections and `NonDet` token,
Salsa's tracked structs and Nominal Adapton (Hammer et al., OOPSLA
2015), egg and egglog (Willsey et al., POPL 2021; Zhang et al., PLDI
2023), colored e-graphs (Singher, Itzhaky), Statix's "Knowing When to
Ask" (Rouvoet et al., OOPSLA 2020), de Kleer's ATMS (1986), provenance
semirings (Green, Karvounarakis, Tannen, PODS 2007), Huet's imitation.

The imitation is not in `Machine.v` yet: at a95b1a8f the type-holes
session has it in the search only. What this design asks of
`Machine.v` is listed per piece and gathered at the end.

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
the end. That is the induction `design.md` (Instants) and `Machine.v`
rest on; the search checks it on programs whose choices wait on each
other. One decision per barrier is what keeps two decisions that each
read the other's absence from both firing: the second sees what the
first caused.

## The doors: how a rule can break it today

`../proof/Machine.v` proves the induction for rules that only tell, read
by threshold, and decide at a barrier. Today a rule can do more, through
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
| `Identity`, `#[derive(Identity)]` | kept; the derive also gives the order by structure (section 4) | one walk of every field gives identity and order |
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
| `Runs` | kept; `failed` becomes `fault`, of a conflict and its sources | section 7 |
| `Declares`, `Declared`, `Performed` | private to the engine | the listing's own |
| the verbs of scope (`under`, `depth`, `variable_type`, `variable_value`, `in_force`, `ask_on`, `post_on`), `Uses`, `ScopeChange`, `ActionOnView`, `ViewBinding` | gone | no language uses them, the old kernel included, which has its own |
| `Rule<A>` | renamed `Request<A>` | "a rule" names a listed function |
| `Order`, `attempt_in`, `Met` | gone | faults come from the explanation run (section 7) |

A language now implements, per kind of thing it declares:
`Datum` (derived), `Question`, `Action` with `Placed`, `Choice`,
`Fact` with a `Lattice` or a `Total`, `Feature`, `Kind`, and once for
its holes `Solution` and `Description`. It writes no order, no word and
no lead.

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
        /* the two must be one value */
    }
    /// What it assumes of itself where answering it asks it again.
    fn assumption(self) -> Option<Self::Answer> { None }
    const BLOCK: bool = false;
    const REQUIRED: bool = false;
}

pub trait Action: Datum {
    type Owner: Feature = Unowned;
    fn subject(self) -> Option<TypeId> { None }
}

/// Where a run stands in the source: the place a fault, a stuck space and
/// a choice are reported at and taken in. None for a run about no node,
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
`Value` is the checker's name for a value of its store. `#[derive(Datum)]`
writes the word of a fieldless enum, of a handle, and of a structure of
one or two fields each a datum of 32 bits at most. A wider one is
interned in the world, as today, and its type holds the handle. `id`,
`of` and `ValueId` are private to `luminus_rules`, so no rule can make a
datum from a word.

**Weighed.**
- *The engine interns every value itself, by identity.* No derive, but a
  hash and a lookup for each value that crosses, where a handle crosses
  free today.
- *Keep the hand impls, with the word private.* `Handle::of(id)` must
  then stay public, which is the door.

**Cost.** None at run time: the derived word is the word written today.

**The old kernel** takes the derive too: its conductor's `AdmitBlock`
writes its word by hand as `ValueId(0)` today (section 9).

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
   tell stops at a decided hole, and a second decision stays a fault
   (`Twice`), as today. `Equation::decided` goes.
2. **A description gives its place** (`Description::place`), which the
   engine reads for a stuck space and a fault. Today the language reads
   it back from `Met::Stuck`.
3. **A description too coarse is a fault, not an order.** Two spaces
   beside each other that make one hole and tell it values that do not
   convert end in an order the search names M6: which space fails
   follows the order. The engine keeps where each hole was made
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
holes their makers said the same of (`design.md`, entry 5). The M6
fault keeps the one risk of the description, a maker that says too
little, from being silent.

### The imitation

**Design** (the type-holes session's, `design.md` C.13, "Where the
imitation is told: in the join"). A tell of a value of head `H` to a hole
`h` tells `h` first `H` over parts, the part `i` the hole named
`(h, H, i)`, which the engine makes in every space that made `h`, so a
part is outer wherever `h` is. What the language keeps of a part, its
scope, type and place, is its description (`Solution::part`). The engine
binds each part to the value's part `i`. So:
- the hole's head is its imitation, the same value in every order;
- a value of a class meets the class through its imitation alone: one
  equation for each value, not one for each pair;
- two values of one head are taken apart by the engine, part by part,
  with no rule run (Machine.v already reads a shape as a head and its
  arguments);
- the language's equation runs only on a pair the engine cannot take
  apart: two heads that differ, or a value of `Other` or `Waits` shape.
  Where the class has an imitation, it is handed the pair as
  `(imitation, value)`, so which side is which is structural and never a
  number. A class with no imitation keeps every pair of its values, as
  today, each pair's sides in the order by structure (section 4);
- a value that waits, alone in its class, is equated with the hole
  itself: the language's rule waits on what the value waits on, by
  threshold, and tells the hole the value's head once it has one. So
  `shape` never reads a hole as it stands, and what it says of a value
  never changes.

**What a head is.** `Shape::Head` declares that two values of that head
are one exactly where their parts are one, under the language's
conversion. A constructor and a type former are heads, and so is a
variable with its eliminations, which the checker's conversion compares
by the variable and each elimination. A call stuck on a variable is not:
`g(x, a)` and `g(x, b)` convert for every `a` and `b` where `g` ignores
its second argument in the branch stuck on `x`, so taking them apart
would choose `a = b`, a solution no conversion chose. It is `Other`, and
so is any value the language cannot take apart. A value whose head waits
on a hole is `Waits`.

**One head to a class.** `head(hole)` answers once the class holds at
least one head. That is a threshold read only where every value of the
class has one head: then "the class has head `H`" for each `H` are
thresholds no two of which hold at once, which is what makes an LVar's
read deterministic. The language's conversion breaks that where it takes
two heads as one: eta (a lambda and a variable of function type), a
proof against another proof of one proposition, a number written two
ways (`4` and `next(3)`). The design asks the language's `shape` to give
such values one head where it can: a proof read as the head "a proof of
P", a number by its value. The engine checks the rest: a class that a
rule reads by head and that holds two heads, whichever came first, ends
the run at the fault of the rules (`Fault::TwoHeads`), naming both. A
run that reaches the read and the second head reaches the fault in every
order; where it reaches the read in some orders only, the fault comes in
some, as a fact read whole moved after its freeze does today. No answer
follows the order: the run ends. Eta is the case `shape` cannot fold,
since a lambda whose body is a hole has no head to fold to yet; how often
it meets a read is the prototype's first count.

**A class with no head.** A class whose values are all `Other` has no
imitation. `head` of it waits; at a barrier the class is settled at its
least value in the order by structure (section 4), and the read is answered
with it, a decision that reads that no head will come. Today the unifier
goes through such a hole to a stuck call about 83,000 times (`design.md`
C.13); under this design it tells the pair as it stands and goes through
none, so what waits for a barrier is the checker's reader where it needs
the head of a stuck call. The prototype counts those.

**What the engine derives.** From `Solution` alone: the imitation, the
part holes and their names, taking apart two values of one head, the
occurs check, whether a value holds a hole (today `holds_a_hole`, three
copies), and the settled value of a class: its imitation, each part read
through, recursively. A class with one head needs no order of its values
to settle; a class of `Other` values settles at its least by structure.
Today the core orders every class by `order.rs`, 398 lines.

**Weighed.**
- *The engine unifies, with the language's conversion folded into
  `shape`.* `design.md` and `Machine.v` give four reasons the engine
  never unifies; the design keeps each. Conversion with computation
  stays the language's: the engine takes apart only what the language
  declared a head, and every other pair, a value that waits among them,
  goes to the language's equation, which may wait. The proof stays
  independent of the language: `Machine.v` already reads `shape` as
  `Refers` or `Rigid head args`. Waiting stays the language's: a value
  that waits is the equation's. And every pair is still equated, through
  the imitation: the search found every program alike in every order
  with a class equated through its imitation alone (`THROUGH=1`), and
  the 14 programs it failed are those where a producer told a hole a
  value without imitating it, which no tell of the engine does.
- *Imitate constructors and type formers alone, and read a class of
  variables at the barrier too.* No eta to fold, but every read through
  a hole that stands for a variable with eliminations waits for a
  barrier: the unifier went through 175,000 such holes (`design.md`
  C.13), and the checker's reader reads more. It is the fallback if the
  prototype's first count is not small.
- *An action per hole that reads every value of its class and imitates
  it.* Built and measured: 9.3% more instructions on the library, one
  action for each of 60,407 holes where 22,016 pairs of a hole and a head
  are ever imitated, and a group left waiting on a hole nothing tells.

**Cost** (the type-holes measure). 22,016 imitations, one per hole and
head; 14,377 part holes; 39,028 rigid values told, one equation each,
taken apart by the engine with no rule run, where today the pairs come
to about 2.5 equations a class: about a quarter fewer equations. The
part holes are a few hundred kilobytes in a heap near 113 MB. In the
search the join's programs take a tenth of the states of an action per
hole (732, 86, 5,661 and 3,497 states against 147,162 to 221,876).

**Machine.v.** The tell of a value of a head to a hole tells the
imitation first (`equated`, `bound_in`), its parts named by `hole_of`
of `(hole, head, place)` and made in every group that made the hole; a
pair of one head is taken apart by the machine; a class with an
imitation posts one equation per value, against it; `shape` gains
`Other` and `Waits`, and a value that waits, alone in its class, is
equated with its hole; the faults `TwoHeads` and `OneHoleTwoUnknowns`,
the second for holes a maker described alone. The type-holes session is
adding the first three.

## 3. Reads

### What a rule can read

| Read | Who | Answers |
|---|---|---|
| `ask(question)` | any rule | its answer, a function of thresholds |
| `require(question, answer)` | any rule | nothing; another answer is a conflict |
| `at_least(fact, value)` | any rule | once the fact holds at least the value |
| `final_value(fact)` | any rule | the fact's value once it is final |
| `head(hole)` | any rule | the hole's imitation, once its class holds a head |
| `bound(decided)` | any rule | what its rule decided, once it has |
| `description(hole)` | any rule | what its maker said; never changes |
| `settled_value(acting, hole)` | an action, at a barrier | the imitation read through; none where nothing gives it one |
| `whole_value(acting, fact)` | an action, at a barrier | the fact frozen |

`lead`, `as_they_are`, `any_filled`, `every_value`, `Absence` and
`ReadsAbsence` go. `every_value` has no user. The others serve the
unifier alone (one site each in `unify.rs`, `Absence` in its six
signatures, `lead` in four sites and the checker's reader).

### The unifier reads no absence

The core's unifier already tells only from the pair as it stands, every
hole taken as flexible: a hole at a head is solved, a hole met written
as its mention or pruned, told or not, and a hole solved that was told
meets what it was told as an equation (`unify.rs`, "Why the rule tells
the same in every order"). Only where the pair as it stands tells
nothing does it go on, through the holes its reading has told, read as
they are at one instant (`as_they_are`), or wait on any (`any_filled`).

**Design.** The step that goes on reads each hole it would go through
by `head`, which waits, and finds its imitation: a head over part holes,
the same in every order. A pair that waits on several holes posts, for
each, an action of the core (`Through(pair, hole)`, placed where the
pair is), whose function waits on the head of its hole and reads the
pair again with it. Each runs once its hole has a head, in every order
the same set; what each tells is what the pair entails, so a second one
tells nothing new. This is LVish's handler, one for each hole, in place
of a task that wakes at the first and reads the rest as they are.

The two reads of `Lead::told_first` (`unify.rs`, `type_told` and
`pruned`) read a hole's type as a term, to rename it under the scope a
solution or a prune keeps. They read it through `head` instead, part by
part, as the renamer reads any value: a part that is a hole is a
mention, pruned where its occurrence is rigid and waited on where it is
not. Where the type told first was `List(x)` with `x` out of the scope,
the imitation `List(?p)` with `?p` told `x` fails the same way, through
the prune of `?p`. It can wait where the copy went on; the prototype's
second measure counts it.

**Weighed.** A verb of the engine, "fork the run at each of these holes
as it gets a head": less to write for the language, but a new role in
`Machine.v` for what posting an action already does.

**Cost.** One action for each hole a pair waits on, where today one task
waits on all of them. The census counts the unifier's reads as they are:
229,677 of a hole with a value and 29,242 of one without, which sizes the
actions of a first reading; a retry that meets new part holes posts more,
so it is no bound. Each retry reads the pair again, as today's wake does.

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
  hole not yet told counts as no variable. It waits on the first hole
  and should wait through all: `Reader::holes_read` in place of one
  `hole_opened`. A rigid value that is no variable stays left out in
  every order, so no decision at a barrier is needed.
- **`scope_kept`** (`rename.rs`, 3,301): a value of the scope that is no
  variable as it stands is taken as bound. It becomes a test of three
  cases: a variable, a rigid value that is none, a hole, which waits.
- **`Parts::answer`** (`actions.rs`, 958): a type that is a `Sort` as it
  stands makes the answer's acting erased. Waiting there would make a
  typing wait on its own type hole. Whether the answer is erased is read
  where it is read (`place` and two more readers), once the type is
  known, as `count` already replays a share once it is.

### Cost of the reads

A read of a value with no hole (109,291,909 as it stands, 6,002,159 with
a hole only deeper) costs what it costs now. A read through a told hole
(10,790,115) reads the imitation where it read the lead: the class's
root and one lookup of the hole and head. The reads whose hole was told
later (516,513) now wait where they went on; what that does to the steps
is measured by the prototype.

**Machine.v.** The roles `AsItIs`, `AnyFilled` and `Each` go. `Final` of
a hole reads its imitation.

## 4. Order

### Where an order is needed at all

| Decision | Needs | Order |
|---|---|---|
| the least choice at a barrier | which first | stage, then place, then the order by structure |
| the stuck spaces refused | which first | the least place; every stuck space at it, at once |
| a fault | which conflict is the error | the least place among its sources, then the order by structure (section 7) |
| the value a class settles at | which value | its imitation; a class of `Other` values, its least by structure |
| which of two holes is bound to the other | nothing reads it | the engine's own; reads see the class |
| the side of a pair the equation gets first | which is which | the imitation, then the value; in a class with no imitation, by structure |
| a run of a propagating action, a task | nothing | none; its place only names it in a report |

Today every run of every action stands at a place and an order of its
kind (`OrderOfRuns`), so that an attempt in the order of the source can
take the earliest task and a barrier the least choice. The attempt in
the order of the source goes (section 7), so a run of propagation needs
no order: only choices are ordered. Every run keeps a place, which a
stuck space and a fault are reported at. A choice with no place stands
after every choice that has one.

### Places

**Design.** A place is the engine's type: a position in the text,
compared as the text is, `Place { statement: u32, node: u32, within: u32 }`.
The language gives it for a run of an action (`Placed`), for a choice,
and for a hole (`Description::place`). It writes no comparison: the
engine compares places, then two data by their structure where two
choices stand at one place.

### The order by structure

Two choices of one kind at one place are real: two `Taught` differ only
in their pairs (16,682 ties over the measure), two `FromTable` in their
scope or callee (244). Today the language orders them by `runs.rs` and
`order.rs`, walks written by hand; a walk that left a field out was one
of the measured causes of order bugs.

**Design.** `#[derive(Identity)]` already walks every field of a
structure, to give its identity. It also writes its order
(`ContentOrder<W>`): two data compare by their variant, in the order the
type declares them, then field by field, in the order written. A handle
compares what it points to, and two handles that are one handle are
equal at once, with no walk. A hole compares by its description. A
number compares as a number, and a place as the text. So the order reads
content, never a number of creation, leaves out no field, and is the
same in every build and every version of the compiler: it is what the
types say, and can be explained in a sentence.

The derive needs one thing of the world: where the content of each kind
of handle is (`Contents<T>`, one line for each store), so it can follow a
handle. What a handle points to never changes: a node of a store is
interned once and never written again, a site keeps where it was made,
and a hole is compared by its description, never by what it is told.

Two data the order finds equal are one datum where every store they
reach interns by content, as the stores of terms and values do. A store
that adds without interning (an `Arena`) can hold two entries alike; two
choices that differ only there end the run at the fault of the rules
(`Fault::Alike`), naming both. Both exist in every order that reaches
them, so the fault does too.

**Cost.** A comparison costs the common prefix of the two data, and
stops at the first difference or at the first handle they share. It
runs only on a tie: about 17,000 ties of choices over the whole measure,
and the classes of `Other` values with more than one value, against
about 170 million reads.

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

**Machine.v.** `run_at` places choices and spaces only. The order of
values (`before`, the order of texts in the search) stands for the order
by structure, and is read only where two choices of one stage stand at
one place, where a class of `Other` values settles, and where two of its
values meet.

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
engine checks each on the values met: in the net (section 8) it joins
every pair both ways and compares, and the audit checks the least value
on each layer, as today.

**Weighed.** A lattice of a `Max` or a map of lattices, as Datafun
gives: no fact of the two languages needs one. A type that holds a hole
refused as a fact's value by an auto trait: `Term` is one type for the
growing store and the frozen one, so the type cannot say it until a
frozen term is a type of its own.

**Cost.** None. In the net, twice the joins.

**Machine.v.** No change: a fact's join is a function of two values.

## 6. Choices

**Design.** A choice is an action of a later stage (`Choice`). It is
posted as any action is. At a barrier the least, by stage, then place,
then the order by structure, runs: the engine opens its trial and runs the choice's
function in it. A refusal gives the trial up; an answer keeps it, at once
or, where `HOLDS_TO_END`, once no choice is left inside it. The language
no longer opens the trial (`let _ = attempt(acting, body).await`). A
choice that tries several candidates in order, a hypothesis, opens an
attempt for each inside its trial, in the order of its candidates.

The barrier takes one decision at a time, as Instants says: the least
choice; else every freeze (facts read whole, settled values); else
"not proved"; else the stuck spaces at the least place. A space's place
is its opener's run's.

**Weighed.**
- *A choice as a request inside a rule (`choose(place, body)`),* not a
  kind of action: no trait, but two posters of one choice would give two
  places, and the least of them is a function of every post.
- *Each stuck space refused one at a time, the earliest first:* needs a
  total order of spaces, and refusing all at the least place at once
  costs no order.

**Cost.** As today: one barrier for each choice and one for each freeze.

**Machine.v.** Items already open their trials. The stuck spaces at the
least place are refused at once, where `Machine.v` refuses the earliest
one.

## 7. Faults

**Design** (`design.md`, Faults, made precise here). A definition that
fails runs again in an explanation. The same rules run; what changes is
the engine:
- every binding of a hole and every value of a fact carries its
  sources: the places of the runs that told it, joined with the sources
  of all its run read (the record the memory keeps already names them);
- a conflict in a member's attempt does not end it: it is kept, with
  the sources of both sides, and the class or fact it met is marked
  conflicting. A read of a conflicting class or fact waits for ever, so
  nothing more is derived from a value that does not hold. A conflict in
  a trial ends the trial as in the run it explains, so a choice tries its
  next candidate as it did there;
- a decision at a barrier taken after the first conflict carries every
  conflict so far among its sources: an absence read then ("not
  proved", a stuck space, a settled value) may be one only because a
  read waited on a conflicting class;
- at the end, a conflict whose sources hold no other conflict is a root;
  the definition's error is the root whose least source stands first in
  the source, then by structure. What rests on a root is that root's, not
  an error of its own.

The world says the error: `Runs::fault(conflict: Conflict<'_>) -> Refusal`,
where `Conflict` holds what met (the two values and the hole, a required
question answered otherwise, a fact's join refused, a stuck space and
the holes it waited on, a cycle) and the sources of each side, each a
place and the chain of runs it was told under. This replaces
`Runs::failed`, `Met`, `Order::Source`, `attempt_in` and `Question::order`.

Why the root is the same in every order: a root's two tells read only
classes that never conflict, and rest on no decision taken after a
conflict, so both are made in every order, and the conflict with them.
A conflict that rests on another may or may not be reached, but it is
never a root. That argument is the part of the design least checked;
the search must prove it first (section 10).

**Weighed.**
- *Run again in the order of the source, as today:* it needs a total
  order of every run (`OrderOfRuns`), and the error is the first conflict
  that order meets, which is the order's and not the program's.
- *Annotate every run:* an error with no second run, but every
  definition pays the sources.
- *An ATMS's labels, a set of assumptions per value:* the nogoods are
  what is wanted, but only the least root is reported, and labels cost a
  set per value per environment.

**Cost.** Only a definition that fails pays: a handle to an interned
set of places per binding and per fact value, 4 bytes, and a union per
tell, interned and memoized. Today such a definition runs again too.

**Machine.v.** The largest change: a mode that keeps sources and does
not end at a conflict, and the theorem that its least root is the same
in every order. Until it is proved, the Rust keeps what it reports in
the search's corpus.

## 8. The net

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

## 9. The migration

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
| `#[derive(Identity)]` | 42 | 0 | kept; it gives the order by structure too, and each store a line of `Contents<T>` |

### Verbs

| Verb | C | E | New form |
|---|---|---|---|
| `lead` | 1 | 4 | `head` (C `waiting.rs`); E: `block.rs` reads the stuck hole, which the engine now reports; `unify.rs` 3, gone with the copy |
| `Lead::told_first` | 0 | 2 | gone: a hole is solved by a mention, never a copy |
| `as_they_are`, `any_filled` | 0 | 1, 1 | `Through(pair, hole)`, one per hole |
| `Absence` parameters | 0 | 6 | `Acting` |
| `.perform_reading_absence` | 0 | 2 | `.perform` |
| `attempt_in` | 0 | 2 | `attempt`; the error from the explanation |
| `attempt` | 0 | 9 | 3 that open a choice's trial go (`defaulted`, `roles.rs`, `Taught`); 6 stay |
| `decide`, `bound` | 0 | 4, 1 | on a `DecidedHole` |
| `hole` | 0 | 3 | of a typed description |
| `settled_value`, `whole_value`, `final_value`, `owned`, `tells` | 0, 3, 4, 4, 4 | 2, 0, 3, 3, 3 | as they are |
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
- `luminus_terms` loses `Ord` on `Site`. Thirteen types of the kernel
  derive `Ord`; those that hold a site, which the compiler will name and
  this document did not count, take the order by structure or drop
  their `Ord`.

Two structure tests go: `the_old_kernel_does_not_change`, the hash of
the kernel, and `only_the_old_kernel_calls_the_verbs_of_scope`, with the
verbs. The kernel still goes at step 8.5.

Other names that mean two things, found while reading and left to their
owners: the checker's `Shape` (a question in `declarations.rs`, and
private types in `equality.rs`, `known.rs`, `properties/mod.rs`),
`Told` (the engine's verb, `table.rs`, `member_facts.rs`), and
`reading::Hole`.

## 10. What a prototype should prove

Most of the design is mechanical: the traits, the derives, the places,
the order by structure, the lattices, the choices. Three things are
not, and each is a measure, in this order:

1. **One head to a class.** With the imitation in the join (the
   type-holes session's work), count over the measure each equation the
   language's conversion accepts between two values of two heads, by
   cause (eta, a proof, a number), and how many of their classes a rule
   reads by head; and the reads of the head of a class of `Other` values
   alone, which wait for a barrier. Small, and `shape` folds what it can:
   the design holds. Not small: open question 1.
2. **The unifier with no absence.** `Through` in place of `any_filled`
   and `as_they_are`, on the measure: actions posted, steps, retries,
   instructions and heap against today's, and no difference between
   orders.
3. **The explanation's least root.** In the search first: programs with
   two conflicts in two spaces beside each other, a conflict that rests
   on another, and a conflict in a trial; the least root the same in
   every order.

The rest is certain and needs none. One order of building follows from
it: `OrderOfRuns` and `order.rs` go only once the explanation replaces
the order of the source, so measure 3 comes before them.

## What changes in Machine.v

| Change | Piece | Who |
|---|---|---|
| the imitation in the tell, parts named by `(hole, head, place)` | 2 | the type-holes session |
| a pair of one head taken apart by the machine | 2 | with it |
| a class equated through its imitation alone | 2 | with it |
| `TwoHeads`, `OneHoleTwoUnknowns` | 2 | new |
| `shape` with `Other` and `Waits`; a value that waits equated with its hole | 2 | new |
| `AsItIs`, `AnyFilled`, `Each` removed | 3 | new |
| the puts, the views and `Contribution` removed | 1 | open question 2 |
| `run_at` places choices and spaces only | 4 | new |
| the stuck spaces at the least place refused at once | 6 | new |
| the explanation mode and its theorem | 7 | new, the largest |

## Open questions

1. **What a class with two heads does.** (a) The language's `shape`
   folds what it can (proofs, numbers), and the engine faults where a
   class read by head holds two heads (eta, mostly). (b) As (a), and a
   pair of a lambda and a variable of function type is taken by the
   language's equation as the lambda alone, eta-expanding the variable
   where it is told, so a class never holds the variable beside a
   lambda. (c) A class read by head while it may still get a second head
   waits for a barrier. **Pick (a)** if the prototype's first count is
   small, (b) if eta is what it finds; (c) costs a barrier per read.
2. **What has no user.** `Law::Contribution`, `Question::admits`,
   `every_value` and the verbs of scope (Design.v's puts and views) have
   none in any crate. The design removes them from the Rust. (a) Remove
   them from `Machine.v` too. (b) Keep them in `Machine.v`, which then
   proves more than is built. **Pick (a)**: what is not asked for does
   not exist, and the model stays one definition for one function.
3. **The error a definition reports.** The least root conflict by its
   sources' first place, written with every place that took part, where
   today it is the first conflict a run in the order of the source meets
   (`language/errors.md`, What a run reports). It is a rule of the
   language. **Pick: change `errors.md` with the explanation**, as
   `design.md` already plans.
