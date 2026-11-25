# The migration onto the engine's interface

The crates over the engine (`luminus_checker`, `luminus_elaboration`,
`luminus_kernel`'s `oracle/conductor.rs`, and the types of
`luminus_terms` and `luminus_syntax` they hold) move onto the interface
of `engine.md` (sections 1 to 6) by six transformations, T1 to T6
(`RUST.md`, How the work is done). One session applies each, in every
crate it reaches, from the examples here.

The interface is `compiler/crates/luminus_rules` and the face of
`compiler/crates/luminus_machine` (`boundary.md`). A crate is migrated
against it with `cargo check -p <crate>`; a test that runs a program
waits for the engine's inside.

## How to read this

Each transformation has the same parts: what it moves, with a table of
its sites; its examples, each the code today, at its file and line, and
the code after; its rules, one for each kind of site, then what not to
do and what is left to another transformation; and the sites it must
bring back. **Bring back** means: stop at the site, add what it needs to
this file, and write it only once the case is here. A case no rule
covers is brought back the same way, before it is written a second time.

Short names: C is `luminus_checker`, E `luminus_elaboration`, K
`luminus_kernel`, T `luminus_terms`. Counts are of `src`, at
`explore/engine-rust` before the cut, with the pattern given; a test
module is counted with its file. An example assumes the transformations
before it have landed, and names what they renamed by its new name.

## The order, and who touches what

T1 first: every other transformation is written in its names. Then T2,
T3, T4 and T5, in any order, each on its own sites. T6 after T2, since
`Site` loses its order only once the checker's hand orders that read it
are gone. Where two transformations meet in one function, the later one
keeps the earlier's lines and changes only its own.

| | Owns | Leaves to |
|---|---|---|
| T1 | data and their names, refusals, facts' lattices, the stores a world names (`contents!`), `luminus_terms`'s data | |
| T2 | places, choices, every order of the checker and the core, `ContentOrder`, `InText`, the hand orders of `luminus_terms` | T1's names |
| T3 | E's unifier (`unify.rs`, `rename.rs`, `holes.rs`), `Solution` for `Solved`, the language's equation, form C, the descriptions' types | T4 the checker's reads |
| T4 | C's reads of a value, `node_as_it_stands`, `Head`, `identical` | T3 the unifier |
| T5 | faults, the explanation's error, the machine's face in C and E | |
| T6 | `oracle/conductor.rs`, `Site`'s order and the levels of `luminus_terms` | |

## T1. Data and names

The declarations of C and E move onto the data and the names of the new
interface. A hand `impl Value` becomes `#[derive(Datum)]`. A fact's
`Join` becomes `Single<T>` as what it holds, and a `Union` becomes a
`Total` on its value. A question's `join` that says the default goes. A
rule's refusal is data of the language's own. A word held as a number
(`ValueId`, `.id()`, `X::of(id)`) becomes the datum it is, or an
`Erased` read back as its type. Then the names. Each world names its
stores, for the order by structure.

| Kind of site | Pattern | C | E |
|---|---|---|---|
| hand `impl Value` | `fn id(self) ->` | 49 | 18 |
| `Value as RuleValue` | `RuleValue` | 21 lines | 11 lines |
| a word read as a number | `\.id\(\)`, `::of\(` | 62 lines | 24 lines |
| `ValueId` outside the hand impls | `ValueId` | 32 lines, 17 files | 25 lines, 14 files |
| `impl Join` | `impl.*\bJoin<` | 3 | 4 |
| `impl Union` | `impl.*\bUnion<` | 2 | 0 |
| a `join` that says the default | `then_some(first)`, `Some(())` in `impl Question` | 23 | 1 |
| `Refusal::Data`, `Refusal::Reason` | `Refusal::(Data\|Reason)` | 2, 5 | 0, 2 |
| the engine's `Cell` | `\bCell\b` | 49 lines | 186 lines |
| `fill(` | `\bfill\(` | 11 | 19 |
| `require(q, &[], a)` | `require\(` | 44 calls in both | |
| `asked(` (the engine's) | `[^.a-z_]asked\(` | 4 | 7 |
| `Once<` | `\bOnce<` | 4 | 0 |
| C's `Solution` enum | `\bSolution\b` | 26 lines | 60 lines |
| E's `holes::Hole` | `\bHole\b` | | 95 lines |

### The examples

**A word packed by arithmetic, and a question's default join**
(C `features/known.rs:36-86`).

Today:
```rust
use luminus_rules::{
    Feature, InRun, Question, Refusal, Value as RuleValue, ValueId, region, waits,
};
...
/// That a member of the block in work has the shape of the name it is
/// stated to be.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct StatedKnown(Member);
...
impl RuleValue for StatedKnown {
    fn id(self) -> ValueId {
        (self.0.index() as u64).id()
    }
    fn of(id: ValueId) -> StatedKnown {
        StatedKnown(Member::of_index(u64::of(id) as usize))
    }
}

impl Question for StatedKnown {
    type Answer = ();
    type Owner = KnownNames;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}
```
After:
```rust
use luminus_rules::{Datum, Feature, InRun, Question, Refusal, region, waits};
...
/// That a member of the block in work has the shape of the name it is
/// stated to be.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
pub struct StatedKnown(Member);
...
impl Question for StatedKnown {
    type Answer = ();
    type Owner = KnownNames;
}
```
`Member` is a datum of `luminus_terms` (the rules, `luminus_terms`).

**Two parts packed in one number, and a fact told once**
(C `member_facts.rs:26-131`). The word packed a member and a flag as
`index * 2 + body`. An enum with fields is no datum, so the flag becomes
a fieldless enum beside the member.

Today:
```rust
use luminus_rules::{Fact, Join, Once, Refusal, Value, ValueId, final_value, owned, waits};
...
/// A fact of the block in work about one of its members.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum MemberFact {
    /// Its declared type.
    Signature(Member),
    /// Its definition, or its declared type where its body failed.
    Body(Member),
}

impl Value for MemberFact {
    fn id(self) -> ValueId {
        let (member, body) = match self {
            MemberFact::Signature(member) => (member, false),
            MemberFact::Body(member) => (member, true),
        };
        (member.index() as u32 * 2 + u32::from(body)).id()
    }
    fn of(id: ValueId) -> MemberFact {
        let word = u32::of(id);
        let member = Member::of_index((word / 2) as usize);
        match word % 2 {
            0 => MemberFact::Signature(member),
            _ => MemberFact::Body(member),
        }
    }
}

/// What a fact of a member holds: its declaration with the source its
/// terms are in, or none where its signature failed; interned in the
/// world.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Told(Handle<Option<(Declaration, Source)>>);

impl World<'_> {
    /// The declaration a fact of a member holds, by its value: none where
    /// its signature failed.
    pub fn told_declaration(&self, told: ValueId) -> Option<Declaration> {
        self.told_members
            .get(Told::of(told).0)
            .map(|(declaration, _)| declaration)
    }
}

impl Value for Told {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Told {
        Told(Handle::of(id))
    }
}

impl Fact for MemberFact {
    type Holds = Told;
}

impl<'b> Join<World<'b>> for MemberFact {
    /// Told once.
    fn join(self, old: Told, new: Told, _: &World<'b>) -> Option<Told> {
        (old == new).then_some(old)
    }
    fn is_final(self, _: Told, _: &World<'b>) -> bool {
        true
    }
    /// Written with every hole read through.
    fn holds_a_hole(self, _: Told, _: &World<'b>) -> bool {
        false
    }
}
...
    pub fn tell_member(&self, fact: MemberFact, told: Option<(Declaration, Source)>) -> Once<()> {
        luminus_rules::tells::<MemberFact>().tell(
            ElaborateBlock(self.order),
            fact,
            Told(self.told_members.intern(told)),
        )
    }
```
After:
```rust
use luminus_rules::{Datum, Fact, Handed, Refusal, Single, final_value, owned, waits};
...
/// A fact of the block in work about one of its members.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Datum)]
pub struct MemberFact {
    pub member: Member,
    pub part: DeclarationPart,
}

/// The part of a member's declaration a fact of it holds.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Datum)]
pub enum DeclarationPart {
    /// Its declared type.
    Signature,
    /// Its definition, or its declared type where its body failed.
    Body,
}

/// What a fact of a member holds: its declaration with the source its
/// terms are in, or none where its signature failed; interned in the
/// world.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
pub struct Told(Handle<Option<(Declaration, Source)>>);

impl World<'_> {
    /// The declaration a fact of a member holds: none where its signature
    /// failed.
    pub fn told_declaration(&self, told: Told) -> Option<Declaration> {
        self.told_members
            .get(told.0)
            .map(|(declaration, _)| declaration)
    }
}

/// Told once, with every hole read through.
impl Fact for MemberFact {
    type Holds = Single<Told>;
}
...
    pub fn tell_member(&self, fact: MemberFact, told: Option<(Declaration, Source)>) -> Handed<()> {
        luminus_rules::tells::<MemberFact>().tell(
            ElaborateBlock,
            fact,
            Single(Told(self.told_members.intern(told))),
        )
    }
```
Around it:
- `MemberFact::Signature(member)` becomes `MemberFact { member, part: DeclarationPart::Signature }`, in an expression and in a pattern.
- A parameter `fact: fn(Member) -> MemberFact` (`member_facts.rs:306`, `:388`) becomes `part: DeclarationPart`, and `fact(member)` becomes `MemberFact { member, part }`; its 13 callers pass `DeclarationPart::Signature` where they passed `MemberFact::Signature` (`MemberFact::(Signature|Body)[,)]`).
- A read `let told: Told = final_value(..).await;` becomes `let Single(told) = final_value(..).await;`.
- `ElaborateBlock(self.order)` is T5's; this example shows it after T5.
- The flag is `DeclarationPart`, since C names `MemberPart` already (`features/block.rs`: the part of a member a scope is in, which E reads).

**A fact read whole** (C `table.rs:150-163`). The union moves onto the
value; the fact keeps `Holds` and `Read`.

Today:
```rust
impl<'b> Union<World<'b>> for LevelsTold {
    fn empty(self) -> ToldSet {
        ToldSet(InternedSet::EMPTY)
    }
    fn union(self, old: ToldSet, new: ToldSet, world: &World<'b>) -> ToldSet {
        ToldSet(world.told_sets.union(old.0, new.0))
    }
    /// What is told names levels, mentions and sites, never a value, so
    /// it mentions no hole.
    fn holds_a_hole(self, _: ToldSet, _: &World<'b>) -> bool {
        false
    }
}
```
After:
```rust
impl<'b> Total<World<'b>> for ToldSet {
    fn least() -> ToldSet {
        ToldSet(InternedSet::EMPTY)
    }
    fn union(self, other: ToldSet, world: &World<'b>) -> ToldSet {
        ToldSet(world.told_sets.union(self.0, other.0))
    }
}
```

**A refusal of the rule's, interned and read back** (C
`world.rs:597-600`, `:689-695`).

Today:
```rust
    pub(crate) fn refusal(&self, fault: Fault) -> Refusal {
        Refusal::Data(self.faults.intern(fault).id())
    }
...
    pub fn fault_of(&self, refusal: Refusal) -> Option<Fault> {
        match refusal {
            Refusal::Data(id) => Option::of(id).map(|id| *self.faults.get(id)),
            Refusal::Reason(_) => None,
        }
    }
```
After:
```rust
    pub(crate) fn refusal(&self, fault: Fault) -> Refusal {
        luminus_rules::refusal(self.faults.intern(fault))
    }
...
    pub fn fault_of(&self, refusal: Refusal) -> Option<Fault> {
        refusal
            .data::<Handle<Fault>>()
            .map(|fault| *self.faults.get(fault))
    }
```

**The stores a world names** (C `waiting.rs:151`, the checker's `Runs`;
E `lib.rs`, the elaboration's). Each world says once where the content
of each kind of handle is, for the order by structure. Today there is
none.

After, beside each world's definition:
```rust
luminus_rules::contents!(World<'_>:
    compared, asked, scopes, action_sets, told_sets, tables, faults,
    store.values, store.terms, layouts.layouts, properties.bounds,
    // every field of the world, and of a field of it, that is an `Arena`,
    // an `Interned` or an `InternedSets`
);
```
and in its `Runs`:
```rust
    fn stores(&self) -> &dyn luminus_rules::Stores {
        self
    }
```
The elaboration's world names its own stores and the checker's through
its field: `contents!(Elaborating<'_>: table_items, defaults, ...,
world.store.values, ...)`.

**A kind nobody wrote: a name** (E `forms/functions.rs:549-559`, the
maker; C `world.rs:28`, `:144`, what it keeps). A function type with a
result and no mark has the kind the block gives it (`KindAt`), a
question in rounds, so a reader asks it and never waits on it as on a
hole. It was `symbol()`, a fresh number. It is a name: a hole the engine
makes from a description and no rule tells (`luminus_rules::Name`),
one for one description and compared by it.

Today:
```rust
    // A kind nobody wrote is a site of the block: a name, which no attempt
    // decides, asked of the block (`KindAt`). A function with no value,
    // where nothing is expected of it, runs.
    let kind = match (marked, result_written) {
        (Some(kind), _) => Kinded::Is(kind),
        (None, false) => Kinded::Is(Kind::Runs),
        (None, true) => Kinded::Waits(luminus_rules::symbol().await),
    };
    let written = world.world.growing();
    let term = written.function_type(kind, binders.read(world), result);
    if let Kinded::Waits(site) = kind {
        let place = crate::holes::place_of(at.index, at.node);
        world.world.kind_sites.fill(site, (at.scope, term, place));
    }
...
// C world.rs
pub type KindSite = (
    crate::holes::Scope,
    luminus_terms::Term,
    luminus_terms::SourcePlace,
);
...
    pub kind_sites: Filled<luminus_rules::Hole, KindSite>,
```
After, in E:
```rust
    // A kind nobody wrote is a site of the block: a name, which no rule
    // tells, asked of the block (`KindAt`). A function with no value,
    // where nothing is expected of it, runs.
    let (kind, site) = match (marked, result_written) {
        (Some(kind), _) => (Kinded::Is(kind), None),
        (None, false) => (Kinded::Is(Kind::Runs), None),
        (None, true) => {
            let made = world.world.kind_sites_made.intern(KindSiteMade {
                place: crate::holes::place_of(at.index, at.node),
                scope: at.scope,
            });
            let site: Name = hole(acting, KindSiteDescribed(made)).await;
            (Kinded::Waits(site.hole()), Some((site, made)))
        }
    };
    let term = world.world.growing().function_type(kind, binders.read(world), result);
    if let Some((site, made)) = site {
        world.world.kind_sites.fill(site, (made, term));
    }
...
// E runs.rs, beside the descriptions' places
impl<'b> Description<Elaborating<'b>> for KindSiteDescribed {
    type Made = Name;
    fn place(self, world: &Elaborating<'b>) -> Option<Place> {
        Some(place(world.world.kind_sites_made.get(self.0).place))
    }
}
```
and in C (`world.rs`):
```rust
/// Where a kind nobody wrote is: the function type written at `place`,
/// read in `scope`. One node read under one scope is one function type,
/// so these two make one site. Interned in the world.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct KindSiteMade {
    pub place: SourcePlace,
    pub scope: crate::holes::Scope,
}

/// What the maker of a kind site says: its hole is a name, which no rule
/// tells and `KindAt` answers.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct KindSiteDescribed(pub Handle<KindSiteMade>);

/// A kind site: where it was made, and the function type it is the kind
/// of.
pub type KindSite = (Handle<KindSiteMade>, luminus_terms::Term);
...
    pub kind_sites_made: Interned<KindSiteMade>,
    pub kind_sites: Filled<Name, KindSite>,
```
`kind_sites` is filled where the name is made, before any term holds it,
so every reader that has the name finds its entry: `kind_at`'s `NoEntry`
arm goes, and the read is `.expect("a kind site is kept where it is
made")`. `KindAt` holds a `Name`; `FunctionKind::Site`, `Need::KindIs`,
`Need::KindsOne`, `Told::KindIs` and `Told::KindsOne` too.

**A property's answer that is not a number: `depth`** (C
`features/properties/depth.rs:58-87`, `mod.rs:391-428`). A property's
answer is a number the walk joins with no world. `depth`'s is the bounds
a type reaches, which it packed into the number by the word of their
handle, and a round of it kept the answer it assumed because the engine
handed that one first (`OfType::join`, `either`, which for `depth` keeps
`whole`). Both go: `depth` is a question of its own, its answer a datum
that holds the bounds' handle, and its join takes two answers in no
order.

Today:
```rust
pub struct OfType(Handle<PropertyAsked>, bool, u8);
pub struct Answered(pub(crate) u64);

impl Question for OfType {
    type Answer = Answered;
    type Owner = Properties;
    // A round moves its answer one way, from what it assumed.
    fn join(self, first: Answered, second: Answered) -> Option<Answered> {
        if self.1 {
            Some(Answered(
                Property::of_code(self.2).either(first.0, second.0),
            ))
        } else {
            (first == second).then_some(first)
        }
    }
    fn assumption(self) -> Option<Answered> {
        self.1
            .then(|| Answered(Property::of_code(self.2).assumed()))
    }
}
...
    pub(crate) fn reach_word(&self, reach: &Reach) -> u64 {
        match reach {
            Reach::Atom => ATOM,
            Reach::Bounds(bounds) if bounds.is_empty() => NOTHING,
            Reach::Bounds(bounds) => {
                u64::of(self.properties.bounds.intern(bounds.clone().into()).id())
            }
        }
    }
```
After:
```rust
impl Question for OfType {
    type Answer = Answered;
    type Owner = Properties;
    /// A round moves its answer one way from what it assumed; every
    /// property but `depth`, which is asked as `Reaches`, joins two
    /// answers in no order (`either`).
    fn join(self, one: Answered, other: Answered) -> Option<Answered> {
        if self.1 {
            Some(Answered(Property::of_code(self.2).either(one.0, other.0)))
        } else {
            (one == other).then_some(one)
        }
    }
    fn assumption(self) -> Option<Answered> {
        self.1.then(|| Answered(Property::of_code(self.2).assumed()))
    }
}

/// What a type reaches (`depth.rs`), asked as a property is, with an
/// answer of its own: the bounds are interned in the world, and a
/// property's answer is a number.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, PlacedNowhere)]
pub struct Reaches(Handle<PropertyAsked>, bool);

/// What a type reaches: none of the bounds where it reaches no mask,
/// else the bounds in the order the walk met them; or an atom, above
/// every level the arithmetic reads.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
pub struct Reached {
    bounds: Option<Handle<Box<[Bound]>>>,
    atom: bool,
}

impl Reached {
    pub(crate) const NOTHING: Reached = Reached { bounds: None, atom: false };
}

impl Question for Reaches {
    type Answer = Reached;
    type Owner = Properties;
    /// A `type` met again inside its own fields reaches nothing more than
    /// the walk around it: a round assumes `NOTHING`, which joined with
    /// any answer is `NOTHING`, so the round settles at once at what it
    /// found, whichever of the two the engine names first. Two other
    /// answers that differ refuse.
    fn join(self, one: Reached, other: Reached) -> Option<Reached> {
        match (one, other) {
            _ if one == other => Some(one),
            (Reached::NOTHING, _) | (_, Reached::NOTHING) => Some(Reached::NOTHING),
            _ => None,
        }
    }
    fn assumption(self) -> Option<Reached> {
        self.1.then_some(Reached::NOTHING)
    }
}
```
The walk keeps a part's answer as what it is: `Next::Answer` holds a
`PartAnswer`, a `Number(u64)` of every other property or a `Reach(Reach)`
of `depth`, and `Walk::join` joins two reaches in the world as
`reach_join` does. `reach_word` and `reach` become `Reached::of(&Reach,
&World)` and `Reached::read(self, &World) -> Reach`, which intern and
read the bounds by their handle; `ATOM` and the word of a handle go.
`Property::Depth` stays a property of the walk; `World::depth` asks
`Reaches` where it asked `OfType` of `Property::Depth`, and its callers
read a `Reached`.

### The rules

**A hand `impl Value`.** Delete it, and add `Datum` to the type's
derives; every other derive stays as it is. A datum is a fieldless enum
(its position, in the fewest bits its variants need) or a structure of
at most four fields whose parts pack into 64 bits: a handle, a set, a
`Hole` and a `u32` are 32 bits, a `bool` 1, a `u8` 8, a `u16` 16, a
fieldless enum as above, and a datum field its own parts. By shape:
- one or more typed fields (a handle, `(a, b).id()`, `OfType(Handle, bool, u8)`): derive;
- an index or a tag cast to a number (`x.index() as u32`, `tag as u32`, `Member::of_index(..)`, `Tag::ALL[..]`): derive over the typed field (`Member`, `Tag`, `Kind`);
- a hand code of a fieldless enum (`FoundKind`, the tests' `Scenario`): derive on the enum, and delete the code;
- an enum with fields, or a word packed of two parts by arithmetic: a structure of the parts, a flag or a tag a fieldless enum, as `MemberFact`;
- two enums packed in one `u32` (`NodeForm` of `Elaborate`): a structure of the two enums, which derives;
- a structure of no field (`().id()`: `AdmitBlock`, `LevelsTold`, `ActionsTold`, `ActionsStated`, the tests' `Said` and `Ended`): derive;
- wider than 64 bits: intern the parts in the world and hold the handle. What `Question::join`, `assumption` and `subject` read takes no world, so it stays in the word: such a question is never wider;
- a type held as a field of a datum and never a datum until now (`Values` in `OuterResult`, `Valued`, which had `Half` by hand): derive it too. `Half` by hand goes.
- a public datum that holds a handle of a type its crate keeps to itself (`Handle<Declaring>`, `Handle<PropertyAsked>`, `Handle<Laid>`): the derived `Parts` names that type in a public impl, so the type becomes `pub`, its fields as they were. Its module is the crate's own, so nothing outside names it.
- a datum no code reads or asks (C `Expected`): it goes, with its export.

**`luminus_terms`.** `Member`, `Tag`, `Kind` and every type of
`luminus_terms` a datum holds derive `Datum`: `luminus_terms` takes
`luminus_rules` as a dependency, and `compiler/architecture.md` says so
in its row.
`luminus_syntax` does the same for `NodeKind`, which `NodeForm` holds
(the rule for two enums packed in one word).

**`Value` and `RuleValue`.** The engine's trait is `Datum`. Every
`Value as RuleValue` and `Value as _` of `luminus_rules` goes. The
checker's own `Value` keeps its name.

**A word read as a number.** No crate holds a `ValueId` or reads a word:
- `X::of(id)` on what a verb gave back: the verb gives `X` (`ask`, `final_value`, `whole_value`, `head`, `Machine::verdict::<Q>`). Delete the conversion.
- a word kept beside the engine, of more than one kind (the reader's replies in C `waiting.rs`: `Answered`, `replies`, `held`, `reply`): hold an `Erased`; `Erased::of(answer)` where it is kept, `.read::<X>()` where it is read, with the same `X`.
- a forged hole in a test (C `values.rs:1176-1178`; E `rename.rs:2370-2372`): `Hole::raw(number, decides)`, with `luminus_rules` a dev-dependency of the crate with the feature `raw`. Only test code forges a hole (an item under `#[cfg(test)]`, or a file under the crate's `tests`), for a test that reads values with holes and runs no rule; none acts raw (`Acting::raw`), which only `luminus_machine`'s tests do. The structure test `only_tests_name_the_raw_verbs` holds both.

**Facts.**
- an `impl Join<W> for F` that says "told once" (`(old == new).then_some(old)`, `is_final` true, `holds_a_hole` false): delete it, and write `type Holds = Single<T>;`. A tell and an `at_least` wrap the value, `Single(value)`; a read unwraps it, `let Single(value) = ..`. All five joins are this one (C `MemberFact`, `ActionsStated`; E `KindFound`, `Ended`, `Verdict`), and the tests' too.
- an `impl Union<W> for F`: an `impl Total<W>` on `F::Holds`, as `ToldSet`. `empty` becomes `least`; `old` and `new` become `self` and `other`; `holds_a_hole` goes. `ActionsTold` is the same, on `ActionsToldSet`.

**Questions.** A `join` that says the default goes:
`(first == second).then_some(first)`, and `Some(())` for an answer of
`()`. `KindAt` (C `features/functions.rs`) and `OfType` (C
`features/properties/mod.rs`) keep theirs, which take two answers in no
order (`one`, `other`): a join that keeps one of its arguments for being
first is written as a lattice where the round's assumption absorbs, as
`Reaches` (the example).
- a question's answer that holds a handle where a number was (`depth`'s bounds in a property's `u64`): a question of its own whose answer is a datum that holds the handle, as `Reaches`.

**Kind sites.** A kind nobody wrote is a `Name` made by the maker of its
function type (the example), never a fresh number:
- `luminus_rules::symbol()` goes; its one caller makes `hole(acting, KindSiteDescribed(..))`.
- a site told apart from a hole by `site.is_hole()` (C `features/functions.rs:373`, `holes.rs:654`, `evaluate.rs:287`; E `block.rs`, done): `hole.named()`, `Some(name)` for a site and `None` for a hole. A kind hole (`Head::KindHole`, decided by `FindKind`) is a `Hole` whose `named()` is `None`.
- `cell.hole()` where it skipped a site (E `block.rs:528`): `if cell.named().is_some() { continue; }`.
- freezing (E `measure.rs:541`) finds a site's place through `kind_sites` and `kind_sites_made`, with no engine: a name is kept beside what it stands for, as its maker wrote it.

**Refusals.** No `Reason` remains.
- `Refusal::Data(x.id())` becomes `luminus_rules::refusal(x)`; `Refusal::Data(id) => X::of(id)` becomes `refusal.data::<X>()`; an arm `Refusal::Reason(_) => None` goes with its match.
- `Reason::AsksItself` matched to read a question met inside itself as an answer (C `waiting.rs`, `Wanted::Layout`: `LaidOut::STUCK`): the question says that answer as its `assumption`, and the arm goes. `ask` then gives the assumption where the question is asked inside itself, and the engine's rounds settle it; `TakenBack`, which also stands for a failed attempt, is passed on as any refusal.
- `Refusal::Reason(Reason::NoEntry)` given for a case that is never asked: the case leaves the type the rule matches on, so no arm is written for it. C `waiting.rs`: what the renamer wrote (`Renaming`) is kept in a dictionary of its own in the run's state (`Computing::renamings`), not as a `Wanted`; a reply of `Wanted::Hole` needs no check, since what it holds is a `Hole`.

**Renames**, one name for another and nothing else:
- `luminus_rules::Cell` → `luminus_rules::Hole`; `cell.hole()` on what is now a `Hole` goes. Where the engine's `Hole` meets a crate's own `Hole` in a file (C `reading.rs`), write the engine's as `luminus_rules::Hole`.
- `fill(acting, cell, value)` → `tell(acting, hole, value)`.
- `require(question, &[], answer)` → `require(question, answer)`.
- the engine's `asked(q)` → `posed(q)`. C's own `asked(member, ..)` and `World::asked` keep theirs.
- `Once<A>` → `Handed<A>`; `Rule<A>` → `Request<A>`.
- C's `enum Solution` (`holes.rs`) → `SolutionNode`, with `Solved(Handle<SolutionNode>)`.
- E's `holes::Hole` (what a maker says) → `HoleDescription`.

### Do not
- Write a number where a datum was: a word is never read, a handle never made from one.
- Use `()` as a refusal's data.
- Remove a `PartialOrd, Ord` derive (T2), or write a `ContentOrder` (T2).

### Left to others
`Placed`, `Choice` and every order: T2. `Solution`, `Description`,
`lead`, `as_they_are`, `any_filled`, `Absence`: T3. `node_as_it_stands`,
`identical`, `Head::Hole`: T4. `Order`, `Question::order`, `Runs::failed`,
`faults.rs`, the machine's face: T5. E `rename.rs:576-597`, the
renamer's memo keyed by `ValueId`: T3.

### To bring back
- A second place a function type with no mark is read under one scope, where its two terms differ: `kind_sites.fill` gives one name two terms, which `Filled` refuses in a build with debug assertions.

## T2. Places, choices and orders

The language stops ordering runs. Each kind of action says only where its
run stands (`Placed`). The six actions of a later stage become `Choice`s,
listed by `.choose`; the engine opens their trial and orders two at one
place by structure. Every order the checker and the core write by hand,
or read off a handle, becomes the order by structure or a place.

| Kind of site | Where | Count (pattern) |
|---|---|---|
| `runs_of!` entries | E `runs.rs` | 13 (`^runs_of!\(`) |
| `OrderOfRuns` by hand | E `tests.rs:155`; C `holes.rs:692`, `:711` | 3 |
| `fn stage`, `fn holds_to_end` | E `table.rs:193`, `decided.rs:93`, `hypothesis.rs:64`, `:69`, `forms/entries.rs:724`, `forms/roles.rs:565`, `unify.rs:177` | 7 |
| a function that is only its own trial | E `forms/entries.rs:745`, `forms/roles.rs:586`, `unify.rs:192` | 3 (`let _ = attempt\(`) |
| `order.rs` | E | 398 lines |
| hand orders | C `values.rs` 1035–1120 (`at_order`, `level_order`, `instance_order`, `source_order`), `table.rs:198` `told_order`, `holes.rs:290` `scope_order`, `features/actions.rs:1020` `ActionTold::order` | 7 functions |
| a sort by a formatted handle | C `world.rs:288` `stated_mentions` | 1 |
| an order of a `Site` | C `values.rs:1057`, `:1093`, `table.rs:576` | 3 |
| `#[derive(PartialOrd, Ord)]` | C 12, E 3 (`derive\(.*Ord`) | 15 |

### The examples

**A choice, end to end: `FromTable`.**

Today, its place and order (E `runs.rs:133`, `:76`):
```rust
runs_of!(
    FromTable,
    |run, at| {
        let (_, (statement, node, _), _) = at.world.table_items.get(run.0);
        Some(crate::holes::place_of(*statement, *node))
    },
    |a, b, o| {
        let (_, (xs, xn, _), xa) = o.world.table_items.get(a.0);
        let (_, (ys, yn, _), ya) = o.world.table_items.get(b.0);
        (xs, xn.word())
            .cmp(&(ys, yn.word()))
            .then_with(|| all_terms(xa, ya, o))
    }
);

fn number(place: SourcePlace) -> u64 {
    u64::from(place.statement) << 32 | u64::from(place.node)
}
```
the action and its stage (E `table.rs:173`), and its listing (E
`forms/mod.rs:183`):
```rust
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
pub struct FromTable(pub(crate) Handle<TableItem>);

impl Action for FromTable {
    type Owner = crate::forms::Forms;
    fn stage(self) -> Stage {
        TABLE
    }
}
...
                .perform(crate::table::from_table)
```
After, in `runs.rs`:
```rust
/// A place of the source as the engine compares it: the statement, then
/// the node. No run of the core stands inside a node, so `within` is 0.
pub(crate) fn place(source: SourcePlace) -> Place {
    Place {
        statement: source.statement,
        node: source.node,
        within: 0,
    }
}

impl<'b> Placed<Elaborating<'b>> for FromTable {
    fn place(self, world: &Elaborating<'b>, _: Descriptions<'_>) -> Option<Place> {
        let (_, (statement, node, _), _) = world.table_items.get(self.0);
        Some(place(crate::holes::place_of(*statement, *node)))
    }
}
```
in `table.rs`:
```rust
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct FromTable(pub(crate) Handle<TableItem>);

impl Action for FromTable {
    type Owner = crate::forms::Forms;
}

impl<'b> Choice<Elaborating<'b>> for FromTable {
    const STAGE: Stage = TABLE;
}
```
and the listing:
```rust
                .choose(crate::table::from_table)
```
`from_table` does not change. Two `FromTable` at one place were ordered
by statement, node, then terms; the engine now compares their
`TableItem`s by structure, which derives `ContentOrder` with what it
holds.

**A choice whose function was only its own trial: `DefaultTerm`.**

Today (E `forms/roles.rs:583`, listed at `:66`):
```rust
#[waits]
pub(crate) fn defaulted_term<'w, 'b>(
    action: DefaultTerm,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let _ = attempt(acting, term_required(action, world)).await;
    Ok(())
}

#[waits]
fn term_required<'w, 'b>(action: DefaultTerm, world: &'w Elaborating<'b>) -> Result<(), Refusal> {
...
        .perform(defaulted_term)
```
After: `defaulted_term` goes, and its body is listed, given the `Acting`
every listed function of an action takes:
```rust
#[waits]
pub(crate) fn term_required<'w, 'b>(
    action: DefaultTerm,
    _: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
...
        .choose(term_required)
```

**A run placed at a hole: `Give`** (E `runs.rs`; its `runs_of!` entry
reads `hole_place` of the hole it gives). Today the place is handed a
`described` function; after, it reads `Descriptions`.

After:
```rust
impl<'b> Placed<Elaborating<'b>> for Give {
    fn place(self, world: &Elaborating<'b>, descriptions: Descriptions<'_>) -> Option<Place> {
        world.hole_place(world.givings.get(self.0).hole, descriptions)
    }
}

impl Elaborating<'_> {
    /// Where `hole` stands: where its maker made it, by what it said.
    pub(crate) fn hole_place(&self, hole: Hole, descriptions: Descriptions<'_>) -> Option<Place> {
        let described = match hole.decided() {
            Some(_) => descriptions.of::<DescribedDecided>(hole)?.0,
            None => descriptions.of::<Described>(hole)?.0,
        };
        self.described.get(described).at
    }
}
```
`Described`, `DescribedDecided` and the description's `at` are T3's.

**A hand order of the checker: `ActionTold::order`.**

Today (C `features/actions.rs:1006`, `:1144`):
```rust
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ActionTold {
    /// `member` has a reason of its own to be an action.
    Own { member: Member },
    /// `member` mentions `of` where it runs.
    Mentions { member: Member, of: Member },
    /// `member` read `of` as no action.
    ReadAsNone { member: Member, of: Member },
}

impl ActionTold {
    /// The order what was told is read in: by what it is, then by its
    /// members, which the frame numbers.
    fn order(&self, other: &ActionTold) -> std::cmp::Ordering {
        let key = |told: &ActionTold| match *told {
            ActionTold::Own { member } => (0, member, member),
            ActionTold::Mentions { member, of } => (1, member, of),
            ActionTold::ReadAsNone { member, of } => (2, member, of),
        };
        key(self).cmp(&key(other))
    }
}
...
    /// What the members' attempts told of actions, in the order of what
    /// each is (`ActionTold::order`).
    pub fn actions_told_items(&self, told: ActionsToldSet) -> Vec<ActionTold> {
        self.action_sets
            .items_by(told.0, ActionTold::order)
            .into_iter()
            .copied()
            .collect()
    }
```
After:
```rust
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub enum ActionTold {
    /// `member` has a reason of its own to be an action.
    Own { member: Member },
    /// `member` mentions `of` where it runs.
    Mentions { member: Member, of: Member },
    /// `member` read `of` as no action.
    ReadAsNone { member: Member, of: Member },
}
...
    /// What the members' attempts told of actions, in the order by
    /// structure.
    pub fn actions_told_items(&self, told: ActionsToldSet) -> Vec<ActionTold> {
        let contents = Contents::of(self.stores());
        self.action_sets
            .items_by(told.0, |one, other| one.content_cmp(other, &contents))
            .into_iter()
            .copied()
            .collect()
    }
```
The order is the same: the variants as declared, then the members, a
member compared as its place.

**A sort by a formatted handle: `stated_mentions`.**

Today (C `world.rs:288`):
```rust
    pub fn stated_mentions(&self) -> Vec<Term> {
        let mut read: Vec<(String, Term)> = self
            .stated_reads
            .entries_once_ended()
            .into_iter()
            .filter_map(|((stating, named), found)| {
                let (_, _, mention) = found?;
                Some((format!("{stating:?} {named:?}"), mention))
            })
            .collect();
        read.sort_by(|left, right| left.0.cmp(&right.0));
        read.into_iter().map(|(_, mention)| mention).collect()
    }
```
After: it takes `&mut self`, as `Filled::entries_once_ended` does, and
sorts the key by structure:
```rust
    pub fn stated_mentions(&mut self) -> Vec<Term> {
        let mut read: Vec<(RoleRead, Term)> = self
            .stated_reads
            .entries_once_ended()
            .into_iter()
            .filter_map(|(role, found)| Some((role, found?.2)))
            .collect();
        let contents = Contents::of(self.stores());
        read.sort_by(|left, right| left.0.content_cmp(&right.0, &contents));
        read.into_iter().map(|(_, mention)| mention).collect()
    }
```
`RoleRead` is the key `(Stating, Option<Global>)`, which derives
`ContentOrder`. Its one caller (E `measure.rs:577`, in `freeze`) reads
it once the machine is dropped, through a new `Elaborating::world_mut`.
The bytes of a frozen block that states roles change once, and its
`frozen:` digest with them, the same in every order.

**A term in the store its source names: `Closure`** (C `values.rs:203`).
A `Term` and a `Site` are numbers of their store alone, and each block
is a store of its own, so the kind of the handle does not say where it
is. What holds one holds its source beside it, in an earlier field: that
field is marked `#[store]`, and the fields after it compare inside the
store it names (`luminus_structures`, `NamesLocalStore`,
`Contents::within`). They compare only where the two sources were equal,
so one store serves both sides.

Today:
```rust
/// A term read under an environment.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Closure {
    pub source: Source,
    pub instance: Instance,
    pub term: Term,
    pub environment: Environment,
}
```
After:
```rust
/// A term read under an environment.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct Closure {
    /// The store `term` is a node of.
    #[store]
    pub source: Source,
    pub instance: Instance,
    pub term: Term,
    pub environment: Environment,
}

/// The store of terms a source names: the block in work, the store that
/// grows, or the imported block, by its handle.
impl NamesLocalStore for Source {
    fn store<'a>(&self, contents: &Contents<'a>) -> &'a dyn LocalStore {
        match *self {
            Source::Work => contents.local::<InWork>(),
            Source::Written => contents.local::<Grown>(),
            Source::Imported(held) => &*contents.get(held).0,
        }
    }
}

/// What names the block in work, and the store of terms that grows,
/// among the world's local stores (`contents!`).
pub struct InWork;
pub struct Grown;
```
and the world's line (C `waiting.rs`, beside `Runs`):
```rust
luminus_rules::contents!(World<'_>:
    compared, asked, scopes, action_sets, told_sets, tables, faults,
    store.values, store.terms, store.held, layouts.layouts, properties.bounds,
    // every `Arena`, `Interned` and `InternedSets` of the world, as T1 lists them
    ; local: InWork = block, Grown = store.written
);
```
`Contents::get` (the content of a handle, as the order by structure reads
it) is `luminus_structures`'. `Held` compares by its block's content
(`Block::content_order`), so two imported blocks compare by what they
hold. It writes that order by hand: no derive reaches into an
`Arc<Block>`, and no crate but `std` may give `Arc<Block>` a trait of
another crate. The structure test lists it beside `form.rs`'s
(`HAND_ORDERS`).

In `luminus_terms`, the two stores say how a term and a site of theirs
compare, and the two handles ask the store in force; these are the hand
orders of `form.rs` the structure test lists (`HAND_ORDERS`):
```rust
impl ContentOrder for Term {
    fn content_cmp(&self, other: &Self, contents: &Contents<'_>) -> Ordering {
        contents.in_local_store(TypeId::of::<Term>(), self.word(), other.word())
    }
}

impl ContentOrder for Site {
    fn content_cmp(&self, other: &Self, contents: &Contents<'_>) -> Ordering {
        contents.in_local_store(TypeId::of::<Site>(), self.word(), other.word())
    }
}

/// A frozen block: a term by a walk of both from their roots, form by
/// form (its tag, its data, then its parts in order), a site by its
/// index, which freezing numbers as its walk meets it.
impl LocalStore for Block { /* … */ }

/// The store that grows: a term by the same walk, an unknown in it by its
/// own order (a hole by what its maker said); a site by where it was made
/// (`SiteMade`): a place, then the unknown told, then a path, whose second
/// site is of the block the first one's mention names (`OfSite`).
impl<U: ContentOrder> LocalStore for GrowingTerms<U> { /* … */ }
```
`Term::word` and `Site::word` give the `u64` a store reads back, and are
read only by the two stores' `compare`.

**What may hold a hole, read in order: `ToldSet`** (C `table.rs:160-170`,
`:498-535`; `features/block.rs:463-488`). A kind's site is a `Name`, and a
level's site may be made by an unknown told at levels of its own
(`SiteMade::Told`), so what is told of the levels holds holes, which only
the engine compares. The block's try reads the set in order through it
(`luminus_rules::in_order`), and every reader takes the items so read.

Today:
```rust
impl ToldSet {
    /// What the set holds, in the order of what each is.
    pub(crate) fn items(self, world: &World<'_>) -> Vec<Told> {
        world
            .told_sets
            .items_by(self.0, |first, second| world.told_order(first, second))
            .into_iter()
            .copied()
            .collect()
    }
}
...
pub(crate) fn settle(world: &World<'_>, told: ToldSet, definable: &[Site]) -> Result<Table, Refused> {
    let mut settling = Settling::new(world, definable);
    let mut table = settling.read(&told.items(world))?;
...
fn settle<'w, 'b>(world: &'w World<'b>, told: ToldSet) -> Result<Settled, Refusal> {
    let items = luminus_rules::Array::of(told.items(world), world);
```
After (`told_order` goes):
```rust
/// What the rules told of the block's levels, in the order by structure,
/// which the engine reads: a site in it may be a hole's (`in_order`).
#[waits]
pub(crate) fn told_items<'w, 'b>(told: ToldSet, _: &'w World<'b>) -> Array<Told> {
    in_order(told.0).await
}
...
pub(crate) fn settle(world: &World<'_>, told: &[Told], definable: &[Site]) -> Result<Table, Refused> {
    let mut settling = Settling::new(world, definable);
    let mut table = settling.read(told)?;
...
fn settle<'w, 'b>(world: &'w World<'b>, told: ToldSet) -> Result<Settled, Refusal> {
    let items = told_items(told, world).await;
    ...
    table::settle(world, items.read(world), definable.read(world))
```
`Told` derives `ContentOrder`, its sites `Name`s (T1), `Blame` and
`Level` by structure.

### The rules

**Places.** Each `runs_of!` entry becomes an
`impl<'b> Placed<Elaborating<'b>>` in `runs.rs`, its place through
`place(SourcePlace)`; its order goes, with `all_terms`, `pairs` and
`Ordered`.

| Kind | Place |
|---|---|
| `ElaborateMember`, `EndBlock` | `None` |
| `Elaborate` | `Some(place(world.elaborated_place(self)))` |
| `FromTable` | the call's node, as the example |
| `Give`, `FindKind`, `Decide`, `FromHypothesis` | `world.hole_place(hole, descriptions)`, as `Give` |
| `Defaulted`, `DefaultTerm` | `world.term_place(term, descriptions)`: the place of the hole the term is |
| `Unify`, `Taught` | `first_place` of the pair's holes as written (`heads_as_met`), each by `hole_place` |
| `Equate` | none: it goes with T3 |

A place reads the datum, the world and what makers said; never whether a
hole is told. A test action (`Played` in E `tests.rs`, C `holes.rs`)
answers `None`.

**Choices.** For each of the six, `fn stage` (and `holds_to_end`) leaves
`impl Action`, which keeps `Owner` and `subject`; an
`impl<'b> Choice<Elaborating<'b>>` says `const STAGE` (and
`const HOLDS_TO_END: bool = true` for `FromHypothesis`, with its doc
comment); the type derives `ContentOrder`; the listing says `.choose`.

| Choice | Listed today | After |
|---|---|---|
| `Decide` | `.perform(crate::decided::decided)` | `.choose(crate::decided::decided)`; its `attempt`s stay |
| `Defaulted` | `.perform(entries::defaulted)` | `.choose(entries::default_required)`, which gains `_: Acting`; `defaulted` goes |
| `DefaultTerm` | `.perform(defaulted_term)` | `.choose(term_required)`, as the example |
| `FromHypothesis` | `.perform(crate::hypothesis::from_hypothesis)` | `.choose(..)`; its `attempt` per candidate stays |
| `FromTable` | `.perform(crate::table::from_table)` | `.choose(..)`, as the example |
| `Taught` | `.perform_reading_absence(unify::taught)` | `.choose(unify::taught)`, its body `unified((action.0, true), acting, world)` with no `attempt` |

Only a function whose whole body is `let _ = attempt(acting, body).await;
Ok(())` loses its trial. An `attempt` inside a choice that does more
(E `decided.rs:182`, `:197`; `hypothesis.rs`, one per candidate) stays.

**The order by structure.** `#[derive(ContentOrder)]` goes on every type
a choice, a `Solution` value, a head or a description reaches, and on a
key a hand order sorted. Beyond the crates' own types:
- a member, a statement, a node or a token of the syntax is a place, and compares as one: `Member` derives `ContentOrder`; `luminus_syntax` says `impl InText for NodeOfStatement` and `for TokenOfStatement`, which orders their ids by index;
- a term, a site and an unknown of `luminus_terms` compare by what they are: `Term` by a walk of its store from its root, a hole in it by `Contents::holes`; `Site` by where it was made (`SiteMade`, through `Contents::store`). These are the hand orders `luminus_terms/src/form.rs` writes, listed in the structure test (`HAND_ORDERS`). Another hand order is brought back.

**`order.rs` and `Equation::order`.** Delete `order.rs`, its `mod` line,
and the `fn order` of `impl Equation for Equate`; the rest of that impl
is T3's.

**A handle of a local store.** A `Term` or a `Site` is compared only
inside a structure that holds, in an earlier field marked `#[store]`, what
names its store (the example):
- a structure that holds a `Source` and a `Term` (`Closure`, `Asked`, `Whole`): `#[store]` on `source`, which comes before the term; move the field up where it does not.
- a structure that holds a `Term` and no source: it holds a term of one store its world always reads (the store that grows, for the core's own data): it names it in a field of its own, or its hand order is brought back.
- `Global` holds a `Member` and no term: it needs no `#[store]`.
- a world names its local stores after `; local:` in its `contents!`, each by a type of its own, as the example.

**What may hold a hole, read in order.** A rule never builds `Contents`
to sort what may hold a hole: it reads the set through the engine,
`in_order(set).await`, and hands the items down (the example). Where
nothing sorted can hold a hole (`ActionTold`, members; `RoleRead`),
`items_by` with `Contents::of(world.stores())` stays.

**Hand orders of the checker.** Each becomes the order by structure,
`a.content_cmp(&b, &Contents::of(world.stores()))`, read where the order
is used; the hand function goes:
- `ActionTold::order`: the example;
- `told_order` (C `table.rs:198`): `Told` derives `ContentOrder`, and its set is read by `told_items` through the engine (the example);
- `scope_order` (C `holes.rs:290`): goes with `told_order` and `order.rs`; `Scope` and what it holds derive `ContentOrder`;
- `at_order`, `level_order`, `instance_order`, `source_order` (C `values.rs`): `World::level` sorts its atoms by `(at, Reverse(steps))` by structure, an `At`'s site by where it was made;
- `table.rs:576`, a `BTreeMap<Site, _>`: a `Map`, walked in the order of `definable`, the block's sites as its frozen block lists them.

**`#[derive(PartialOrd, Ord)]`.** On a type that is a `Datum`
(`MemberFact`, `LevelsTold`, `ActionsTold`, `ActionsStated`; E
`KindFound`, `Ended`, `Verdict`) it goes: a fact needs no order. On a
type of numbers and places whose order is read (`Occurs`, `Bound`,
`Clock`, `Blame`, `Reason`, `PathNode`, `Below`, `class::Answer`) it
stays.

**`.index()` and `.word()`.** A place keeps its order; a handle has none:

| Read of | Is | Its order |
|---|---|---|
| `Member::index`, a statement, `StatementCursor::word`, a syntax `Node` or `Token`, `SourcePlace` | a place | kept |
| `Handle<T>::word` | a handle | none; clippy refuses it |
| `Site::index`, `Unknown::index` | numbered as made | none; `Site::index` only as an index into its own block's array (`table.rs:1219`) |
| `Import::index`, a slot of `import_ways` | a slot of a frozen block's table | kept |

### Do not
- Write an order by hand where a derive gives it, or sort by `{:?}`.
- Order by a `Handle`, a `Site`, an `Unknown`, a hole or a word.
- Give a choice a place finer than its node to break a tie: the engine breaks ties by structure. Write `within` other than 0.

### Left to others
The derive line of `Datum`, `Value`→`Datum` and `require`'s `&[]`: T1.
`Equation`→`Solution`, `Absence`, `heads_as_met`, the description types:
T3. `Question::order`, `Order`, `Half`, `attempt_in`: T5. `Site`'s own
`Ord` and the levels of `luminus_terms`: T6.

### To bring back
- A hand order of `ContentOrder` other than `luminus_terms/src/form.rs`'s.
- **The sites of an `Instance`** (C `values.rs`, `InstanceNode { parent, site }`), settled: a node holds, before its site and marked `#[store]`, the block whose store holds the site (`sites`): `Source::Work` for a mention read from the block in work, else the imported block the mention is in, as `source.members()` gives it where the node is made (`Store::instance(parent, sites, site)`). So `Instance` derives its order, and no walk asks a store which block a site's mention names.
- **Where the block in work's sites are.** A term of `Source::Work` is a node of the frozen block, one of `Source::Written` of the store that grows; but the sites of the block in work, whichever source writes them, are where `World::work` reads them: the store that grows where the world elaborates, the frozen block otherwise. One `World` type does both, and sorts levels itself in the elaboration, so no `contents!` line can say it once for the type. The two local stores a source names (`InWork`, `Grown`) are values of the world that hold its role, and send a term to their own store and a site to the block in work's, each found through the world's `contents!` by a name of its own (`TheBlock`, `TheGrowing`); none refers back into the world.
- **Two stores of one kind.** `contents!` finds a store by the kind of its handle, so two stores of a world that hold one type would read each other's handles. Each holds a type of its own, a structure of one field (C `orders`, `import_ways` beside `store.magnitudes`, three of `Box<[u32]>`).

## T3. The unifier on `head`

The core's unifier (E `unify.rs`, `rename.rs`, `holes.rs`) stops reading
whether a hole is told. `as_they_are`, `any_filled`, `lead`,
`Lead::told_first`, `ReadsAbsence` and `Absence` go. Where the pair as it
stands tells nothing, the rule reads the first hole its reading lacks by
`head::<Solved>(hole)`, which waits in place until the hole's class has a
head, and reads the pair again. A binding becomes a variable with its
definition beside it (form C), so `left_out` decides from the scope
alone. `impl Equation for Equate` becomes `impl Solution for Solved`, and
the equation is listed by `.equation::<Solved>(unify::equate)`. Whether a
rule alone decides a hole moves into the types of descriptions.

| Kind of site | Where | Count (pattern) |
|---|---|---|
| `as_they_are`, `any_filled` | E `unify.rs:444`, `:405` | 2 |
| `lead::<` | E `unify.rs` 327, 524, 601 | 3 |
| `told_first` | E `unify.rs` 524, 601, `tests.rs:314`; C `holes.rs:1005` | 4 |
| `Absence` | E `unify.rs` 154, 189, 202, 378, 421, 586 | 6 |
| `ReadsAbsence` | E `unify.rs:184`; C `features/conversion.rs:92` | 2 |
| `perform_reading_absence` | E `lib.rs:257`, `:265` | 2 |
| `impl Equation` | E `unify.rs:107` | 1 |
| `decided_by_its_rule` | E `unify.rs` 118, 353, 552, 595, 669; `rename.rs:1413`; `holes.rs` 604, 942; `block.rs:595`; `faults.rs:115` | 11 |
| `description(` read raw | E `rename.rs` (`sees`, `made_under`, `decided`, `left_out`) | 4 |
| the census's sites in `rename.rs` | `node_as_it_stands`, `Head::Hole`, `Head::KindHole`, `identical` | 22 |

### The examples

**Going on through a hole: `as_they_are` and `any_filled` become
`head`.**

Today (E `unify.rs:370`):
```rust
/// `told`, with those of `holes` that lead to a value, read as they are
/// all at one instant (`as_they_are`); where none of them does, read so
/// again once any of them is filled (Agda's `UnblockOnAny`): one wait for
/// the set, and one reading again for each hole of it filled. A pair waits
/// only on holes the reading has not told, so the reading grows.
#[waits]
fn read_told<'w, 'b>(
    (holes, told): (Array<Cell>, Array<Cell>),
    absence: Absence,
    world: &'w Elaborating<'b>,
) -> Array<Cell> {
    let checker = &world.world;
    let region = region().await;
    let cells = region.freeze(
        &holes
            .read(checker)
            .iter()
            .copied()
            .filter(|cell| cell.hole().is_some() && !told.read(checker).contains(cell))
            .collect::<Vec<Cell>>(),
    );
    let holes = region.freeze(
        &cells
            .iter()
            .filter_map(|cell| cell.hole())
            .collect::<Vec<luminus_rules::Hole>>(),
    );
    let [first, others @ ..] = holes else {
        unreachable!("a pair no rule fits waits on a hole its reading has not told");
    };
    let before = told.read(checker).len();
    let told = read_now((holes_array(cells, world), told), absence, world).await;
    if told.read(checker).len() > before {
        return told;
    }
    any_filled(*first, others).await;
    read_now((holes_array(cells, world), told), absence, world).await
}
```
and `read_now` (`unify.rs:96`), which reads 64 holes at a time with
`as_they_are`.

After (`holes_array` and `read_now` go):
```rust
/// `told`, with the first of `holes` it does not hold, once that hole's
/// class has a head (`head`): the rule waits there, in place, and the
/// pair is read again. No reading answers while the first hole it found
/// open stays open, so waiting on that one alone wakes the rule exactly
/// where a wait on any of them would have answered. A pair waits only on
/// holes its reading has not told, so each wait grows the reading by one.
#[waits]
fn read_told<'w, 'b>(
    (holes, told): (Array<Hole>, Array<Hole>),
    world: &'w Elaborating<'b>,
) -> Array<Hole> {
    let checker = &world.world;
    let Some(&first) = holes
        .read(checker)
        .iter()
        .find(|hole| !told.read(checker).contains(hole))
    else {
        unreachable!("a pair no rule fits waits on a hole its reading has not told");
    };
    let _: Solved = head(first).await;
    told.with(first, checker)
}
```
Around it, in `unified`, which takes `acting: Acting` where it took
`absence: Absence`:
```rust
// unify.rs:235, the trial of what a branch taught, at its barrier: a
// hole with a value there is read through and compared.
if let Unification::Solve { hole, .. } = said
    && taught
    && !told.read(checker).contains(&hole)
    && settled_value::<Solved>(acting, hole).await.is_some()
{
    told = told.with(hole, checker);
    continue;
}
// unify.rs:323, in that trial each hole met is read once it has a head.
Unification::Waits(holes) if taught => {
    for index in indices(0..holes.read(checker).len()) {
        let hole = holes.read(checker)[index];
        let _: Solved = head(hole).await;
        told = told.with(hole, checker);
    }
}
```

**The type of the hole solved: `Lead::told_first` becomes `head`.**

Today (E `unify.rs:509`, and its copy in `pruned`, `:598`):
```rust
/// The type a hole is told first, a term at its scope: the unifier's copy
/// (`Lead::told_first`).
#[waits]
fn type_told<'w, 'b>(
    (question, type_): (Unify, Option<Cell>),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let checker = &world.world;
    let malformed = move || checker.member_fault(checker.unify_member(question), Wrong::Malformed);
    let Some(type_) = type_ else {
        return Err(malformed());
    };
    let Some(type_) = type_.hole() else {
        return Err(malformed());
    };
    match lead::<Lead>(type_).await.told_first(checker) {
        Solution::Scoped(term, _) => Ok(term),
        _ => Err(malformed()),
    }
}
```
After, one function for both callers:
```rust
/// The type of a hole, at its head (`head`): a term at the hole's scope
/// whose parts are mentions of the type's part holes. A part met where a
/// solution or a prune renames it is a hole met, as any.
#[waits]
fn type_read<'w, 'b>(
    (question, type_): (Unify, Hole),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let checker = &world.world;
    match checker.solution(head::<Solved>(type_).await) {
        SolutionNode::Scoped(term, _) => Ok(term),
        _ => Err(checker.member_fault(checker.unify_member(question), Wrong::Malformed)),
    }
}
...
    // in `unified`, `Unification::Solve`:
    let type_ = match (spine, entry.type_) {
        (0, _) => None,
        (_, Some(type_)) => Some(type_read((question, type_), world).await?),
        (_, None) => return Err(malformed()),
    };
    // in `pruned`:
    let type_ = match entry.type_ {
        Some(type_) => Some(type_read((question, type_), world).await?),
        None => None,
    };
```

**The language's equation: `impl Equation for Equate` becomes
`impl Solution for Solved`.**

Today (E `unify.rs:89`, listed at `lib.rs:263`):
```rust
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Equate(pub(crate) Handle<(Solved, Solved)>);
...
impl Action for Equate {}

impl<'b> Equation<Elaborating<'b>> for Equate {
    fn equating(first: ValueId, second: ValueId, world: &Elaborating<'b>) -> Equate {
        Equate(
            world
                .equations
                .intern((Solved::of(first), Solved::of(second))),
        )
    }
    /// A hole its rule alone decides (`Stands::decided_by_its_rule`).
    fn decided(description: ValueId, world: &Elaborating<'b>) -> bool {
        let hole: Hole = *world.described.get(Handle::of(description));
        hole.stands.decided_by_its_rule()
    }
    fn hole(hole: Cell, world: &Elaborating<'b>) -> ValueId {
        world.world.solved(Solution::Hole(hole)).id()
    }
    fn shape(value: ValueId, world: &Elaborating<'b>, parts: &mut Vec<ValueId>) -> Shape {
        world.world.solution_shape(Solved::of(value), parts)
    }
    /// The order of solutions by what they hold (`order.rs`).
    fn order(
        first: ValueId,
        second: ValueId,
        world: &Elaborating<'b>,
        described: &dyn Fn(Cell) -> ValueId,
    ) -> Ordering {
        crate::order::solutions(
            Solved::of(first),
            Solved::of(second),
            crate::order::Ordered { world, described },
        )
    }
}

#[waits]
pub(crate) fn equate<'w, 'b>(
    action: Equate,
    _: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let (first, second) = *world.equations.get(action.0);
    same_solutions((first, second), &world.world).await
}
// listed: .equation::<Equate>().perform(unify::equate)
```
After (`Equate`, `world.equations` and its `runs.rs` line go):
```rust
/// The values a hole is told, as the engine's holes read them: another
/// hole of its scope, a term written under its scope, or a kind
/// (`luminus_checker`, `holes.rs`). Each is read off the value alone.
impl<'b> Solution<Elaborating<'b>> for Solved {
    /// A node of the store that grows with a hole for each part, at the
    /// scope of the hole, or a kind.
    type Head = SolvedHead;
    /// A part of an imitation is a hole any rule may tell.
    type Described = Described;

    fn hole(hole: Hole, world: &Elaborating<'b>) -> Solved {
        world.world.solved(SolutionNode::Hole(hole))
    }

    fn shape(self, world: &Elaborating<'b>, parts: &mut Vec<Solved>) -> Shape<SolvedHead> {
        world.world.solution_shape(self, parts)
    }

    fn with_parts(head: SolvedHead, parts: &[Solved], world: &Elaborating<'b>) -> Solved {
        world.world.with_parts(head, parts)
    }

    fn depth(self, world: &Elaborating<'b>) -> u32 {
        world.world.solution_depth(self)
    }

    /// The part `index` of the imitation of `of` at `head`: a hole any
    /// rule may tell, at the scope the head gives that part, standing
    /// where `of` stands.
    fn part(
        of: Hole,
        head: SolvedHead,
        index: u32,
        world: &Elaborating<'b>,
        descriptions: Descriptions<'_>,
    ) -> Described {
        let scope = world.world.part_scope(head, index);
        Described(world.described.intern(HoleDescription {
            stands: Stands::Part { of, head, index },
            at: world.hole_place(of, descriptions),
            scope,
            type_: None,
            gives: None,
            under: world.world.scope_taught(scope),
        }))
    }
}

/// That two values of one hole are one, where the engine cannot take the
/// pair apart: two heads that differ, or a value that is `Other` or
/// `Waits` (`luminus_checker::same_solutions`, which requires
/// `Converts`).
#[waits]
pub(crate) fn equate<'w, 'b>(
    first: Solved,
    second: Solved,
    _: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    same_solutions((first, second), &world.world).await
}
// listed: .equation::<Solved>(unify::equate)
```
What the checker gives it (C `holes.rs`), new, by signature:
```rust
/// What a head of a solution is besides its parts: a node of the store
/// that grows, its parts left out, with the scope it stands at, or a
/// kind. Interned in the world; a head at another number of parts is
/// another head.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct SolvedHead(Handle<HeadOfSolution>);

impl World<'_> {
    /// What the holes read of `solved` (`Solution::shape`), off the value
    /// alone, with no wait: a hole is `Shape::Hole`; a kind is a head
    /// with no part; a term is read at its head as written, no hole read
    /// through, and folded so that one class has one head:
    /// - an `Equal` is folded to what it stands for, its row;
    /// - a proof to the head "a proof of `P`", by its type;
    /// - a number to its value (`Natural` beside `Offset` is one head);
    /// - a mention of a hole, and a value whose head waits on one once
    ///   what opens is opened, are `Shape::Waits`;
    /// - a call that opens to a `match` stuck on a variable, and a call of
    ///   the block in work, are `Shape::Other`;
    /// - every other value is a head over its parts, pushed in order.
    /// O(the nodes opened to reach the head).
    pub fn solution_shape(&self, solved: Solved, parts: &mut Vec<Solved>) -> Shape<SolvedHead>;

    /// `head` over `parts`: its node written with each part's term, a part
    /// that is a hole written as its mention at the part's scope.
    pub fn with_parts(&self, head: SolvedHead, parts: &[Solved]) -> Solved;

    /// How deep a solution goes: the height of its shape's tree, kept
    /// beside each solution as it is made, so each part is below it.
    pub fn solution_depth(&self, solved: Solved) -> u32;

    /// The scope of the part `index` of `head`: the head's scope, under
    /// the binders the head opens above that part.
    pub fn part_scope(&self, head: SolvedHead, index: u32) -> Scope;
}
```

**`left_out` with form C.**

Today (E `rename.rs:2026`):
```rust
    #[waits]
    pub(crate) fn left_out(self, cell: Cell) -> Result<&'w [bool], Wrong> {
        let described: luminus_structures::Handle<crate::holes::Hole> =
            luminus_rules::description(cell).await;
        let scope = self.described.get(described).scope;
        let store = self.store();
        let values = self
            .region
            .freeze(&store.environment_values(self.world.scope_environment(scope)));
        let mut left_out = Array::new();
        for place in luminus_rules::indices(0..values.len()) {
            let mut value = values[place];
            if let Node::Waits {
                head: Head::Hole { cell, scope },
                spine,
            } = store.node_as_it_stands(value)
            {
                value = self.hole_opened(cell, scope, spine).await?;
            }
            let kept = store.variable_level(value) == Some(place as u32);
            left_out = left_out.with(!kept, self.world);
        }
        Ok(left_out.read(self.world))
    }
```
After:
```rust
    /// Which places of the scope of `hole` its inversion leaves out: those
    /// the scope defines, a binding's variable with its definition beside
    /// it (`luminus_checker`, `World::scope_defined`). Read off the scope
    /// alone: a place is left out by what the scope says, never by whether
    /// a hole is told. The inversion maps a place left out to the variable
    /// the mention gives it there, where it gives one. O(the scope).
    #[waits]
    pub(crate) fn left_out(self, hole: Hole) -> &'w [bool] {
        let scope = entry(hole, self.world).await.scope;
        self.region.freeze(&self.world.scope_defined(scope))
    }
```
and in the checker (C `holes.rs`):
```rust
    /// For each variable of `scope`, by level, whether the scope holds a
    /// binding's definition beside it (`scope_given`). O(the refinements
    /// of the scope).
    pub fn scope_defined(&self, scope: Scope) -> Vec<bool>;

    /// The refinements of `scope` a branch taught, the definitions left
    /// out: what a hole made at `scope` is made under (`Hole::under`).
    pub fn scope_taught(&self, scope: Scope) -> Refinements;
```

**Whether a rule alone decides a hole, in the types.** The one
description of today splits by what it makes (E `holes.rs`):
```rust
/// What the maker of a hole any rule may tell says of it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct Described(pub(crate) Handle<HoleDescription>);

/// What the maker of a hole its rule alone decides says of it: a node's,
/// a binding's, a kind the language's rule finds, a type its maker tells
/// (`Stands::decided_by_its_rule`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct DescribedDecided(pub(crate) Handle<HoleDescription>);

impl<'b> Description<Elaborating<'b>> for Described {
    type Made = Hole;
    fn place(self, world: &Elaborating<'b>) -> Option<Place> {
        world.described.get(self.0).at
    }
}

impl<'b> Description<Elaborating<'b>> for DescribedDecided {
    type Made = DecidedHole;
    fn place(self, world: &Elaborating<'b>) -> Option<Place> {
        world.described.get(self.0).at
    }
}

/// What the maker of `hole` said it is, of the type its maker made it
/// with.
#[waits]
pub(crate) fn entry<'w, 'b>(hole: Hole, world: &'w Elaborating<'b>) -> HoleDescription {
    let described = match hole.decided() {
        Some(_) => description::<DescribedDecided>(hole).await.0,
        None => description::<Described>(hole).await.0,
    };
    *world.described.get(described)
}
```
A `HoleDescription` keeps where its hole stands (`at`), written by its
maker from `made_at(stands)`, so its place is read with no other hole.

### The rules

**Reads of holes.**
- `as_they_are` and `any_filled` (`read_told`, `read_now`): the example. Nothing else reads which of a set of holes is told.
- `lead::<Lead>(hole)`: `head::<Solved>(hole)`, awaited for its effect where the code only waits (`let _: Solved = ..`). A read that took the lead's form (`type_told`, `pruned`) reads the imitation's (`type_read`).
- a read of absence in the trial of what a branch taught (`Taught`, a choice, at its barrier): `settled_value::<Solved>(acting, hole)`. A class of values that all wait settles at its least value by structure, so the hole is read through there and not solved.
- `Absence` in a signature: `Acting`; `absence.acting()` becomes the `acting` handed in.
- `.perform_reading_absence(unify::unify)`: `.perform(unify::unify)`. `.perform_reading_absence(unify::taught)` is T2's `.choose`. `impl ReadsAbsence` for `Unify` (C `conversion.rs:92`) and `Taught` go.
- `Lead` (C `holes.rs:114-149`, exported at `lib.rs:111`) goes with `told_first`. A test that read what was told first reads `head::<Solved>`, or `settled_value` where it runs at a barrier.

**The solution and its equation.**
- `impl Equation for Equate`: the example. `.equation::<Equate>().perform(unify::equate)` becomes `.equation::<Solved>(unify::equate)`.
- `solution_shape` reads no hole and waits on nothing: it is a function of the value. Where today's reading of a head would wait (a call of the block in work, a fact of the block), the value is `Shape::Other`; where it would wait on a hole, `Shape::Waits`. What it says of a value never changes.
- `solution_depth` is kept beside each solution as it is made, from its shape's parts, so a part folded from outside the term (an `Equal`'s row) is below it by construction.
- `Solved`, `SolutionNode`, `SolvedHead` and what they hold derive `ContentOrder` (T2's rule; T3 writes these lines with the types).
- a head is its shape alone: a node of the store that grows with each part written as the lowest sort, which stands under no binder (`GrowingTerms::with_parts`, one level, over `Form::parts_as`'s one table), with the depth it is read at; no scope, since every value of a class stands at the class's scope, so two values of one shape from two parents are one head. `with_parts` writes a part that is a hole as its mention, each variable in place, and `solution_shape` reads such a mention as that hole, so the imitation's parts are its part holes.
- what `with_parts` writes names no scope: `SolutionNode::Rebuilt`, a term read at the scope of the class it is told to (the imitation, and the value a class is settled at). A part of a value under binders of its node is `SolutionNode::Bound`, which keeps the value and the part's index (`Binding`), its scope read only where the equation needs it (`solution_scope`, which evaluates the binders' types). A reader takes a solution's term by `World::solution_term`, never by matching `Scoped`.
- what is a head, by the term as written: a variable and a chain of applications and projections down to one; a mention of a member; a call conversion does not open, read off the declaration of another block at once (a `type`, a constructor, an external, a definition held shut); a sort, a function type, a tuple type, a tuple, a number, an offset, a list. A mention of a hole, and a chain down to one, is `Waits`, and so is a call that may open where its term mentions a hole. An `Equal` (compared by its row), a function (by eta), a call of the block in work or of a definition that opens, a `match`, a sequence, and the forms only the checker writes are `Other`.
- the folds: a number, an offset and the constructors of the `Natural` (`Known::Natural`, read off another block at once) are `HeadOfSolution::Zero`, or `Successor` of one part, the number one less; a proof a decider or a hypothesis tells is `SolutionNode::Proof`, which is `Other`, and so is a value whose head says it is a proof at once (`World::gives_proof_at_once`, `variable_shape`); a variable a branch taught is `Other`, and one a binding defines `Waits`.
- the equation (`same_solutions`) reads a hole as its mention at the scope, each variable in place: the engine equates a value that waits with its class's least hole.
- `solution_depth` is the depth of a term kept with its node in the store that grows (`GrowingTerms::depth`): one more than its deepest part, a number as many more as its magnitude up to `2^31`, so a number's predecessor lies below it. Past `2^31`, a number taken apart as a successor is the fault `Unmeasured`, a refusal.
- `part_scope(scope, head, index, before)`: `Solution::part` is handed the part holes of the imitation made before it, and a part under binders of the head stands at `of`'s scope with each binder above it bound at the mention of the part hole of its type. No evaluation, so no barrier.

**Descriptions and makers.**
- whether a hole is decided (`decided_by_its_rule` through `entry`, `Unifying::decided`, `unify.rs::decided_by_its_rule`): `hole.decided().is_some()`, no description read. `Stands::decided_by_its_rule` stays, read by the maker alone, to choose the description's type.
- a maker (`made`, `made_under`, `told`, `made_giving`, `described_made`): interns the `HoleDescription` with `at`, and makes it as `DescribedDecided` where `stands.decided_by_its_rule()`, else as `Described`. A maker whose caller decides the hole itself (`told`, a `Binding`, a `Kind` of a function type) gives back the `DecidedHole`; `Elaborate` holds one, and its forms `decide` it. `decide` and `bound` take a `DecidedHole` only.
- a raw `luminus_rules::description(hole)` (`rename.rs` `sees`, `made_under`, `decided`, `left_out`): `entry(hole, world)`.
- E `block.rs:595`: `match at.decided() { Some(decided) => bound::<Solved>(decided), None => settled_value::<Solved>(acting, at) }`.
- a maker writes a `HoleDescription` through `Elaborating::description`, which reads `at` off the standing (`made_at`); a caller that decides the hole itself makes it by `made_decided` (a binding's hole, the kind of a function type through `function_type_kind_hole`, `told`). `Give` and `FindKind` hold the `DecidedHole`.
- `At::hole` stays a `Hole`: an `At` is also made for a hole no form decides (a call's binder in `table.rs`, an operand in `operators.rs`). `forms::written`, where a form decides its node, reads it as decided, and refuses as malformed where it is not.
- a part of an imitation stands as `Stands::Part { of, head, index }`, any rule may tell it, and its `at` is where `of` stands (`hole_place`); `made_at` gives a part no place, its description does.
- `entry` reads through `entry_in(hole, described)`, which the walks use with the descriptions they hold.

**Form C.**
- `scope_given` (C `holes.rs:220`) keeps the name a variable, and adds what the binding gives it as a definition beside it: a refinement of the variable to the mention of the binding's hole, which records that it is a definition (`RefinementNode::learned`, `Learned::Defined`; `Store::define`, `Store::defined`). `Store::refined`, what a weak head reads, gives only what a branch taught.
- what a branch taught is compared without the definitions: `refinements_extend` reads `Store::taught` of both sides, so a pair read inside a binding sees a hole made outside it. A prune keeps each refinement of a variable it keeps as it was learned (`Store::learn`).
- `scope_defined`, `scope_taught`: new, as the example. `made_giving` and `made` make a hole under `scope_taught`.
- `left_out` reads `scope_defined`; `invert` maps a place left out to the variable the mention gives it there.
- a definition is opened where conversion needs what it stands for, never by the weak head of the variable: the `Head::Variable` arm of `Reader::open_where` (C `evaluate.rs`) opens a refinement a branch taught and not a definition; conversion opens a definition where two heads differ and one is a defined variable (`convert.rs`, `heads`, `Reader::definition_opened`). Two sides at one defined variable compare their spines as they stand.
- a decider that closes a goal over the locals it reads reads a defined local's definition: `written_out` (E `decided.rs`) writes a defined place through, and the walk that waits on each hole (`HolesRead::waiting`) opens a variable a binding defines to its definition where it meets it (`Unifying::defined_through`, `Reader::definition_through`), as Lean's `checkAssignment` expands a let-variable. C `goal_read` reads the closed goal it is given and needs nothing.
- `Reader::holes_read` (C `evaluate.rs`), the read of a value that opens no member's definition (`is_number`, `operation_of`, `type_of`, `written_same`, a canonical visitor that answers, the piece a recursion goes down on), reads a variable a binding defines as its definition, as it read the binding's hole when the name was one. Without it those readers see a bare variable where the base saw the number or the call the binding gave: the cause found for the prototype's 5 `Mismatch` in `fixed_integers.lus`, not run yet.
- `scope_kept` (E `rename.rs:1214`): a value of the scope that waits on a hole at its head gives `Unrenamed::Waits` on that hole, which the rule reads by `head`; it is never taken as bound for want of a value.

### Do not
- Read a hole in a way that answers before the hole has a head, or wait on a set of holes.
- Copy a value told to a hole: a hole met is a mention.
- Hand a walk a function that reads a hole's description.

### Left to others
`#[derive(Datum)]` on `Unify`, `Taught`, `Described`,
`DescribedDecided`, `SolvedHead`, and the renames: T1. `Placed` and
`Choice` for `Unify` and `Taught`, `order.rs`: T2. E `block.rs:601`
(`lead` of a stuck hole, which the engine now reports) and
`faults.rs:115`: T5. Every read of a value outside `unify.rs`,
`rename.rs` and E `holes.rs`: T4. `ContentOrder` of what the
descriptions and solutions hold from other crates (`Term`, `Kind`,
`Scope`, `Refinements`, `Global`, `Class`, `SourcePlace`), `InText` of
the syntax's nodes and tokens, `ContentOrder` of `Unify` and of
`CalleeBinders`: T2.

### Brought back
- **A proof whose head does not say so at once.** A proof is `Other` where a decider or a hypothesis tells it, or where its head says it at once: a member of another block stated to give a proof (`gives_proof`), a constructor of a former that is a proposition (`Equal`, or a sort of the class `Proposition` at the end of its type), a variable whose binder is marked `Proposition` or whose type, in the scope the value names, is such a former. The maker of a hole cannot say it: a binder left out is made before its type is read (its type is a hole the call's question tells, at the arguments before it), and a part hole, a pruned hole and a hole of `_` know less. What is left is a variable whose type is a hole, a call or a former of the block in work, and a proof in a value that names no scope; beside another proof in one class, two heads the tell meets as unequal, which refuses a correct program: the law that two heads are never one (`value_laws`) asks `shape` to give each value its canonical form under its type's kind. The measure counts them; each kind it meets is read at once or told as a proof by the rule that knows.
- **A defined variable waits, a taught one is `Other`.** A variable a binding defines folds to the mention of the binding's hole, `Waits`, so a class that holds it and its value has one head or none; a class of a let-bound name alone settles at a barrier where it was a head before. A variable a branch taught a value is `Other`. The measure counts the reads by head that wait for a barrier for either.

## T4. The checker's reads of a value

A value of the checker may wait on a hole. Read as it stands, it says
"a hole here", which stops being true once the hole is told. After T4 a
value is read in one of three ways: at its weak head
(`Reader::weak_head`), which reads a hole through `head` and waits where
the class has none; by a walk that writes it again, which keeps a hole as
it stands with its scope renamed; or by the unifier (T3). The type of a
node read at its head has no hole case, so a branch on "a hole here"
outside those three does not compile.

| Pattern | C | E |
|---|---|---|
| `node_as_it_stands` | 164 | 27: `rename.rs` 17 (T3), `closure.rs` 8, `views.rs` 2 |
| `Head::Hole` | 16 | 12, all in `rename.rs` (T3) |
| `Head::KindHole` | 16 | 8, all in `rename.rs` (T3) |
| `identical` | 28, 3 of them `fn identical` | 3, all in `rename.rs` (T3) |
| `Lead::of`, `lead::<` | 6: `waiting.rs:364`, `holes.rs` 421, 434, 480, 494, `world.rs:1523` | |

The 40 sites of the census (`engine.md` section 3), by what they become:

| What the code does with the answer | Sites | After | Owner |
|---|---|---|---|
| waits, or reads through once told | C `evaluate.rs` 984, 1034, 1050, 1069, 1083 | the reader reads the hole by `head` | T4 |
| | E `rename.rs` 519, 1341, 1354, 1876, 2041, 2148, 2166, 2172, 2204 | the unifier | T3 |
| an identity shortcut | C `convert.rs` 218, 276 | conversion's private shortcut, as it is | T4 |
| | E `rename.rs:1862` | the unifier's, as it is | T3 |
| writes the hole as a mention | C `canonical.rs:229`, `evaluate.rs:527`, `number_values.rs:687` | the walk that writes a value again | T4 |
| | E `rename.rs` 653, 1704 | the unifier | T3 |
| the same branch, told or not | C `features/functions.rs` 418, 563, `evaluate.rs:430`, `world.rs:1721` | the weak head | T4 |
| | E `rename.rs:443` | the unifier | T3 |
| the unifier solves the hole or hands the pair on | E `rename.rs` 456, 1866, 1867, 1872, 1873, 2067, 2071 | the unifier | T3 |
| | C `convert.rs:291` | conversion that requires, as it is | T4 |
| decided outside the protocol | E `rename.rs` 1226, 2045 | form C; a wait by `head` | T3 |
| | C `features/actions.rs:252` (`Parts::answer`) | read where the share is read | T4 |

### The examples

**The reader, where a value waits on a hole.**

Today (C `waiting.rs:360`):
```rust
        // What a hole was told, at the end of its bindings
        // (`holes.rs`, `Solution`).
        Wanted::Hole(cell) => {
            let hole = cell.hole().ok_or(Refusal::Reason(Reason::NoEntry))?;
            lead::<crate::holes::Lead>(hole).await.id()
        }
```
After:
```rust
        // The hole's imitation: its class's head over a hole for each
        // part, the same in every order (`holes.rs`, `SolutionNode`).
        Wanted::Hole(hole) => Erased::of(head::<Solved>(hole).await),
```
The reader's four reads of the reply (C `holes.rs` `form_through`,
`hole_opened`, `holes_told`, `kind_opened`) and `world.rs:1523` read it
as `Solved` where they read `Lead::of(..)`, and open it as they opened
the lead: `hole_opened` evaluates the imitation's term under the scope,
and a part that is a hole waits on that hole in turn.

**A branch on "a hole here".**

Today (C `propositions.rs:55`):
```rust
    pub(crate) fn type_of(self, value: Value) -> Result<Option<Value>, Wrong> {
        let value = self.holes_read(value).await?;
        let store = self.store();
        let (head, spine) = match store.node_as_it_stands(value) {
            Node::Waits { head, spine } => (head, spine),
            Node::Proof { proposition } => return Ok(Some(proposition)),
            Node::Rigid {
                global,
                instance,
                arguments,
            } => {
                let declared = self.declared_type(global, instance).await?;
                return self.applied_type(declared, store.list(arguments)).await;
            }
            _ => return Ok(None),
        };
        let reader = self;
        let mut type_ = match head {
            Head::Variable(level) => match self.variable_type(level) {
                Some(type_) => type_,
                None => return Ok(None),
            },
            Head::Global(global, instance) => self.declared_type(global, instance).await?,
            Head::Cast(cast) => cast.to,
            Head::Join(_) => return Ok(None),
            Head::Repeated(closure) => reader.repeated_type(closure).await?,
            Head::Moved(closure) => reader.moved_type(closure).await?,
            // A hole's type is what the rule that made it was asked.
            Head::Hole { .. } | Head::KindHole { .. } => return Ok(None),
        };
        let mut at = store.value(Node::Waits {
            head,
            spine: Spine::NONE,
        });
```
After:
```rust
    pub(crate) fn type_of(self, value: Value) -> Result<Option<Value>, Wrong> {
        let read = self.holes_read(value).await?;
        let store = self.store();
        let (head, spine) = match store.node(read) {
            Node::Waits { head, spine } => (head, spine),
            Node::Proof { proposition } => return Ok(Some(proposition)),
            Node::Rigid {
                global,
                instance,
                arguments,
            } => {
                let declared = self.declared_type(global, instance).await?;
                return self.applied_type(declared, store.list(arguments)).await;
            }
            _ => return Ok(None),
        };
        let reader = self;
        let mut type_ = match head {
            Head::Variable(level) => match self.variable_type(level) {
                Some(type_) => type_,
                None => return Ok(None),
            },
            Head::Global(global, instance) => self.declared_type(global, instance).await?,
            Head::Cast(cast) => cast.to,
            Head::Join(_) => return Ok(None),
            Head::Repeated(closure) => reader.repeated_type(closure).await?,
            Head::Moved(closure) => reader.moved_type(closure).await?,
        };
        let mut at = store.value(Node::Waits {
            head: head.into(),
            spine: Spine::NONE,
        });
```
What makes the hole arm unwritable (C `values.rs`, `evaluate.rs`):
```rust
/// What a value read at its head waits on: never a hole, which the reader
/// has read through.
pub enum Head {
    Variable(u32),
    Global(Global, Instance),
    Join(Statement),
    Cast(Cast),
    Repeated(Closure),
    Moved(Closure),
}

/// What a value as it stands waits on: a head, or a hole the reader
/// reads through (`holes.rs`).
pub enum Waiting {
    Head(Head),
    Hole { hole: Hole, scope: Environment },
    KindHole { hole: Hole, closure: Closure },
}

/// A node, what it waits on `WaitsOn`: `Waiting` as the store holds it,
/// `Head` as a reader reads it.
pub enum Node<WaitsOn = Waiting> { /* as today, with */ Waits { head: WaitsOn, spine: Spine }, /* … */ }

/// A value at its head, every hole there read through; `Read` says how
/// far the reader opened it. Only the reader makes one. Its marker is a
/// `fn() -> Read`, so a frame that holds one is `Copy` and shareable for
/// any `Read`, and it has identity as its value has.
pub struct AtItsHead<Read>(Value, PhantomData<fn() -> Read>);
/// `Reader::weak_head`: what waits at the head opened.
pub type WeakHead = AtItsHead<Opened>;
/// `Reader::holes_read`: the holes at the head read through, no
/// definition opened.
pub type HolesThrough = AtItsHead<HolesRead>;

impl Store {
    /// The node of a value read at its head. O(1).
    pub fn node<Read>(&self, read: AtItsHead<Read>) -> Node<Head>;
    /// The node of `value` as it stands: for the reader, the store, the
    /// walk that writes a value again, conversion that requires, and the
    /// unifier, listed by the structure test.
    pub fn node_as_it_stands(&self, value: Value) -> Node<Waiting>;
}

impl Reader<'_, '_> {
    /// `value` with each hole at its head read through, nothing else
    /// opened.
    pub fn holes_read(self, value: Value) -> Result<HolesThrough, Wrong>;
}
```
`Store::node` is the one place a `Waiting::Hole` read at a head is
`unreachable!`; only the reader makes a `WeakHead` or a `HolesThrough`.
One generic type in place of a trait: `.value()` is inherent, so no file
imports a trait to read it, and a function generic over `Read` takes
either.

**An `identical` whose "no" changes the outcome becomes `converts`.**

Today (C `equality.rs:1022`, `cast_opened`):
```rust
        let mut used = 0;
        let mut opened = None;
        if from.value().identical(&to.value()) {
            opened = Some(cast.value);
        } else {
            match (store.node(from), store.node(to)) {
                (Node::Sort { .. }, Node::Sort { .. }) => opened = Some(cast.value),
                // … tuple types, function types, constructors …
                _ => {}
            }
        }
        if opened.is_none()
            && (self.is_proposition(to.value()).await?
                || self.converts(from.value(), to.value()).await?)
        {
            opened = Some(cast.value);
        }
```
After:
```rust
        let mut used = 0;
        let mut opened = None;
        if self.converts(from.value(), to.value()).await? {
            opened = Some(cast.value);
        } else {
            match (store.node(from), store.node(to)) {
                (Node::Sort { .. }, Node::Sort { .. }) => opened = Some(cast.value),
                // … tuple types, function types, constructors, unchanged …
                _ => {}
            }
        }
        if opened.is_none() && self.is_proposition(to.value()).await? {
            opened = Some(cast.value);
        }
```
`Reader::converts` compares in the mode that tells nothing
(`Holes::Wait`) and begins with the identity shortcut, so a pair that is
one node costs what it cost.

### The rules

**Reads.**
- a branch on what a value is (`store.node_as_it_stands(v)` then a `match`): `store.node(head)` of a `WeakHead`. Where the function or its caller has just read the weak head, pass the `WeakHead` down in place of `.value()`; else read `reader.weak_head(v).await?`.
- a read that must open no definition (`operation_of`, `is_number`, `type_of`, `names_variable`, `goes_down_on_a_piece`, the canonical visitors that answer whether they met something): `store.node(read)` of `reader.holes_read(v).await?`.
- a read of a value whose head cannot be a hole (a type the checker built, a value of a closed term): still `store.node` of a weak head. The census's "same branch, told or not" sites are of this kind.
- the walk that writes a value again (`canonical.rs` `visit`, `describe.rs`, `evaluate.rs:527`, `number_values.rs:687`): reads as it stands, and keeps a hole with its scope renamed, in one arm over `Waiting::Hole` and `Waiting::KindHole`; a visitor has no case for a hole.
- conversion that requires (`convert.rs` `at_hole`, `written_same`, `held_step`) and the store (`values.rs`: `mentions_hole`, making a value): read as they stand, as they do.
- the reader (`evaluate.rs`, the `impl Reader` of `holes.rs`, `waiting.rs`): `Lead::of(reply)` becomes the reply read as `Solved`. Its `Waiting::Hole` and `Waiting::KindHole` arms are its own. `waiting.rs` reads the reply by `head` and no node.
- a helper that reads the node of a value it is handed (`applied`, `rigid_parts`, `variable_level`, `number_type`, `literal_number`, `float_literal`, `as_equality`, `record_closure_at`, `held_definition`, `taken_by_its_type`, `constructor_number`, `integer_constructor`): takes the read, an `AtItsHead<Read>` or the one kind it needs, so its caller reads first. A value read only to compare it, or to hand it on, is `.value()`.
- a loop that opens a value a step at a time and reads each step before a definition opens (`judgment_goal`, `applied_as`, the decided arithmetic, `field_held`, the closure's numbers): `holes_read` at each step, `open(read.value())`.
- a value a type with no datum keeps from a weak head (`CalleeType`, `CalleeBinders`): it holds the `WeakHead`; `AtItsHead` has identity as its value has.
- a read on `World`, which has no reader (`join_point`, `taken_from`, `copied`, `closed_variable`): a method of a reader, or a reader made in the run by `World::reader_in(region, clock, context)`.
- a walk that names what a value mentions and reads each hole it meets through `head`, round by round (`World::named`): the reader's own, in `holes.rs` beside `holes_told`.
- a function whose kind waits on a hole, read by the rule that tells the kind (`check_function`): its closure is the closure of its term (`Here::evaluate`'s), never a read of the value, which would wait on the hole the rule tells.
- E `closure.rs` (8) and `views.rs` (2) read a value outside the unifier: by the rules above.

**`identical`.** Conversion's own (C `convert.rs` 218, 276, 303, 477,
491, 697, 1235) stays. Each other is one of three:
- its "no" changes what is done: it reads `Reader::converts`.
  `equality.rs` `cast_opened` (the example), `features/properties/mod.rs`
  `again`, and `taken_from` (a method of the reader, `world.rs`), which
  compares each field of a refinement with the variable.
- it asks whether a read moved, not whether two values are one: the read
  says it, and nothing compares. `arithmetic.rs` `read_linear` reads
  `open`'s answer in place of a weak head against the value it read;
  `stated.rs` `ends_in` gives the result past the binders as an
  `Option`, in place of a result against the head it ended from.
- its "no" only goes on to compare: it stays, a shortcut. `equality.rs`
  `fields_row`, `layout.rs:1897`, `linear_same`'s guard against
  comparing the asked pair again, and `add_atom`: the atoms of a form are
  paired by `atoms_cancel`, in `linear_same` in the comparison's own mode
  and in `closed_number` in the mode that tells nothing. A `converts`
  inside `read_linear` would compare in the mode that tells nothing
  inside a comparison that requires, and wait on a hole the requirement
  itself tells.

**`Parts::answer`** (C `features/actions.rs:252`) reads no type: whether
the answer's share is erased is read where the share is read, by
`share`, on the type at its weak head, as `count` replays a share once
its type is known. `place` and `member_acts` read it; `binding_gives`
reads `new_value` alone, which erasure keeps. `share` reads the type only
where erasing changes the share.

**The list.** A structure test, beside
`the_engine_is_reached_where_it_is_listed`, names the files that call
`node_as_it_stands` or match `Waiting::Hole` or `Waiting::KindHole`: C
`values.rs`, `evaluate.rs`, `holes.rs`, `convert.rs`, `canonical.rs`,
`describe.rs`, `number_values.rs`, and E `rename.rs`
(`a_value_is_read_as_it_stands_where_it_is_listed`, `luminus_cli`). A
new file there is a change of the design, brought back.

### Do not
- Write a `_ =>` arm or an `unreachable!` that stands for a hole outside `Store::node`.
- Compare two values that may hold a hole by `identical` outside conversion.
- Read a hole by anything but `head`, or wait on a type hole inside the typing that tells it.

### Left to others
Every site in `unify.rs`, `rename.rs` and E `holes.rs`, `Lead`,
`solution_shape`, and the reads form C changes (`scope_given`,
`open_where`'s `Head::Variable` arm, the deciders): T3. `Cell` to `Hole`
and how a reply is kept (`Erased`): T1.

### To bring back
- An `identical` neither test above decides.

## T5. Faults through `Runs::fault`

A refused block's error comes from the explanation: the engine hands the
world the least root conflict (`Conflict { met, places }`) and the world
says it as a refusal (`Runs::fault`). Gone with it: `Runs::failed`, the
old `Met`, `Order` with `attempt_in` and `Question::order`, the checker's
second run in the order of the source, the machine's log of failures, and
`faults.rs`'s reading of the questions a failure was met under. A
verdict and Root's facts are read through the machine's face
(`verdict::<Q>`, `facts()`).

| Kind of site | Where | Count (pattern) |
|---|---|---|
| `attempt_in` | E `block.rs:367`, `:650` | 2 |
| `Runs::failed` | E `lib.rs:234` → `faults::refusal_of` | 1 |
| the machine's failures | C `lib.rs:365`, `:368` (`Failure::Unmet`), the import at `:73` | 3 |
| `Question::order` | C `features/block.rs:74`, `:105` | 2 |
| `Half` by hand | C `features/block.rs:88` (`ElaborateBlock`) | 1 |
| `Order` | C `world.rs` (field `:60`, 5 constructors), `lib.rs:212-214`, `features/block.rs`, `ElaborateBlock(self.order)` 9; E `block.rs:69`, `measure.rs:232-235`; tests: E `rename.rs` 7, `tests.rs` 7, C `holes.rs` 10 | `rules::Order\|Order::\|ElaborateBlock\(self.order` |
| `root_facts`, `luminus_machine::Fact::Owned` | E `measure.rs:410-411`, `:433-436` | 2 |
| `Reason::Conflicted` | C `lib.rs:361`, E `faults.rs:65` | 2 |

### The examples

**The checker's `check`: one run, its error the engine's.**

Today (C `lib.rs:206`, `:228`, `:356`):
```rust
    let world_in = |order| match proposes {
        true => World::proposing(block, order),
        false => World::new(block, order),
    };
    let (mut said, counts, steps) = check(&world_in(Order::Any));
    if let Verdict::Refused(_) = said.0 {
        said = match check(&world_in(Order::Source)).0 {
            refused @ (Verdict::Refused(_), _, _) => refused,
            (other, described, _) => (
                Verdict::Stopped,
                format!("refused in one order, {other:?} in the source's: {described}"),
                None,
            ),
        };
    }
...
fn check(world: &World<'_>) -> ((Verdict, String, Option<Table>), Counts, u64) {
    let block = world.admitting();
    let mut machine = Machine::conduct(language(), world, &[asked(block)]);
    let ending = machine.run(u64::MAX);
    let refused = |fault: Fault| (Verdict::Refused(fault), world.describe(fault), None);
    let said = match (ending, machine.verdict(asked(block))) {
        // A rule told the set of the levels after the block read it whole:
        // a defect of the checker, not of the block.
        (Ending::Faulted, _) => (Verdict::Stopped, format!("{:?}", machine.fault()), None),
        (Ending::Done, Some(Ok(answer))) => {
            let Settled(table) = Settled::of(answer);
            let table = world.tables.get(table).clone();
            (Verdict::Admitted, String::new(), Some(table))
        }
        (_, Some(Err(refusal))) => match world.fault_of(met(&machine, refusal)) {
            Some(fault) => refused(fault),
            None => (Verdict::Stopped, format!("{refusal:?}"), None),
        },
        _ => (Verdict::Stopped, String::new(), None),
    };
    (said, machine.counts(), machine.steps_taken())
}
...
fn met<'w, W: luminus_rules::Runs + 'w, R: luminus_rules::Rules<'w, W>>(
    machine: &Machine<'w, W, R>,
    refusal: Refusal,
) -> Refusal {
    if refusal != Refusal::Reason(Reason::Conflicted) {
        return refusal;
    }
    machine
        .failures()
        .iter()
        .find_map(|(_, failure)| match failure {
            Failure::Unmet {
                given: Err(given), ..
            } => Some(*given),
            _ => None,
        })
        .unwrap_or(refusal)
}
```
After:
```rust
    let world = match proposes {
        true => World::proposing(block),
        false => World::new(block),
    };
    let (said, counts, steps) = check(&world);
...
fn check(world: &World<'_>) -> ((Verdict, String, Option<Table>), Counts, u64) {
    let block = world.admitting();
    let mut machine = Machine::conduct(language(), world, &[posed(block)]);
    let ending = machine.run(u64::MAX);
    let refused = |fault: Fault| (Verdict::Refused(fault), world.describe(fault), None);
    let said = match (ending, machine.verdict(block)) {
        // A fault of the rules: a defect of the checker, not of the block.
        (Ending::Faulted, _) => (Verdict::Stopped, format!("{:?}", machine.fault()), None),
        (Ending::Done, Some(Ok(Settled(table)))) => {
            let table = world.tables.get(table).clone();
            (Verdict::Admitted, String::new(), Some(table))
        }
        (_, Some(Err(refusal))) => match world.fault_of(refusal) {
            Some(fault) => refused(fault),
            None => (Verdict::Stopped, format!("{refusal:?}"), None),
        },
        _ => (Verdict::Stopped, String::new(), None),
    };
    (said, machine.counts(), machine.steps_taken())
}
```
`met` goes. The checker's `Runs` (C `waiting.rs:151`) says the error:
```rust
    /// A refused block's error: the refusal a requirement or the
    /// language's equation met, as its rule gave it.
    fn fault(&self, conflict: Conflict<'_>) -> Refusal {
        match conflict.met {
            Met::Unmet {
                given: Err(refusal),
                ..
            }
            | Met::Unequal {
                refused: Some(refusal),
                ..
            } => refusal,
            _ => self.block_fault(None, Wrong::Malformed),
        }
    }
```

**The elaboration's `Runs::fault`.**

Today (E `lib.rs:233`, `faults.rs:52`):
```rust
    /// A member's fault, read off its own work (`faults.rs`).
    fn failed(&self, met: luminus_rules::Met<'_>, under: &[luminus_rules::Asked]) -> Refusal {
        faults::refusal_of(self, met, under)
    }
...
pub(crate) fn refusal_of(world: &Elaborating<'_>, met: Met<'_>, under: &[Asked]) -> Refusal {
    let checker = world.world();
    let member = under.iter().find_map(|asked| {
        (asked.question == TypeId::of::<Performed<ElaborateMember>>())
            .then(|| ElaborateMember::of(asked.value).member)
    });
    let node = under.iter().find_map(|asked| {
        (asked.question == TypeId::of::<Performed<Elaborate>>())
            .then(|| world.elaborated_place(Elaborate::of(asked.value)))
    });
    let Some(member) = member else {
        // Met in no member's work: what the try asks of the block's ends.
        return match met {
            Met::Refused(refusal) => refusal,
            _ => Refusal::Reason(Reason::Conflicted),
        };
    };
    let at = |place: Option<SourcePlace>, wrong| match place {
        Some(place) => checker.node_fault(member, place, wrong),
        None => checker.member_fault(member, wrong),
    };
    let refusal = match met {
        Met::Refused(refusal) => match node {
            Some(place) => checker.placed_at_node(refusal, place),
            None => refusal,
        },
        Met::Stuck(holes) => match first_in_source(world, holes) {
            Some(stands) => {
                let (stands, place) = world.made_at(stands);
                match stands {
                    Stands::LeftOut { left, .. } => {
                        at(place.or(node), Wrong::Unwritten(left_open(left)))
                    }
                    _ => at(place.or(node), Wrong::Undecided),
                }
            }
            None => at(node, Wrong::Undecided),
        },
        Met::Unequal(refusal, described) => {
            let made = world.made_at(world.described(described).stands).1;
            match made.or(node) {
                Some(place) => checker.placed_at_node(refusal, place),
                None => refusal,
            }
        }
        Met::Cycle(described) => {
            let stands = world.described(described).stands;
            at(world.made_at(stands).1.or(node), Wrong::Undecided)
        }
        Met::Unmet(_) | Met::Clash => at(node, Wrong::Malformed),
    };
    checker.of_member(refusal, member)
}
```
After (E `lib.rs`):
```rust
    /// A refused block's error, read off its least root conflict
    /// (`faults.rs`).
    fn fault(&self, conflict: Conflict<'_>) -> Refusal {
        faults::refusal_of(self, conflict)
    }
```
and `faults.rs`:
```rust
use luminus_checker::Wrong;
use luminus_rules::{Conflict, Erased, Met, Refusal, Waited};
use luminus_terms::{Member, SourcePlace};

use crate::Elaborating;
use crate::holes::{Described, DescribedDecided, HoleDescription, Stands};

/// The refusal of a block whose least root conflict is `conflict`.
pub(crate) fn refusal_of(world: &Elaborating<'_>, conflict: Conflict<'_>) -> Refusal {
    let checker = world.world();
    let node = conflict.places.first().map(|place| SourcePlace {
        statement: place.statement,
        node: place.node,
    });
    let Some(member) = node.and_then(|place| world.member_stated_at(place.statement)) else {
        return checker.block_fault(None, Wrong::Malformed);
    };
    let at = |place: Option<SourcePlace>, wrong| match place {
        Some(place) => checker.node_fault(member, place, wrong),
        None => checker.member_fault(member, wrong),
    };
    let entry = |described: Erased| -> Option<HoleDescription> {
        let handle = described
            .read::<Described>()
            .map(|described| described.0)
            .or_else(|| described.read::<DescribedDecided>().map(|described| described.0))?;
        Some(*world.described.get(handle))
    };
    let made = |described: Option<Erased>| world.made_at(entry(described?)?.stands).1;
    let refusal = match conflict.met {
        Met::Stuck(waited) => {
            let holes: Vec<Stands> = waited
                .iter()
                .filter_map(|waited| match *waited {
                    Waited::Hole(described) => entry(described).map(|entry| entry.stands),
                    Waited::Fact(_) => None,
                })
                .collect();
            match first_in_source(world, &holes) {
                Some(stands) => {
                    let (stands, place) = world.made_at(stands);
                    match stands {
                        Stands::LeftOut { left, .. } => {
                            at(place.or(node), Wrong::Unwritten(left_open(left)))
                        }
                        _ => at(place.or(node), Wrong::Undecided),
                    }
                }
                None => at(node, Wrong::Undecided),
            }
        }
        Met::Unequal { hole, refused } => match (refused, made(hole).or(node)) {
            (Some(refusal), Some(place)) => checker.placed_at_node(refusal, place),
            (Some(refusal), None) => refusal,
            (None, place) => at(place, Wrong::Malformed),
        },
        Met::Unmet {
            given: Err(refusal),
            ..
        } => match node {
            Some(place) => checker.placed_at_node(refusal, place),
            None => refusal,
        },
        Met::Cycle(described) => at(made(described).or(node), Wrong::Undecided),
        Met::Unmet { .. } | Met::Clash(_) | Met::Unanswered(_) | Met::GivenUp => {
            at(node, Wrong::Malformed)
        }
    };
    checker.of_member(refusal, member)
}

impl Elaborating<'_> {
    /// The first member written at `statement`: a fault there is its.
    fn member_stated_at(&self, statement: u32) -> Option<Member> {
        self.syntax
            .frame
            .members
            .iter()
            .position(|laid| laid.written_by(statement))
            .map(Member::of_index)
    }
}
```
`first_in_source` takes the `Stands` of the holes; `left_open` and
`made_at` stay; the checker's `block_fault` becomes `pub`.

**Root's facts, through the face.**

Today (E `measure.rs:410`, `:433`):
```rust
    for (fact, value) in machine.root_facts() {
        let luminus_machine::Fact::Owned { kind, form, .. } = fact else {
            continue;
        };
        if kind != std::any::TypeId::of::<luminus_checker::MemberFact>() {
            continue;
        }
        if let luminus_checker::MemberFact::Body(member) = luminus_checker::MemberFact::of(form) {
            bodies[member.index()] = checker.told_declaration(value);
        }
    }
```
After:
```rust
    for (fact, value) in machine.facts() {
        let Some(MemberFact { member, part: DeclarationPart::Body }) = fact.form() else {
            continue;
        };
        let Some(Single(told)) = value.read() else {
            continue;
        };
        bodies[member.index()] = checker.told_declaration(told);
    }
```
and `kinds_found`:
```rust
    machine
        .facts()
        .into_iter()
        .filter_map(|(fact, value)| {
            let found = fact.form::<crate::block::KindFound>()?;
            let Single(FoundKind(kind)) = value.read()?;
            Some(((found.statement, found.node), kind))
        })
        .collect()
```

**A question about no node: one derive** (C `questions.rs:22-28`; E
`runs.rs`, after T2). Every question is listed with its place. One about
no node of the source says so on its type, and the derive writes
`Placed` for every world with no place; one about a node writes its
`Placed` by hand. A type that writes neither is not listed.

Today (C `questions.rs`, and E `runs.rs` after T2):
```rust
/// What type a term has.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
pub struct Infer(pub(crate) Handle<Asked>, pub(crate) Tag);
...
impl<'b> Placed<Elaborating<'b>> for ElaborateMember {
    fn place(self, _: &Elaborating<'b>, _: Descriptions<'_>) -> Option<Place> {
        None
    }
}
```
After:
```rust
/// What type a term has.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, PlacedNowhere)]
pub struct Infer(pub(crate) Handle<Asked>, pub(crate) Tag);
...
// E block.rs, on the type; the impl in runs.rs goes
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, PlacedNowhere)]
pub struct ElaborateMember {
    pub member: Member,
}
```
`Asked` holds no place and gains none: a term holds no place of the
source, and a place inside the question would make two asks of one term
two questions. A question's rule runs in its asker's task, so a run of
`Infer` stands at the innermost placed question or action above it: in
the core, the `Elaborate` of the node that asked, the node today's
`faults.rs` read from `under`.

**A block's members in its own work** (E `block.rs`, landed with this
section: `elaborate_block`, `elaborate_member`, `read_member`,
`settled_through`). Read it as the example; what it changed, and what
follows elsewhere:
- `elaborate_member` runs the signature, tells `Signature`, runs the body, tells `Body`, each with `?`: a refusal is the action's, a conflict of the block's work. `stands` and its `attempt_in` go (`read_member` reads the run), and so do `Verdict`, `Ended`, `EndBlock`, `end_block`, `world.verdicts`, `world.ends` and their listing.
- the try reads no member's verdict. It asks the ends itself, in rounds (`ask(ends)`, a refusal naming a member the one error of its statement), over every member: once the try is past `actions_found`, every member's work has told what it found.
- a hole settled at no value waits on its head (`head::<Solved>`), which never comes, so the block's work is stuck at the hole and the engine refuses it there; the `lead` goes.
- `ElaborateMember` holds its member alone: the block's question is the unit `ElaborateBlock`.

### The rules
- `Order` goes where it is the engine's: the `order` field of the checker's `World` and the parameter of `World::new`, `proposing`, `of_written`, `in_work`, `in_work_stating`, `made`; `AdmitBlock` keeps `proposes`; `ElaborateBlock(Order)` becomes the unit `ElaborateBlock`; `block_question()` takes nothing; its `Half` and both `Question::order` go. A test that writes `World::new(&block, luminus_rules::Order::Any)` writes `World::new(&block)`. `luminus_cli`'s own `Order` is not this one.
- A second run to find a fault goes: the checker's `Order::Source` run, and its "refused in one order" `Stopped`.
- `attempt_in(acting, order, body)` goes from the members (E `block.rs`, done): a member runs in its block's own work, not in an attempt (below). An `attempt` elsewhere stays `attempt(acting, body)`.
- A block's members run in its own work, not each in an attempt (E `block.rs`, the example). The explanation goes on past every conflict of a block's own work, so each member that goes wrong on its own leaves a root, and the engine calls `Runs::fault` for each root of each refused block (`engine.md` section 10, "What reports on its own"). `faults.rs` keeps, of the roots that stand in one member, the least by place. A member in an attempt that fails would leave no root: an attempt's conflict is never explained.
- A cycle stays one block (`language/theory.md`, Blocks): its levels, its actions and its termination are the cycle's as one. Inside it, a member whose work reads what another member got wrong waits on it for ever in the explanation, and reports nothing of its own; the other's error stands for both. That is the documented cost, against running each member in an attempt (`engine.md` section 10, "What reports on its own").
- A question is `Placed`, as an action is: the listing takes no question without it. Every question of the checker, and the core's `ElaborateMember`, is about no node: `#[derive(PlacedNowhere)]` beside `Datum` (the example), never a hand impl that gives `None`. The core's actions about a node (`Elaborate`, `Give`, `FindKind`, the six choices) keep their hand `Placed` (T2). A conflict's places are those of the innermost placed question or action each of its sources was told under, so an error stands where the source is first wrong.
- `faults.rs` reads the node from the conflict's places, not from the questions a failure was met `under`. Its member is the one written at the least place's statement (`member_stated_at`); with no place (a refusal of a member's work outside every `Elaborate`, which its rule placed itself), the member its refusal names (`checker.fault_of(refusal)?.member`, the refusal of `Met::Unmet` or `Met::Unequal`); else `block_fault(None, Wrong::Malformed)`.
- A member's facts are told once its part is read, never told as failed: `Told` holds a declaration and its source, no `Option` (C `member_facts.rs`); `tell_member(fact, (declaration, source))`, and `told_declaration(told)` gives the `Declaration`.
- Each member's error is read off the refused block's roots: `machine.errors(block)` gives what the world said of each (`luminus_machine`); E `measure.rs` keeps, for each member, the least by place of those that name it (`faults::member_errors`, which reads each refusal's fault and its node or token), and a member none names stands. Where the block answered, `members_said(elaborated)` gives what its ends and its levels refused, as today.
- A verdict is read typed: `Machine::conduct(rules, world, &[posed(block)])`, `machine.verdict(block)`; no `Settled::of`, no `asked`.
- The machine's log of failures is read nowhere: `failures()`, `failed_under`, `Failure` and `Reason::Conflicted` go. What a refusal needs is in the `Conflict`.
- A conflict is read by its parts: `posed.read::<Q>()`, `owned.form::<F>()`, `erased.read::<D>()`; never by `TypeId`.
- A fact of Root is read through `machine.facts()`: `fact.form::<F>()`, and its value as its `Holds`.

### Do not
- Make a refusal that depends on which conflict came first: `Runs::fault` is a function of the conflict alone.
- Keep `faults.rs`'s `under`: nothing hands it.

### Left to others
`Refusal::Reason` and every other `Reason`: T1. `HoleDescription`,
`Described`, `DescribedDecided`: T3.

## T6. The old kernel's one file

`luminus_kernel` reaches the engine in `oracle/conductor.rs` alone and in
two bounds. `AdmitBlock` derives `Datum` where it wrote `ValueId(0)` by
hand; its `Question::join`, `Some(())`, is the default and goes; `asked`
becomes `posed`; the refusal of a spent run, `Reason::Spent`, becomes
data of the kernel's own. Its `Runs` writes no `fault`: the default
serves, since the rule of the block never meets a conflict. The bounds
`luminus_rules::HoldsNoRegion` (K `oracle/admit.rs:573`, `:576`,
`oracle/facts.rs:62`) stay. In `luminus_terms`, `Site` loses `Ord`, and
the four levels that ordered by a site (`Edge`, `One`, `Link`, `Atom`)
find their entries by maps keyed by site.

| Kind of site | Where | Count |
|---|---|---|
| the conductor | K `oracle/conductor.rs` | 117 lines |
| `Ord` on a site | T `form.rs:85`; `levels.rs:41-86` | 5 types |

### The examples

**The conductor.**

Today (K `oracle/conductor.rs:17-69`, `:107`):
```rust
use luminus_machine::{Ending, Machine};
use luminus_rules::{
    Arena, Kept, NothingIn, Reason, Refusal, Rules as _, Runs, Value, ValueId, asked, waits,
};
...
/// The block in work, as the conductor asks it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct AdmitBlock;

impl Value for AdmitBlock {
    fn id(self) -> ValueId {
        ValueId(0)
    }
    fn of(_: ValueId) -> AdmitBlock {
        AdmitBlock
    }
}

impl luminus_rules::Question for AdmitBlock {
    type Answer = ();
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}
...
impl<M: MakeReading> Runs for Admitting<'_, M> {
    type State = ();
    fn kept(&self) -> &Kept {
        &self.kept
    }
    fn starting(&self) {}
    fn spent(&self, (): ()) -> Refusal {
        Refusal::Reason(Reason::Spent)
    }
}
...
        let mut machine = Machine::conduct(language, &world, &[asked(AdmitBlock)]);
```
After:
```rust
use luminus_machine::{Ending, Machine};
use luminus_rules::{
    Arena, Datum, Descriptions, Kept, NothingIn, Place, Placed, Refusal, Rules as _, Runs, posed,
    refusal, waits,
};
...
/// The block in work, as the conductor asks it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
struct AdmitBlock;

impl luminus_rules::Question for AdmitBlock {
    type Answer = ();
}

/// The block is about no one node: its rule stands at no place.
impl<M: MakeReading> Placed<Admitting<'_, M>> for AdmitBlock {
    fn place(self, _: &Admitting<'_, M>, _: Descriptions<'_>) -> Option<Place> {
        None
    }
}

/// Why the rule of the block was refused.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
enum Refused {
    /// Its run spent its fuel.
    Spent,
}
...
impl<M: MakeReading> Runs for Admitting<'_, M> {
    type State = ();
    fn kept(&self) -> &Kept {
        &self.kept
    }
    fn starting(&self) {}
    fn spent(&self, (): ()) -> Refusal {
        refusal(Refused::Spent)
    }
}
...
        let mut machine = Machine::conduct(language, &world, &[posed(AdmitBlock)]);
```
It reads no `verdict`, `fault` or `facts`: the walk is the rule's effect,
put in the arena; `Ending::Done` excludes `Faulted`; the rule makes no
hole, tells no fact and posts no choice, so `Runs::stores` keeps its
default.

**A site's order: the levels** (T `form.rs:85`, `levels.rs:41-86`,
`:117-253`). Today the four levels derive `PartialOrd, Ord`, and
`Levels` holds `edges`, `ranks`, `ones` and `defined` sorted by site,
found by binary search.

After, `form.rs`:
```rust
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Site(pub(crate) Id<SiteMark>);
```
and `levels.rs` (`Variance`, `Place`, `place`, `places`, `has_levels` as
today; `OneKind` keeps its order, since it holds no site):
```rust
use luminus_structures::{Map, Set};

use crate::form::{Member, Site};

/// A fact `lower + steps <= upper`. An end that is none is the lowest
/// level.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Edge {
    pub lower: Option<Site>,
    pub upper: Option<Site>,
    pub steps: u32,
}

/// Two mentions of `member` that are one.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct One {
    pub left: Site,
    pub right: Site,
    pub kind: OneKind,
    pub member: Member,
}

/// A mention that is one with the mention at `from`, as the table keeps
/// a pair: once from each of its mentions.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Link {
    pub from: Site,
    pub to: Site,
    pub kind: OneKind,
    pub member: Member,
    /// Whether `from` is the left mention of the pair.
    pub forward: bool,
}

/// One part of a `max`: a level, or the lowest one, and how far above it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Atom {
    pub level: Option<Site>,
    pub steps: u32,
}

#[derive(Default)]
pub struct Levels {
    /// One edge for each pair of levels, those of one lower end side by
    /// side.
    edges: Vec<Edge>,
    /// The edges whose lower end is a level: their start in `edges`, and
    /// how many.
    edges_from: Map<Option<Site>, (u32, u32)>,
    /// One rank for each level raised.
    ranks: Vec<(Site, u32)>,
    /// Where a level's rank is in `ranks`.
    rank_at: Map<Site, u32>,
    /// Each link once, those from one mention side by side; each pair is
    /// there from each of its mentions.
    ones: Vec<Link>,
    /// The links from a mention: their start in `ones`, and how many.
    ones_from: Map<Site, (u32, u32)>,
    /// A defined site's atoms: their start in `atoms`, and how many.
    defined: Map<Site, (u32, u32)>,
    atoms: Vec<Atom>,
    /// By the index of the site; none for a site no term of a member
    /// writes.
    places: Vec<Option<Place>>,
    /// Whether a term of a member writes a site that is no constant.
    has_levels: bool,
}

/// `items`, those of one key side by side, the keys in the order first
/// met; and the start and the count of each key's.
fn grouped<K: Copy + Eq + std::hash::Hash, T>(
    items: impl IntoIterator<Item = T>,
    key: impl Fn(&T) -> K,
) -> (Vec<T>, Map<K, (u32, u32)>) {
    let mut groups: Map<K, Vec<T>> = Map::new();
    for item in items {
        groups.entry(key(&item)).or_default().push(item);
    }
    let (mut flat, mut ranges) = (Vec::new(), Map::with_capacity(groups.len()));
    for (key, group) in groups.drain() {
        ranges.insert(key, (flat.len() as u32, group.len() as u32));
        flat.extend(group);
    }
    (flat, ranges)
}

impl Levels {
    /// The table of these entries. `places` is by the index of the site,
    /// none for a site no term of a member writes.
    #[must_use]
    pub fn new(
        edges: Vec<Edge>,
        ranks: Vec<(Site, u32)>,
        pairs: &[One],
        defined_sites: Vec<(Site, Vec<Atom>)>,
        places: Vec<Option<Place>>,
    ) -> Self {
        // Of two edges between one pair of levels, the one that asks more.
        let mut most: Map<(Option<Site>, Option<Site>), u32> = Map::new();
        for edge in edges {
            let steps = most.entry((edge.lower, edge.upper)).or_default();
            *steps = (*steps).max(edge.steps);
        }
        let (edges, edges_from) = grouped(
            most.iter().map(|(&(lower, upper), &steps)| Edge { lower, upper, steps }),
            |edge| edge.lower,
        );
        // Of two ranks of one level, the least.
        let mut least: Map<Site, u32> = Map::new();
        for (site, rank) in ranks {
            least
                .entry(site)
                .and_modify(|kept| *kept = (*kept).min(rank))
                .or_insert(rank);
        }
        let ranks: Vec<(Site, u32)> = least.iter().map(|(&site, &rank)| (site, rank)).collect();
        let rank_at = ranks
            .iter()
            .enumerate()
            .map(|(index, &(site, _))| (site, index as u32))
            .collect();
        let mut links = Set::new();
        for pair in pairs {
            let link = |from, to, forward| Link {
                from,
                to,
                kind: pair.kind,
                member: pair.member,
                forward,
            };
            links.insert(link(pair.left, pair.right, true));
            links.insert(link(pair.right, pair.left, false));
            // Two mentions that are one, and not one that fits another,
            // are one both ways.
            if pair.kind != OneKind::Fits {
                links.insert(link(pair.right, pair.left, true));
                links.insert(link(pair.left, pair.right, false));
            }
        }
        let (ones, ones_from) = grouped(links.iter().copied(), |link| link.from);
        let (mut defined, mut atoms) = (Map::with_capacity(defined_sites.len()), Vec::new());
        // A sort defined as the `max` of nothing is the lowest level.
        let mut constant = Set::new();
        for (site, parts) in defined_sites {
            if parts.is_empty() {
                constant.insert(site.index());
            }
            defined
                .entry(site)
                .or_insert((atoms.len() as u32, parts.len() as u32));
            atoms.extend(parts);
        }
        let has_levels = places
            .iter()
            .enumerate()
            .any(|(index, place)| place.is_some() && !constant.contains(&index));
        Self {
            edges,
            edges_from,
            ranks,
            rank_at,
            ones,
            ones_from,
            defined,
            atoms,
            places,
            has_levels,
        }
    }

    /// The edges whose lower end is this level.
    #[must_use]
    pub fn edges_from(&self, lower: Option<Site>) -> &[Edge] {
        self.edges_from
            .get(&lower)
            .map_or(&[], |&(start, count)| {
                &self.edges[start as usize..(start + count) as usize]
            })
    }

    /// The rank the block gave a level it raised.
    #[must_use]
    pub fn rank(&self, site: Site) -> Option<u32> {
        self.rank_at
            .get(&site)
            .map(|&index| self.ranks[index as usize].1)
    }

    /// The mentions that are one with the mention at a site.
    #[must_use]
    pub fn ones_of(&self, from: Site) -> &[Link] {
        self.ones_from
            .get(&from)
            .map_or(&[], |&(start, count)| {
                &self.ones[start as usize..(start + count) as usize]
            })
    }

    /// The `max` a defined site stands at.
    #[must_use]
    pub fn defined(&self, site: Site) -> Option<&[Atom]> {
        let &(start, count) = self.defined.get(&site)?;
        Some(&self.atoms[start as usize..(start + count) as usize])
    }
```
`edges`, `ranks` and `links` keep their signatures. The header's cost
line becomes: "A lookup is O(1) expected; the space is the entries, and a
map from each site that has some to where they are." Of two definitions
of one site, the first is kept.

### The rules
- `conductor.rs` changes as the example, and nothing else of K's `src` changes for the engine.
- `Site` and the four levels lose `PartialOrd, Ord`; `Levels` keeps its public functions and their types, so K's `rules/level.rs`, `oracle/facts.rs` and the tests that call it do not change.
- What follows the order of `edges()`, `ranks()` and `links()` (K `check_table`, `level.rs:904-950`) meets the entries in the order `Levels::new` was given them. The ranks a walk raised (K `oracle/facts.rs`, `Recorded`) are no longer sorted by their paths of sites: they come in the order of the walk's nodes. Run `cargo test -p luminus_kernel -p luminus_terms`.
- No type of K that derives `Ord` holds a site: `Level` and `Found` (K `rules/level.rs:64`, `:75`) order by `Id`, and keep it.

### Do not
- Sort to restore the old order of the levels.

### Left to others
The checker's orders of a site (C `values.rs:1057`, `:1093`,
`table.rs:297`, `:576`): T2, which lands first.

### To bring back
- A test that names which entry of a table failed, and changes with the order the entries are met in.

## What the compiler refuses

Each door of `engine.md` ("The doors") and the two the design left to
convention, with what closes it. A door closed by a type or a visibility
does not compile when opened; one closed by a lint fails `check.sh`'s
`clippy -D warnings`; one closed by the structure test fails
`luminus_cli`'s `structure`.

| Door | What closes it | By |
|---|---|---|
| 1. a hole read through the value told first | `lead`, `Leads` and `Lead::told_first` do not exist; a hole's class is read by `head`, its imitation, or at a barrier by `settled_value` | type |
| 2. a hole read as it is, now | `as_they_are`, `any_filled`, `every_value`, `Absence`, `ReadsAbsence` do not exist; no read says what is missing now; `settled_value` and `whole_value` take an `Acting`, which only the listing makes, for an action, a choice, the equation and a block's try | type, visibility |
| 3. an order written by hand | `OrderOfRuns`, `Equation::order`, `Question::order`, `Order` do not exist; a choice gives a place (`Placed`) and nothing else; the order of two choices at one place is `ContentOrder`, which `#[derive(ContentOrder)]` writes from every field | type |
| 3. an order read from a type's name | two kinds of choice at one stage and place, two kinds of description, and two kinds of fact, go by where the language lists them (`Rules::compare`, `Rules::description_rank`, `Rules::compare_facts`), and two facts of one kind by their forms, since `Fact` requires `ContentOrder`; `DescriptionOrder` carries the kind's `TypeId`, never its name, so a rename or a moved file changes no order | type; `luminus_rules`' listing tests, `luminus_machine`'s `a_moved_language_counts_alike` |
| 3. an order by structure written by hand | `every_order_by_structure_is_derived`, with the hand orders it lists (`HAND_ORDERS`) | structure test |
| 4. a number of creation: a word | `ValueId` has no order, no public word and prints no number; `Datum` is written by parts (numbers, handles, sets, holes), each a value of its own type, and only `luminus_rules` turns parts into a word and back, so no code reads a word or makes a handle or a hole from a number | type, visibility |
| 4. a handle's number | `Handle` has no `Ord`; its `Debug` prints no number; `Handle::word` and `from_word` are read only where a handle crosses to the engine | type; `clippy.toml` |
| 4. a hole's number | `Hole` and `DecidedHole` have no public constructor, no order and print no number; only the engine makes one (`engine::hole`) | visibility; `clippy.toml`; `only_the_engine_names_its_crossing` |
| 4. the length or an index of a store that only grows | the stores rules share while they grow (`Arena`, `Interned`, `InternedSets`, `Filled`) give no length, no index and no walk through `&`: a handle is all a push gives, `into_values` takes the store, `Filled::entries_once_ended` takes `&mut`, which no rule holds; a set's items come only sorted by an order its reader gives | type |
| 4. a handle formatted and ordered by the text | a handle, a `ValueId`, a hole and an `Erased` print no number, so the text of a datum holds no number of creation | type |
| 5. a join told which value came first | `Lattice::join(self, other)`, `Total::union(self, other)` and `Question::join(one, other)` name no first and no second | type |
| 6. a node read as it stands | the engine reads a value only through `Solution::shape`, a function of the value alone, and a rule reads a hole only by `head`, which waits in place; in the checker, T4 makes `node_as_it_stands` private to the reader, the walk and the unifier | type; visibility (T4) |
| a rule that acts where no action may | `Acting::raw` stands behind `luminus_rules`' feature `raw`, which a build of every test turns on for every crate; only `luminus_machine`'s tests name it, whose raw rules act as `Engine.v` lets any task | structure test (`only_tests_name_the_raw_verbs`) |
| a hole made from a number | `Hole::raw` stands behind the same feature, for a test that reads values with holes and runs no rule: only test code names it, an item under `#[cfg(test)]` or a file under a crate's `tests`; no `src` code outside a test does, and no `use` gives `Acting`, `Hole` or `DecidedHole` another name where its own would be refused | structure test (`only_tests_name_the_raw_verbs`) |
| a rule makes the engine's refusal | `Refusal::TakenBack` holds a token only the engine makes (`engine::taken_back`) | visibility; `clippy.toml` |
| a datum read as the wrong type | a datum handed back by kind (`Erased`, a description, a refusal's data, a value of a hole) is read only as its kind | type, checked at the crossing |
| a hole decided by a rule that does not decide it | `decide` and `bound` take a `DecidedHole`, which only a description whose `Made` is `DecidedHole` makes | type |

## What no type can hold

Each is a law a language promises, or a fact of a run, which the engine
checks at run time. The net is `measure.py --permute=SEED` (`engine.md`,
section 11); a fault ends the run naming what broke.

| What | Checked by |
|---|---|
| a fact's join is commutative, associative and idempotent, and nothing joins above a final value | the net joins every pair both ways and compares |
| a fact read whole starts from its union's identity | the audit of the least value on each layer |
| `Question::join` is symmetric | the net joins every pair of answers both ways |
| the language's equation keeps `equation_law`: an equivalence, read by the two classes it joins, agreeing with taking apart, rising as the view grows, never refusing two values of one class | the net runs the equation of a pair with no imitation both ways and compares what each told; the search covers it on the reference's programs |
| `shape` is a function of the value alone, and `with_parts` and `hole` give back what `shape` reads (`value_laws`) | the net, on the values met; the search |
| a value's parts lie below it (`depth`) | the fault `Unmeasured` |
| two heads, or one head at two numbers of parts, are never one: the equation of two heads refuses at once, reading nothing (`value_laws`), so the tell meets them as unequal | the search, on the reference's programs; no check of the net yet |
| a description says all that tells two unknowns apart | the fault `OneHoleTwoUnknowns` |
| the order by structure tells two distinct choices apart (every store a choice reaches interns by content) | the fault `Alike` |
| a `Datum` written by hand gives itself back from its parts | an assertion at the crossing, where assertions run |
| a world names every store a datum reaches (`contents!`) | a panic at the first comparison that follows a handle into a store it does not name |
| a rule is a function of its question and its replies | the driver takes a pause up twice from copies and compares (`luminus_rules`, `driving.rs`); `Shareable` keeps a world from changing behind `&` |
