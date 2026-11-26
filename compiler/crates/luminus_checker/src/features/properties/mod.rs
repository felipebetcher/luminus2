//! The properties of a type (`language/theory.md`, What a type is made
//! of): its class, the judgments read off it, whether a value of it can be
//! built (rule 5 of Rules), whether the `type`s being declared stand in
//! it only positively (`language/syntax.md`, Inductive types), and the
//! bounds of the masks it reaches (`language/proofs.md`, Depth),
//! whether it has one value, and whether a term builds that value
//! (`one_value.rs`).
//!
//! **One walk.** A property of a type is a question, `OfType`, whose rule
//! reads the type at its weak head (`Shape`) and asks the same property of
//! each of its parts: the fields of a tuple type with their marks, the
//! binders and the result of a function type, the arguments of a declared
//! former that its polarity lets the walk enter, and the branches of a
//! `match` that waits on a variable, each read with the variable solved as
//! one constructor. A property gives only its leaves and how the answers
//! of the parts join (`Property`, `class.rs`, `judgments.rs`,
//! `positivity.rs`, `depth.rs`); the walk is the rest, written once here.
//!
//! Each step of the rule is a waiting function from what it asked to what
//! it asks next (`Walk::first`, `Walk::then`): the rule runs it, asks each
//! question of a step and hands the answers back, until an answer is
//! found.
//!
//! **A `type` at its arguments** is a question of its own, an `OfType`
//! that says it is of a `type` at its key, whose rule reads the fields of each constructor at the parameters. It
//! is asked at a key that holds what its answer reads and no more
//! (`canonical.rs`): an argument that is a type stands as a variable of the
//! answer the property gives it, since no rule takes a type apart (rule 3
//! of Rules), and the variables the other arguments mention are renamed in
//! order. The bounds a type reaches are values, which no answer stands
//! for: there every argument stays, and the bounds the key reaches are
//! read back where it was asked. So a `type` met again inside its own reading, at the same
//! parameters, at others whose types have the same answers (`Nest(T)`
//! holding a `Nest((T, T))`), or at a field the walk made in place of the
//! one made before (`Tagged(m)` holding `Tagged(m')`), is the question
//! asking itself, which the engine answers by its assumption
//! (`Question::assumption`): the least answer for the class and for
//! whether a type can be built, the greatest for a judgment and for
//! positivity, no bound for `depth`. The round of the engine that answers it starts from there
//! until the answer is stable. A chain of keys that grows, as `V(n)`
//! holding `V(.Successor(n))`, is read until a budget refuses.
//!
//! Whether a type holds a function type with something chosen at
//! compile time is one too (`chooses.rs`), and whether a value of it
//! holds a value of a known former, the mark of a cell in the frame or
//! the token of an invariant open (`holds_leaf`).
//!
//! Time: one question for each part of each type asked, each kept by the
//! engine's memory, and a `type` reads its fields once for each key.
//! Space: the questions asked.

mod canonical;
pub(crate) mod chooses;
pub(crate) mod class;
pub(crate) mod depth;

pub use depth::Reached;
pub(crate) mod inside;
pub(crate) mod judgments;
mod one_value;
pub(crate) mod positivity;
pub(crate) mod proofs;
pub(crate) mod stated;

use luminus_rules::{
    Array, Datum, Feature, FrozenArray, FrozenList, InRun, PlacedNowhere, Question, Refusal,
    Region, ask, indices, region, waits,
};
use luminus_structures::{Boxed, Handle, Interned};
use luminus_terms::{Class, Declaration, Judgment, Kind, Known, Polarity, Table, Term};

use crate::World;
use crate::evaluate::Reader;
use crate::values::{
    Closure, Elimination, Environment, Global, Head, Instance, Node, Source, Spine, Value,
    Values as ValueList, WeakHead,
};
use crate::world::{Asked, Clock, Context, Wrong};

use self::class::TypeClass;
use self::judgments::Judged;

pub struct Properties;
impl Feature for Properties {}

/// A property of a type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Property {
    /// Its class (`language/theory.md`, The class).
    Class,
    /// Its class with a `type` that states `ghost` read by its fields, as
    /// a field or a binder held `tracked` reads it.
    Fields,
    /// A judgment read off it (`language/proofs.md`).
    Judgment(Judgment),
    /// Whether a value of it can be built (rule 5 of Rules).
    Built,
    /// Whether the `type`s being declared at the clock stand in it only
    /// in strictly positive positions.
    Positive,
    /// The bounds of the masks it reaches (`depth.rs`).
    Depth,
    /// Whether a value of it may hold a code address: a function that
    /// runs, in a part not held `ghost` (`language/values.md`, Constants
    /// and keys; rule 6 of Rules reads it, `features/actions.rs`).
    Code,
    /// Whether it holds a function type with something chosen at
    /// compile time (`chooses.rs`).
    Chooses,
    /// Whether it has one value, which every value of it is
    /// (`one_value.rs`).
    OneValue,
    /// Whether it has one value a term builds of constructors and tuples
    /// alone (`one_value.rs`).
    OneValueBuilt,
    /// Whether a value of it holds a value of a known former, `sought`,
    /// in a part the walk enters: the mark of a cell in the frame
    /// (`language/memory.md`, A local with an address), or the token of an
    /// invariant open (`language/concurrency.md`, Invariants).
    Holds(Sought),
}

/// A known former a value is sought to hold (`Property::Holds`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Sought {
    Frame,
    Opened,
}

impl Sought {
    fn known(self) -> Known {
        match self {
            Sought::Frame => Known::Frame,
            Sought::Opened => Known::Opened,
        }
    }
}

/// Lists every property once, in the order that numbers it in a question
/// (`OfType`): the number is its place in the list, so no number is
/// written and two properties cannot share one. The match the macro
/// writes names each, so a property not listed does not compile.
macro_rules! numbered {
    ($($variant:ident $(($($inner:tt)*))?),* $(,)?) => {
        const NUMBERED: &[Property] = &[$(Property::$variant $(($($inner)*))?),*];

        impl Property {
            fn code(self) -> u8 {
                match self {
                    $(Property::$variant $(($($inner)*))? => {})*
                }
                let place = NUMBERED.iter().position(|listed| *listed == self);
                place.expect("the match above lists every property") as u8
            }

            fn of_code(code: u8) -> Property {
                NUMBERED[usize::from(code)]
            }
        }
    };
}

numbered! {
    Class,
    Fields,
    Built,
    Positive,
    Depth,
    Code,
    Chooses,
    OneValue,
    OneValueBuilt,
    Holds(Sought::Frame),
    Holds(Sought::Opened),
    Judgment(Judgment::Objective),
    Judgment(Judgment::Splits),
    Judgment(Judgment::Capturable),
    Judgment(Judgment::NoSize),
    Judgment(Judgment::Plain),
    Judgment(Judgment::NoMask),
    Judgment(Judgment::Depth),
}

impl Property {
    /// The answer of a cycle, and of a `type` of no constructor.
    fn assumed(self) -> u64 {
        match self {
            Property::Class | Property::Fields => TypeClass::GHOST.word(),
            Property::Judgment(_) => Judged::HOLDS.word(),
            Property::Built | Property::Code => 0,
            Property::Positive => 1,
            Property::Depth => unreachable!("`depth` is asked as `Reaches`, and answers no number"),
            Property::Chooses | Property::Holds(_) => 0,
            // A `type` met again inside its own fields has no value built
            // of them, and so not one.
            Property::OneValue | Property::OneValueBuilt => 0,
        }
    }

    /// `assumed`, as a part's answer: `depth`'s is nothing reached.
    fn assumed_answer(self) -> PartAnswer {
        match self {
            Property::Depth => PartAnswer::Reach(Reached::NOTHING),
            property => PartAnswer::Number(property.assumed()),
        }
    }

    /// `whole`, as a part's answer.
    fn whole_answer(self) -> PartAnswer {
        match self {
            Property::Depth => PartAnswer::Reach(Reached::NOTHING),
            property => PartAnswer::Number(property.whole()),
        }
    }

    /// `identity`, as a part's answer.
    fn identity_answer(self) -> PartAnswer {
        match self {
            Property::Depth => PartAnswer::Reach(Reached::NOTHING),
            property => PartAnswer::Number(property.identity()),
        }
    }

    /// The answer of a value of no part, which the parts of a
    /// constructor join to.
    fn whole(self) -> u64 {
        match self {
            Property::Built | Property::OneValue | Property::OneValueBuilt => 1,
            property => property.assumed(),
        }
    }

    /// What a part joined to it leaves as it is: what a tuple type and a
    /// branch start from, so that a tuple type of propositions, and a
    /// `match` whose branches are propositions, is one.
    fn identity(self) -> u64 {
        match self {
            Property::Class | Property::Fields => TypeClass::PROPOSITIONS.word(),
            property => property.whole(),
        }
    }

    /// The whole, with the answer of one more part.
    fn join(self, whole: u64, part: u64) -> u64 {
        match self {
            Property::Class | Property::Fields => TypeClass::of_word(whole)
                .join(TypeClass::of_word(part))
                .word(),
            Property::Judgment(_) => Judged::of_word(whole).and(Judged::of_word(part)).word(),
            Property::Built | Property::Positive | Property::OneValue | Property::OneValueBuilt => {
                whole & part
            }
            Property::Code => whole | part,
            Property::Chooses | Property::Holds(_) => whole | part,
            // The walk joins bounds in the world (`Walk::join`).
            Property::Depth => unreachable!("`depth` joins in the world"),
        }
    }

    /// What two constructors of a `type` give together, each the join of
    /// its fields; and what a round makes of what it assumed and what it
    /// found, which moves only one way.
    fn either(self, one: u64, other: u64) -> u64 {
        match self {
            Property::Built => one | other,
            property => property.join(one, other),
        }
    }

    /// What two branches of a `match` that waits give together.
    fn across(self, one: u64, other: u64) -> u64 {
        match self {
            Property::Class | Property::Fields => TypeClass::of_word(one)
                .shared(TypeClass::of_word(other))
                .word(),
            property => property.either(one, other),
        }
    }

    /// The property a part is asked: a field marked `tracked` reads a
    /// `ghost type` by its fields.
    fn of_part(self, mark: Option<Class>) -> Property {
        match self {
            Property::Class | Property::Fields if mark == Some(Class::Tracked) => Property::Fields,
            Property::Fields => Property::Class,
            property => property,
        }
    }

    /// What a part adds to its whole, under the mark of its binder.
    fn marked(self, answer: u64, mark: Option<Class>) -> u64 {
        match self {
            Property::Class | Property::Fields => TypeClass::of_word(answer).marked(mark).word(),
            // A part held `ghost` is not in the program.
            Property::Code if mark == Some(Class::Ghost) => 0,
            // A field held `ghost` is no value of the program.
            Property::Chooses if mark == Some(Class::Ghost) => 0,
            _ => answer,
        }
    }
}

/// A property asked of a type, where it is read.
#[derive(Clone, Copy, Debug, luminus_rules::Identity)]
pub struct PropertyAsked {
    pub(crate) property: Property,
    pub(crate) type_: Value,
    pub(crate) context: Context,
    pub(crate) clock: Clock,
    /// The facts in scope, for a judgment: the types of the hypotheses
    /// of a decided hole. A fact is named by its place in the list.
    pub(crate) facts: ValueList,
    /// The variables of the context that stand for a type of a known
    /// answer (`canonical.rs`).
    pub(crate) standing: Standing,
    /// The `type` at its key whose fields it is a part of, where it is
    /// one: so a part met again inside another `type`'s fields is
    /// another question, and a cycle is always met at a `type`.
    pub(crate) inside: Option<Handle<PropertyAsked>>,
    /// The `match`es that wait whose branches it is a part of, by their
    /// terms: a branch that is the same `match` again does not count.
    pub(crate) matching: Matching,
}

/// The `match`es being read, each its term, its block and the
/// environment it was read under.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Matching(Option<Handle<Box<[Opened]>>>);

/// A `match` being read: its block, its term, and the environment it was
/// read under.
type Opened = (Source, Term, Environment);

impl Matching {
    pub(crate) const NONE: Matching = Matching(None);
}

/// The variables that stand for a type of a known answer, each with it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Standing(Option<Handle<Box<[Stand]>>>);

impl Standing {
    pub(crate) const NONE: Standing = Standing(None);
}

/// A variable that stands for a type of a known answer: for positivity,
/// whether the type holds one of the `type`s being declared.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Stand {
    pub(crate) level: u32,
    pub(crate) answer: u64,
}

/// What a type is asked to fit: by its class, the mark of a binder, a
/// mark written inside a type, which must change nothing, a marked sort
/// the type is given for, or two marks of one binder, written and asked,
/// which must hold a value of the type alike; the mark of a binder read
/// at an instance of its type, the type a call gives it, which must take
/// it as a type not known takes it where it is written (`linear T` asks
/// `T` to be `free` or `linear` at each instance); or, as the type
/// of a value in the program, that it holds no function type with
/// something chosen at compile time (`chooses.rs`): such a value is held
/// `ghost`, or is a key.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Fit {
    Mark(Class),
    Instance(Class),
    Unchanged(Class),
    Sort(Class),
    Alike(Option<Class>, Option<Class>),
    InProgram,
}

impl Fit {
    /// The property of the type that says whether it fits.
    fn property(self) -> Property {
        match self {
            Fit::Mark(_) | Fit::Instance(_) | Fit::Unchanged(_) | Fit::Sort(_) | Fit::Alike(..) => {
                Property::Class
            }
            Fit::InProgram => Property::Chooses,
        }
    }
}

/// That a type fits, where a term asks it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Fitting {
    at: Handle<Asked>,
    type_: OfType,
    fit: Fit,
}

/// The tables of the questions of properties.
pub(crate) struct Tables {
    pub(crate) asked: Interned<PropertyAsked>,
    pub(crate) standing: Interned<Box<[Stand]>>,
    pub(crate) fitting: Interned<Fitting>,
    pub(crate) inside: Interned<(Handle<Asked>, Class)>,
    pub(crate) matching: Interned<Box<[Opened]>>,
    pub(crate) proofs: Interned<proofs::ProofRead>,
    pub(crate) bounds: Interned<Box<[depth::Bound]>>,
}

impl Tables {
    pub(crate) fn new() -> Tables {
        Tables {
            asked: Interned::new(),
            standing: Interned::new(),
            fitting: Interned::new(),
            inside: Interned::new(),
            matching: Interned::new(),
            proofs: Interned::new(),
            bounds: Interned::new(),
        }
    }
}

/// A property of a type; or, where it says so, of a `type` at its
/// arguments asked at its key, which answers a cycle by its assumption.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, PlacedNowhere)]
pub struct OfType(Handle<PropertyAsked>, bool, u8);

impl Reaches {
    fn new(world: &World<'_>, asked: PropertyAsked, former: bool) -> Reaches {
        Reaches(world.properties.asked.intern(asked), former)
    }
}

impl OfType {
    fn new(world: &World<'_>, asked: PropertyAsked, former: bool) -> OfType {
        OfType(
            world.properties.asked.intern(asked),
            former,
            asked.property.code(),
        )
    }
}

/// That a class fits where a term asks it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, PlacedNowhere)]
pub struct Fits(Handle<Fitting>);

/// The answer of a property, as the property writes it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
pub struct Answered(pub(crate) u64);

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
        self.1
            .then(|| Answered(Property::of_code(self.2).assumed()))
    }
}

/// What a type reaches (`depth.rs`), asked as a property is, with an
/// answer of its own: the bounds are interned in the world, and a
/// property's answer is a number.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, PlacedNowhere)]
pub struct Reaches(Handle<PropertyAsked>, bool);

impl Question for Reaches {
    type Answer = Reached;
    type Owner = Properties;
    /// A `type` met again inside its own fields reaches nothing more than
    /// the walk around it: a round assumes `NOTHING`, and settles at once
    /// at what it found (`Question::join`).
    fn assumption(self) -> Option<Reached> {
        self.1.then_some(Reached::NOTHING)
    }
}

/// The answer of a part as the walk keeps it: a number of every property
/// but `depth`, or what a type reaches.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum PartAnswer {
    Number(u64),
    Reach(Reached),
}

impl PartAnswer {
    /// The number of a property that answers one.
    fn number(self) -> u64 {
        match self {
            PartAnswer::Number(number) => number,
            PartAnswer::Reach(_) => unreachable!("a number of a property that is no `depth`"),
        }
    }

    /// What `depth` reaches.
    fn reach(self) -> Reached {
        match self {
            PartAnswer::Reach(reached) => reached,
            PartAnswer::Number(_) => unreachable!("what `depth` reaches"),
        }
    }
}

impl Question for Fits {
    type Answer = ();
    type Owner = Properties;
    const REQUIRED: bool = true;
}

impl World<'_> {
    /// The question of `property` of `type_`, read in `context` at
    /// `clock`, with no fact.
    pub(crate) fn property(
        &self,
        property: Property,
        type_: Value,
        context: Context,
        clock: Clock,
    ) -> OfType {
        self.property_asked(PropertyAsked {
            property,
            type_,
            context,
            clock,
            facts: ValueList::NONE,
            standing: Standing::NONE,
            inside: None,
            matching: Matching::NONE,
        })
    }

    /// What `type_`, read in `context` at `clock`, reaches (`depth.rs`).
    pub(crate) fn reaches(&self, type_: Value, context: Context, clock: Clock) -> Reaches {
        let asked = PropertyAsked {
            property: Property::Depth,
            type_,
            context,
            clock,
            facts: ValueList::NONE,
            standing: Standing::NONE,
            inside: None,
            matching: Matching::NONE,
        };
        Reaches::new(self, asked, false)
    }

    pub(crate) fn property_asked(&self, asked: PropertyAsked) -> OfType {
        OfType::new(self, asked, false)
    }

    /// That `type_`, read where `at` is, fits `fit`, read at `at`'s
    /// clock.
    pub(crate) fn fits(&self, at: Asked, type_: Value, context: Context, fit: Fit) -> Fits {
        let type_ = self.property(fit.property(), type_, context, at.clock);
        Fits(self.properties.fitting.intern(Fitting {
            at: self.asked.intern(at),
            type_,
            fit,
        }))
    }

    fn stands(&self, standing: Standing) -> &[Stand] {
        standing
            .0
            .map_or(&[], |id| self.properties.standing.get(id))
    }

    fn standing_of(&self, mut stands: Vec<Stand>) -> Standing {
        if stands.is_empty() {
            return Standing::NONE;
        }
        stands.sort_unstable_by_key(|stand| stand.level);
        Standing(Some(self.properties.standing.intern(stands.into())))
    }
}

/// The answer of a part that is a `match` met again inside its own
/// branches, which does not count (`language/theory.md`, The class):
/// above every answer a property writes.
const NOT_COUNTED: u64 = 1 << 40;

/// A question the walk asks of a part.
#[derive(Clone, Copy, Debug)]
enum Asking {
    Type(PropertyAsked),
    Former(PropertyAsked),
}

/// What the walk does next: a property's number, what `depth` reaches,
/// or the questions it asks of its parts.
#[derive(Clone, Debug)]
enum Next {
    Answer(u64),
    Reached(Reached),
    Ask(Vec<Asking>, Then),
}

/// What the walk does next, as its rule keeps it across the questions
/// it asks.
#[derive(Clone, Copy)]
enum Kept {
    Answer(PartAnswer),
    Ask(Array<Asking>, Boxed<Then>),
}

impl Next {
    /// The walk answers `answer`.
    fn of(answer: PartAnswer) -> Next {
        match answer {
            PartAnswer::Number(number) => Next::Answer(number),
            PartAnswer::Reach(reached) => Next::Reached(reached),
        }
    }

    fn kept(self, world: &World<'_>) -> Kept {
        match self {
            Next::Answer(answer) => Kept::Answer(PartAnswer::Number(answer)),
            Next::Reached(reached) => Kept::Answer(PartAnswer::Reach(reached)),
            Next::Ask(asks, then) => Kept::Ask(Array::of(asks, world), Boxed::new(then, world)),
        }
    }
}

/// What the walk does with the answers of the questions it asked.
#[derive(Clone, Debug)]
enum Then {
    /// The answer of the one question asked is the answer.
    Same,
    /// The bounds the `type` asked at its key reaches, each variable of
    /// the key read back at the level it was renamed from.
    Renamed(Vec<(u32, u32)>),
    /// The answers of parts, each joined into its group under its mark;
    /// the groups, constructors or branches, together.
    Parts {
        groups: Vec<PartAnswer>,
        parts: Vec<(usize, Option<Class>)>,
        branches: bool,
        ending: Ending,
    },
    /// The class of the type, for a judgment of what is in memory; the
    /// walk goes on by its shape where it does not answer.
    ByClass(Judgment),
    /// The answers of the arguments of a `type` that are types, each
    /// known or the next answer: it is asked at its key.
    Former {
        node: Value,
        types: Vec<(usize, Option<u64>)>,
    },
    /// Whether each field of each constructor of a `type` at its key can
    /// be built, for a judgment of what is in memory.
    Built {
        judgment: Judgment,
        fields: Vec<usize>,
    },
    /// The class of the result of a function type of a kind: the
    /// function type is a proposition where its result is.
    Function(Kind),
    /// The answers of the premises of an instance: each holds.
    Premises { start: u64 },
}

/// What is done to the whole once the parts are joined.
#[derive(Clone, Copy, Debug)]
enum Ending {
    Nothing,
    /// A `type` that is used once and needs a tag is in the program.
    Tagged(Global, Instance),
    /// The class the branches of a `match` share, with what the sort the
    /// `match` belongs to selects, where the sort is known.
    Sorted(Option<Class>),
}

/// A type at its weak head, as the walk reads it.
#[derive(Clone, Copy, Debug)]
enum Shape {
    Sort,
    Function {
        kind: Kind,
        closure: Closure,
    },
    Tuple(Closure),
    /// A `type` at its arguments.
    Former {
        global: Global,
        instance: Instance,
        arguments: ValueList,
    },
    /// A `type` of the block in work declared and not yet whole at the
    /// clock: its declared type alone is known.
    Ahead {
        global: Global,
        instance: Instance,
        arguments: ValueList,
    },
    /// A declared former: an `external` that gives a sort.
    Declared {
        global: Global,
        instance: Instance,
        arguments: ValueList,
    },
    /// A `match` that waits: on its scrutinee, a variable at `level`
    /// where it is one.
    Branches {
        level: Option<u32>,
        scrutinee: Value,
        closure: Closure,
    },
    /// A variable that stands for a type of a known answer.
    Standing(u64),
    /// A variable, an application of one, a projection or a call that
    /// does not reduce.
    Waiting,
}

/// One step of the rule of a property: what it reads.
#[derive(Clone, Copy)]
struct Walk<'w, 'b, R = Region<'w>> {
    world: &'w World<'b>,
    asked: PropertyAsked,
    reader: Reader<'w, 'b, R>,
    /// The `type` at its key whose fields the parts asked are of.
    within: Option<Handle<PropertyAsked>>,
}

impl<'w, 'b> Walk<'w, 'b, ()> {
    fn new(world: &'w World<'b>, asked: PropertyAsked) -> Self {
        Walk {
            world,
            asked,
            within: asked.inside,
            reader: Reader {
                world,
                region: (),
                clock: asked.clock,
                refinements: world.refinements(asked.context),
                context: asked.context,
                depth: world.depth(asked.context),
                reading: crate::evaluate::Reading::Opened,
            },
        }
    }

    /// This step, read in the run whose region is `region`.
    fn in_run<'run>(self, region: Region<'run>) -> Walk<'run, 'b>
    where
        'w: 'run,
    {
        Walk {
            world: self.world,
            asked: self.asked,
            reader: self.reader.in_run(region),
            within: self.within,
        }
    }
}

impl<'w> InRun<'w> for Walk<'w, '_> {
    fn region(self) -> Region<'w> {
        self.reader.region
    }
}

impl<'w, 'b> Walk<'w, 'b> {
    fn store(&self) -> &'w crate::values::Store {
        &self.world.store
    }

    fn depth(&self) -> u32 {
        self.world.depth(self.asked.context)
    }

    /// The same question of another type, read in another context.
    fn part(&self, property: Property, type_: Value, context: Context) -> Asking {
        Asking::Type(PropertyAsked {
            property,
            type_,
            context,
            inside: self.within,
            ..self.asked
        })
    }

    /// The first step of `OfType`: of a `type` at its key where `former`.
    #[waits]
    fn first(self, former: bool) -> Result<Next, Wrong> {
        if former {
            self.former_start().await
        } else {
            self.start().await
        }
    }

    /// The step at the start of `OfType`.
    #[waits]
    fn start(self) -> Result<Next, Wrong> {
        let (type_, shape) = self.shape(self.asked.type_).await?;
        if let Property::Judgment(judgment) = self.asked.property {
            if !matches!(shape, Shape::Standing(_))
                && let Some(fact) = self.fact_answering(judgment, type_).await?
            {
                return Ok(Next::Answer(Judged::holds_by(fact)?.word()));
            }
            if matches!(judgment, Judgment::NoSize | Judgment::Plain)
                && !matches!(shape, Shape::Standing(_))
            {
                return Ok(Next::Ask(
                    vec![self.part(Property::Class, type_, self.asked.context)],
                    Then::ByClass(judgment),
                ));
            }
        }
        self.by_shape(type_, shape).await
    }

    /// The step of a type by its shape.
    #[waits]
    fn by_shape(self, type_: Value, shape: Shape) -> Result<Next, Wrong> {
        let property = self.asked.property;
        match shape {
            Shape::Standing(answer) => Ok(Next::Answer(match property {
                // A type that holds one of those being declared stands as
                // a part of the type it is given to: in a position the
                // walk reads, it is that type's occurrence.
                Property::Positive => 1,
                _ => answer,
            })),
            Shape::Tuple(closure) => self.fields(closure, Ending::Nothing).await,
            Shape::Former {
                global,
                instance,
                arguments,
            } => self.abstracted(global, instance, arguments, type_).await,
            // No term builds a value of a `match` that waits.
            Shape::Branches { .. } if property == Property::OneValueBuilt => Ok(Next::Answer(0)),
            Shape::Branches {
                level,
                scrutinee,
                closure,
            } => self.branches((level, scrutinee), closure, type_).await,
            _ => self.by_shape_leaf(type_, shape).await,
        }
    }

    /// A `type` at its arguments: one being declared stands where
    /// positivity reads it, and is not read.
    #[waits]
    fn former_shape(
        self,
        global: Global,
        instance: Instance,
        arguments: ValueList,
    ) -> Result<Shape, Wrong> {
        Ok(
            if self.whole(global).await?
                && !(self.asked.property == Property::Positive
                    && self.being_declared(global).await?)
            {
                Shape::Former {
                    global,
                    instance,
                    arguments,
                }
            } else {
                Shape::Ahead {
                    global,
                    instance,
                    arguments,
                }
            },
        )
    }

    /// The type at its weak head, and its shape.
    #[waits]
    fn shape(self, type_: Value) -> Result<(Value, Shape), Wrong> {
        let type_ = self.reader.weak_head(type_).await?;
        self.shape_at_head(type_).await
    }

    /// The shape of a type at its weak head, and the type.
    #[waits]
    fn shape_at_head(self, read: WeakHead) -> Result<(Value, Shape), Wrong> {
        let mut type_ = read.value();
        let store = self.store();
        if let Node::Waits { head, spine } = store.node(read)
            && !matches!(head, Head::Join(_))
            && let Some((Elimination::Match(closure), before)) =
                store.eliminations(spine).split_last()
        {
            let level = match (head, before) {
                (Head::Variable(level), []) => Some(level),
                _ => None,
            };
            let spine = before.iter().fold(Spine::NONE, |spine, elimination| {
                store.extend(spine, *elimination)
            });
            let scrutinee = store.value(Node::Waits {
                head: head.into(),
                spine,
            });
            let closure = *closure;
            return Ok((
                type_,
                Shape::Branches {
                    level,
                    scrutinee,
                    closure,
                },
            ));
        }
        let shape = match store.node(read) {
            Node::Sort { .. } => Shape::Sort,
            Node::FunctionType { kind, closure } => Shape::Function {
                kind: self.reader.kind(kind).await?,
                closure,
            },
            Node::TupleType(closure) => Shape::Tuple(closure),
            Node::Rigid {
                global,
                instance,
                arguments,
            } => match self.reader.declaration(global).await? {
                Some((Declaration::Former { .. }, _)) => {
                    self.former_shape(global, instance, arguments).await?
                }
                _ => return Err(Wrong::NotAType),
            },
            Node::Waits {
                head: Head::Global(global, instance),
                spine,
            } => {
                let arguments = match store.eliminations(spine)[..] {
                    [] => Some(ValueList::NONE),
                    [Elimination::Apply(arguments)] => Some(arguments),
                    _ => None,
                };
                let whole = self.reader.declaration_whole(global).await?;
                match (self.reader.declaration(global).await?, whole, arguments) {
                    (Some((Declaration::External { .. }, _)), _, Some(arguments)) => {
                        Shape::Declared {
                            global,
                            instance,
                            arguments,
                        }
                    }
                    (
                        Some((Declaration::Declared { .. }, _)),
                        Some((Declaration::Former { .. }, _)),
                        Some(arguments),
                    ) => Shape::Ahead {
                        global,
                        instance,
                        arguments,
                    },
                    // A mention read before its `type` was declared, read
                    // where it is.
                    (Some((Declaration::Former { .. }, _)), _, Some(arguments)) => {
                        type_ = store.value(Node::Rigid {
                            global,
                            instance,
                            arguments,
                        });
                        self.former_shape(global, instance, arguments).await?
                    }
                    (None, ..) => {
                        return Err(Wrong::Undeclared);
                    }
                    _ => Shape::Waiting,
                }
            }
            Node::Waits {
                head: Head::Variable(level),
                spine,
            } => match store.eliminations(spine)[..] {
                [] => match self
                    .world
                    .stands(self.asked.standing)
                    .iter()
                    .find(|stand| stand.level == level)
                {
                    Some(stand) => Shape::Standing(stand.answer),
                    None => Shape::Waiting,
                },
                _ => Shape::Waiting,
            },
            Node::Waits { .. } => Shape::Waiting,
            _ => return Err(Wrong::NotAType),
        };
        Ok((type_, shape))
    }

    /// The fields of a tuple type, each a part with its mark, each under
    /// a new variable for those before it.
    #[waits]
    fn fields(self, closure: Closure, ending: Ending) -> Result<Next, Wrong> {
        let property = self.asked.property;
        let mut next = Parts::new(self, &[property.identity_answer()]);
        let mut context = self.asked.context;
        let mut values = FrozenArray::new();
        let binders = self.freeze(&self.world.binder_marks(closure));
        for index in 0..self.reader.binders(closure) {
            let mark = binders.get(index).copied().flatten();
            let type_ = self.reader.binder_type(closure, values.read()).await?;
            next = self.field(
                next,
                FieldAt {
                    group: 0,
                    type_,
                    context,
                    mark,
                },
            );
            values = values.push(self, self.store().variable(self.world.depth(context)));
            context = self.world.bind(context, type_, None);
        }
        Ok(next.then(false, ending))
    }

    /// A field of a value, a part under its mark: a judgment of what is
    /// in memory reads a field held `ghost` or `tracked` as having no
    /// byte, and `NoMask` one held `ghost` as holding no token.
    fn field(self, next: Parts<'w>, at: FieldAt) -> Parts<'w> {
        let FieldAt {
            group,
            type_,
            context,
            mark,
        } = at;
        let property = self.asked.property;
        let erased = matches!(mark, Some(Class::Ghost | Class::Tracked));
        let known = match property {
            Property::Judgment(Judgment::NoSize) if erased => Some(Judged::HOLDS),
            Property::Judgment(Judgment::Plain) if erased => Some(Judged::FAILS),
            Property::Judgment(Judgment::NoMask) if mark == Some(Class::Ghost) => {
                Some(Judged::HOLDS)
            }
            _ => None,
        };
        match known {
            Some(answer) => next.known(self, property, group, answer.word()),
            None => next.ask(
                self,
                self.part(property.of_part(mark), type_, context),
                group,
                mark,
            ),
        }
    }

    /// A `type` at its arguments: the answer of each argument that is a
    /// type is asked first, and the `type` is asked at its key with it.
    #[waits]
    fn abstracted(
        self,
        global: Global,
        instance: Instance,
        arguments: ValueList,
        type_: Value,
    ) -> Result<Next, Wrong> {
        let property = self.asked.property;
        let arguments_list = self.store().list(arguments);
        let sorts = self.freeze(&self.sort_binders(global, instance, arguments_list).await?);
        // Each argument that is a type, with the question asked of it
        // where its answer is not known.
        let mut types: FrozenArray<'w, ((usize, Option<u64>), Option<Asking>)> = FrozenArray::new();
        for position in 0..arguments_list.len() {
            let argument = arguments_list[position];
            let of_a_sort = sorts.get(position).copied().unwrap_or(false);
            if property == Property::Positive {
                let holds = self.mentions_declared(argument).await?;
                match (of_a_sort, holds) {
                    // An index or a value is compared and never held.
                    (false, true) => return Ok(Next::Answer(0)),
                    (false, false) => {}
                    (true, false) => types = types.push(self, ((position, Some(0)), None)),
                    (true, true) => {
                        let asking = self.part(property, argument, self.asked.context);
                        types = types.push(self, ((position, None), Some(asking)));
                    }
                }
                continue;
            }
            // A bound a type reaches is a value of it, which no answer
            // stands for: the type stays in the key.
            if of_a_sort && property != Property::Depth {
                let asked = match property {
                    Property::Fields => Property::Class,
                    property => property,
                };
                let asking = self.part(asked, argument, self.asked.context);
                types = types.push(self, ((position, None), Some(asking)));
            }
        }
        Ok(Next::Ask(
            types.iter().filter_map(|(_, asking)| *asking).collect(),
            Then::Former {
                node: type_,
                types: types.iter().map(|(known, _)| *known).collect(),
            },
        ))
    }

    /// Whether each binder of the declared type of a member, at the
    /// arguments, is a sort, in order.
    #[waits]
    fn sort_binders<'a>(
        self,
        global: Global,
        instance: Instance,
        arguments: &'a [Value],
    ) -> Result<Vec<bool>, Wrong> {
        let declared = self.reader.declared_type(global, instance).await?;
        let Node::FunctionType { closure, .. } =
            self.store().node(self.reader.weak_head(declared).await?)
        else {
            return Ok(Vec::new());
        };
        let mut sorts = FrozenArray::new();
        let count = self.reader.binders(closure).min(arguments.len());
        for position in 0..count {
            let binder = self
                .reader
                .binder_type(closure, &arguments[..position])
                .await?;
            let binder = self.reader.weak_head(binder).await?;
            sorts = sorts.push(self, matches!(self.store().node(binder), Node::Sort { .. }));
        }
        Ok(sorts.to_vec())
    }

    /// The class the sort that ends the declared type of a member writes,
    /// at its arguments. None where it writes none.
    #[waits]
    fn stated_class(
        self,
        global: Global,
        instance: Instance,
        arguments: ValueList,
    ) -> Result<Option<Class>, Wrong> {
        let mut sort = self.reader.declared_type(global, instance).await?;
        let arguments = self.store().list(arguments);
        // Applied to all it takes, of none where it takes none.
        if let Node::FunctionType { closure, .. } =
            self.store().node(self.reader.weak_head(sort).await?)
        {
            sort = self.reader.result(closure, arguments).await?;
        } else if !arguments.is_empty() {
            return Err(Wrong::Malformed);
        }
        match self.store().node(self.reader.weak_head(sort).await?) {
            Node::Sort { class, .. } => Ok(class),
            _ => Err(Wrong::NotAType),
        }
    }

    /// The branches of a `match` that waits, over new variables for the
    /// fields of each constructor of the type of its scrutinee: on the
    /// variable at `level`, the type read again with the variable solved
    /// as the constructor; on anything else, the branch.
    #[waits]
    fn branches(
        self,
        (level, scrutinee): (Option<u32>, Value),
        closure: Closure,
        type_: Value,
    ) -> Result<Next, Wrong> {
        let property = self.asked.property;
        let open = self
            .asked
            .matching
            .0
            .map_or(&[][..], |id| self.world.properties.matching.get(id));
        if let Some((_, _, environment)) = open
            .iter()
            .find(|(source, term, _)| (*source, *term) == (closure.source, closure.term))
        {
            let environment = *environment;
            return self.again(closure, environment, type_).await;
        }
        let matching = {
            let mut matching = open.to_vec();
            matching.push((closure.source, closure.term, closure.environment));
            Matching(Some(self.world.properties.matching.intern(matching.into())))
        };
        let Some(scrutinee_type) = self.type_of_waiting(scrutinee, self.asked.context).await?
        else {
            return self.waiting_leaf(type_).await;
        };
        let scrutinee_type = self.reader.weak_head(scrutinee_type).await?;
        self.reader.weak_head(scrutinee).await?;
        // No value being declared chooses the branch: no type being
        // declared stands in the scrutinee or its type.
        if property == Property::Positive
            && (self.mentions_declared(scrutinee).await?
                || self.mentions_declared(scrutinee_type.value()).await?)
        {
            return Ok(Next::Answer(0));
        }
        let Node::Rigid {
            global,
            instance,
            arguments,
        } = self.store().node(scrutinee_type)
        else {
            return self.waiting_leaf(type_).await;
        };
        let Some((Declaration::Former { parameters, .. }, _)) =
            self.reader.declaration(global).await?
        else {
            return self.waiting_leaf(type_).await;
        };
        let arguments = self.store().list(arguments);
        let parameters = &arguments[..(parameters as usize).min(arguments.len())];
        let constructors = self.freeze(&self.constructors(global));
        let mut next = Parts::new(self, &vec![property.identity_answer(); constructors.len()]);
        for number in 0..constructors.len() {
            let constructor = constructors[number];
            let (value, context) = self
                .constructed(constructor, instance, parameters, self.asked.context)
                .await?;
            let (branch, context) = match level {
                Some(level) => {
                    let refinements =
                        self.store()
                            .refine(self.world.refinements(context), level, value);
                    (type_, self.world.refine(context, refinements))
                }
                None => (
                    self.reader
                        .eliminate(value, self.freeze(&[Elimination::Match(closure)]))
                        .await?,
                    context,
                ),
            };
            next = next.ask(
                self,
                Asking::Type(PropertyAsked {
                    property,
                    type_: branch,
                    context,
                    inside: self.within,
                    matching,
                    ..self.asked
                }),
                number,
                None,
            );
        }
        if next.asks.is_empty() {
            return Ok(Next::of(property.assumed_answer()));
        }
        let ending = match property {
            Property::Class | Property::Fields => {
                match self.waiting_sort(type_, self.asked.context).await? {
                    Some(sort) => Ending::Sorted(sort),
                    None => Ending::Nothing,
                }
            }
            _ => Ending::Nothing,
        };
        Ok(next.then(true, ending))
    }

    /// A branch that is the same `match` again, read under `environment`
    /// further out: it does not count; it can be built; for `depth` it is a part that
    /// waits; for positivity it is the assumption where it holds the
    /// `type`s being declared where the `match` further out held them, as
    /// a definition that calls itself with the type in the same
    /// parameter does (`language/syntax.md`, Positivity).
    #[waits]
    fn again(
        self,
        closure: Closure,
        environment: Environment,
        type_: Value,
    ) -> Result<Next, Wrong> {
        match self.asked.property {
            Property::Positive => {}
            Property::Depth => return self.waiting_leaf(type_).await,
            // The same `match` at another value waits on that value, and
            // what waits is never shown to have no value (rule 5 of
            // Rules): `10 < natural(f)` can be built.
            Property::Built => return Ok(Next::Answer(1)),
            _ => return Ok(Next::Answer(NOT_COUNTED)),
        }
        let store = self.store();
        let range = self.world.source(closure.source).free_range(closure.term);
        for index in 0..range {
            let (Some(inner), Some(outer)) = (
                store.lookup(closure.environment, index),
                store.lookup(environment, index),
            ) else {
                continue;
            };
            let same = self.reader.converts(inner, outer).await?;
            if !same && self.mentions_declared(inner).await? {
                return Ok(Next::Answer(0));
            }
        }
        Ok(Next::Answer(1))
    }

    /// Whether every constructor of a `type` is declared at the clock.
    #[waits]
    fn whole(self, former: Global) -> Result<bool, Wrong> {
        let constructors = self.world.source(former.source).constructors(former.member);
        for &member in constructors {
            let constructor = Global {
                source: former.source,
                member,
            };
            if self.reader.declaration(constructor).await?.is_none() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The constructors of a `type`, in order.
    fn constructors(&self, former: Global) -> Vec<Global> {
        self.world
            .source(former.source)
            .constructors(former.member)
            .iter()
            .map(|member| Global {
                source: former.source,
                member: *member,
            })
            .collect()
    }

    /// The closure of the declared type of a constructor, where it is a
    /// function type.
    #[waits]
    fn constructor_closure(
        self,
        constructor: Global,
        instance: Instance,
    ) -> Result<Option<Closure>, Wrong> {
        let declared = self.reader.declared_type(constructor, instance).await?;
        Ok(
            match self.store().node(self.reader.weak_head(declared).await?) {
                Node::FunctionType { closure, .. } => Some(closure),
                _ => None,
            },
        )
    }

    /// A constructor at `parameters` over new variables for its fields,
    /// bound in `context`: the value, and the context.
    #[waits]
    fn constructed(
        self,
        constructor: Global,
        instance: Instance,
        parameters: &'w [Value],
        context: Context,
    ) -> Result<(Value, Context), Wrong> {
        let mut arguments = FrozenArray::of(self, parameters);
        let mut context = context;
        if let Some(closure) = self.constructor_closure(constructor, instance).await? {
            for _ in parameters.len()..self.reader.binders(closure) {
                let type_ = self.reader.binder_type(closure, arguments.read()).await?;
                arguments = arguments.push(self, self.store().variable(self.world.depth(context)));
                context = self.world.bind(context, type_, None);
            }
        }
        Ok((
            self.reader
                .constructed(constructor, instance, arguments.read())
                .await?,
            context,
        ))
    }

    /// The type of a value that waits, read in `context`, where it is
    /// known.
    #[waits]
    fn type_of_waiting(self, value: Value, context: Context) -> Result<Option<Value>, Wrong> {
        Reader {
            context,
            depth: self.world.depth(context),
            refinements: self.world.refinements(context),
            ..self.reader
        }
        .type_of(value)
        .await
    }

    /// The class of the sort a value that waits, read in `context`,
    /// belongs to; none where its type is not found. `Err(NotAType)` where its type is no sort.
    #[waits]
    fn waiting_sort(self, value: Value, context: Context) -> Result<Option<Option<Class>>, Wrong> {
        let Some(type_) = self.type_of_waiting(value, context).await? else {
            return Ok(None);
        };
        match self.store().node(self.reader.weak_head(type_).await?) {
            Node::Sort { class, .. } => Ok(Some(class)),
            _ => Err(Wrong::NotAType),
        }
    }

    /// A value that waits, where the walk reads it by what it waits on.
    #[waits]
    fn waiting_leaf(self, type_: Value) -> Result<Next, Wrong> {
        self.by_shape_leaf(type_, Shape::Waiting).await
    }

    #[waits]
    fn by_shape_leaf(self, type_: Value, shape: Shape) -> Result<Next, Wrong> {
        match self.asked.property {
            Property::Class | Property::Fields => self.class_leaf(type_, shape).await,
            Property::Judgment(judgment) => self.judgment_leaf(judgment, type_, shape).await,
            Property::Built => Ok(Next::Answer(1)),
            Property::Positive => self.positive_leaf(type_, shape).await,
            Property::Depth => self.depth_leaf(type_, shape).await,
            Property::Code => self.code_leaf(shape).await,
            Property::Chooses => self.chooses_leaf(shape).await,
            Property::OneValue => self.one_value_leaf(type_, shape).await,
            Property::OneValueBuilt => Ok(Next::Answer(0)),
            Property::Holds(sought) => self.holds_leaf(shape, sought).await,
        }
    }

    /// Whether a type the walk reads without its parts holds a code
    /// address: a function type that runs does; a declared former holds
    /// what the arguments it contains hold; anything else holds none.
    #[waits]
    fn code_leaf(self, shape: Shape) -> Result<Next, Wrong> {
        match shape {
            Shape::Function { kind, .. } => Ok(Next::Answer(u64::from(kind == Kind::Runs))),
            Shape::Declared {
                global,
                instance,
                arguments,
            } => self.contained(global, instance, arguments).await,
            _ => Ok(Next::Answer(0)),
        }
    }

    /// Whether a type the walk reads without its parts holds a value of
    /// the known former `sought`: that former does; another declared
    /// former holds what the arguments it contains hold; anything else
    /// holds none.
    #[waits]
    fn holds_leaf(self, shape: Shape, sought: Sought) -> Result<Next, Wrong> {
        match shape {
            Shape::Declared { global, .. } if self.reader.known(global) == Some(sought.known()) => {
                Ok(Next::Answer(1))
            }
            Shape::Declared {
                global,
                instance,
                arguments,
            } => self.contained(global, instance, arguments).await,
            _ => Ok(Next::Answer(0)),
        }
    }

    /// The arguments of a declared former, each with the polarity its
    /// declaration states of its binder: `Mixed` where it states none or
    /// the binder is no sort.
    #[waits]
    fn polarities(
        self,
        global: Global,
        instance: Instance,
        arguments: ValueList,
    ) -> Result<Vec<(Value, Polarity)>, Wrong> {
        let Some((Declaration::External { polarities, .. }, _)) =
            self.reader.declaration(global).await?
        else {
            return Err(Wrong::Malformed);
        };
        let arguments = self.store().list(arguments);
        let sorts = self.sort_binders(global, instance, arguments).await?;
        Ok(arguments
            .iter()
            .enumerate()
            .map(|(position, argument)| {
                let polarity = if sorts.get(position).copied().unwrap_or(false) {
                    polarities.of(position as u32)
                } else {
                    Polarity::Mixed
                };
                (*argument, polarity)
            })
            .collect())
    }

    /// The arguments of a declared former the walk enters, each a part.
    #[waits]
    fn contained(
        self,
        global: Global,
        instance: Instance,
        arguments: ValueList,
    ) -> Result<Next, Wrong> {
        let property = self.asked.property;
        let polarities = self.polarities(global, instance, arguments).await?;
        let mut next = Parts::new(self, &[property.whole_answer()]);
        for (argument, polarity) in polarities {
            if polarity == Polarity::Contained {
                next = next.ask(
                    self,
                    self.part(property, argument, self.asked.context),
                    0,
                    None,
                );
            }
        }
        Ok(next.then(false, Ending::Nothing))
    }

    /// Whether `former` is the `Array` of the table of formers.
    fn is_array(&self, former: Global) -> bool {
        matches!(
            self.reader.known(former),
            Some(Known::Former {
                table: Some(Table::Array),
                ..
            })
        )
    }

    /// The whole, with the answer of one more part.
    fn join(&self, whole: PartAnswer, part: PartAnswer) -> PartAnswer {
        match self.asked.property {
            Property::Depth => {
                PartAnswer::Reach(self.world.reach_join(whole.reach(), part.reach()))
            }
            property => PartAnswer::Number(property.join(whole.number(), part.number())),
        }
    }

    /// The step after the questions of a step are answered.
    #[waits]
    fn then(self, then: &'w Then, answers: &'w [PartAnswer]) -> Result<Next, Wrong> {
        let property = self.asked.property;
        match then {
            Then::Same => Ok(Next::of(answers[0])),
            Then::Renamed(renaming) => self
                .reach_back(answers[0].reach(), renaming)
                .await
                .map(Next::Reached),
            Then::Parts {
                groups,
                parts,
                branches,
                ending,
            } => {
                let (branches, ending) = (*branches, *ending);
                let whole = self.whole_of(groups, parts, branches, answers);
                match whole {
                    Some(whole) => self.ended(whole, ending).await.map(Next::of),
                    // A `match` none of whose branches counts does not
                    // count either; it reaches nothing.
                    None if branches && property == Property::Depth => {
                        Ok(Next::Reached(Reached::NOTHING))
                    }
                    None if branches => Ok(Next::Answer(NOT_COUNTED)),
                    None => Ok(Next::of(property.assumed_answer())),
                }
            }
            Then::ByClass(judgment) => {
                let class = TypeClass::of_word(answers[0].number());
                if class.in_program == class::Answer::No {
                    // What is not in the program has no byte, and no list
                    // of bytes is a value of it.
                    return Ok(Next::Answer(if *judgment == Judgment::NoSize {
                        Judged::HOLDS.word()
                    } else {
                        Judged::FAILS.word()
                    }));
                }
                let (type_, shape) = self.shape(self.asked.type_).await?;
                self.by_shape(type_, shape).await
            }
            Then::Former { node, types } => self.former_key(*node, types, answers).await,
            Then::Function(kind) => Ok(Next::Answer(
                TypeClass {
                    proposition: answers[0] != PartAnswer::Number(NOT_COUNTED)
                        && TypeClass::of_word(answers[0].number()).proposition,
                    ..class::kind_class(*kind)
                }
                .word(),
            )),
            Then::Built { judgment, fields } => self.built(*judgment, fields, answers).await,
            Then::Premises { start } => Ok(Next::Answer(
                answers.iter().fold(*start, |whole, answer| {
                    property.join(whole, answer.number())
                }),
            )),
        }
    }

    /// The parts joined into their groups and the groups into the whole;
    /// none where no group counts.
    fn whole_of(
        &self,
        groups: &[PartAnswer],
        parts: &[(usize, Option<Class>)],
        branches: bool,
        answers: &[PartAnswer],
    ) -> Option<PartAnswer> {
        let property = self.asked.property;
        let mut groups = groups.to_vec();
        // A part that is a `match` met again does not count, and
        // neither does a branch that is nothing else.
        let mut counted = vec![false; groups.len()];
        for ((group, mark), answer) in parts.iter().zip(answers) {
            if *answer == PartAnswer::Number(NOT_COUNTED) {
                continue;
            }
            counted[*group] = true;
            let marked = match *answer {
                PartAnswer::Number(number) => PartAnswer::Number(property.marked(number, *mark)),
                reached @ PartAnswer::Reach(_) => reached,
            };
            groups[*group] = self.join(groups[*group], marked);
        }
        let mut whole = None;
        for (group, counted) in groups.into_iter().zip(counted) {
            if branches && !counted {
                continue;
            }
            whole = Some(match whole {
                None => group,
                Some(whole) if property == Property::Depth => self.join(whole, group),
                Some(whole) if branches => {
                    PartAnswer::Number(property.across(whole.number(), group.number()))
                }
                Some(whole) => PartAnswer::Number(property.either(whole.number(), group.number())),
            });
        }
        whole
    }

    /// The answer of a whole, ended as it says.
    #[waits]
    fn ended(self, whole: PartAnswer, ending: Ending) -> Result<PartAnswer, Wrong> {
        match ending {
            Ending::Nothing => Ok(whole),
            Ending::Tagged(former, instance) => {
                let mut class = TypeClass::of_word(whole.number());
                if class.used_once != class::Answer::No
                    && class.in_program < class.used_once
                    && self.needs_tag(former, instance).await?
                {
                    class.in_program = class.used_once;
                }
                Ok(PartAnswer::Number(class.word()))
            }
            Ending::Sorted(sort) => Ok(PartAnswer::Number(
                TypeClass::of_word(whole.number()).sorted(sort).word(),
            )),
        }
    }

    /// The step at the start of `OfFormer`: the fields of each
    /// constructor of the `type` at its key, unless the property answers
    /// by what the `type` states.
    #[waits]
    fn former_start(self) -> Result<Next, Wrong> {
        let property = self.asked.property;
        let type_ = self.reader.weak_head(self.asked.type_).await?;
        let Node::Rigid {
            global,
            instance,
            arguments,
        } = self.store().node(type_)
        else {
            return Err(Wrong::Malformed);
        };
        let stated = self.stated_class(global, instance, arguments).await?;
        match property {
            Property::Class => {
                if let Some(class) = stated {
                    return Ok(Next::Answer(TypeClass::stated(class).word()));
                }
            }
            // Inside a value held `tracked` only a `ghost type` is read by
            // its fields: one that states another class has that class.
            Property::Fields => {
                if let Some(class) = stated
                    && class != Class::Ghost
                {
                    return Ok(Next::Answer(TypeClass::stated(class).word()));
                }
            }
            Property::Judgment(judgment @ (Judgment::NoSize | Judgment::Plain)) => {
                let built = self
                    .each_field((global, instance, arguments), (Each::Built, &[]))
                    .await?;
                // Each field asks one question, in the group of its
                // constructor.
                let mut fields = vec![0; built.groups.len()];
                for (_, group, _) in built.asks.iter() {
                    fields[*group] += 1;
                }
                return Ok(Next::Ask(
                    built.asks.iter().map(|(asking, ..)| *asking).collect(),
                    Then::Built { judgment, fields },
                ));
            }
            Property::Judgment(Judgment::Splits) => {}
            Property::Judgment(_) if stated == Some(Class::Proposition) => {
                return Ok(Next::Answer(Judged::HOLDS.word()));
            }
            // A proposition reaches nothing (rule 4 of Rules).
            Property::Depth if stated == Some(Class::Proposition) => {
                return Ok(Next::Reached(Reached::NOTHING));
            }
            Property::OneValue => {
                if let Some(answer) = self.one_value_of_former(global, stated).await? {
                    return Ok(Next::Answer(answer));
                }
            }
            Property::OneValueBuilt => {
                if !self.one_value_built_of_former(global, arguments).await? {
                    return Ok(Next::Answer(0));
                }
            }
            _ => {}
        }
        let next = self
            .each_field((global, instance, arguments), (Each::Field, &[]))
            .await?;
        let ending = match property {
            Property::Class | Property::Fields => Ending::Tagged(global, instance),
            _ => Ending::Nothing,
        };
        Ok(next.then(false, ending))
    }

    /// Each field of each constructor of a `type` at its arguments, each
    /// under new variables for those before it, the constructor its group,
    /// added to the parts as `each` says; `built` says, for
    /// `Each::BuiltField`, which constructors can be built.
    #[waits]
    fn each_field(
        self,
        (former, instance, arguments): (Global, Instance, ValueList),
        (each, built): (Each, &'w [bool]),
    ) -> Result<Parts<'w>, Wrong> {
        let property = self.asked.property;
        let Some((Declaration::Former { parameters, .. }, _)) =
            self.reader.declaration(former).await?
        else {
            return Err(Wrong::Malformed);
        };
        let arguments = self.store().list(arguments);
        let parameters = &arguments[..(parameters as usize).min(arguments.len())];
        let constructors = self.freeze(&self.constructors(former));
        let mut next = Parts::new(self, &[]);
        for &constructor in constructors {
            let group = next.groups.len();
            next.groups = next.groups.push(self, property.whole_answer());
            if let Some(closure) = self.constructor_closure(constructor, instance).await? {
                let marks = self.freeze(&self.world.binder_marks(closure));
                let mut values = FrozenArray::of(self, parameters);
                let mut context = self.asked.context;
                for index in parameters.len()..self.reader.binders(closure) {
                    let type_ = self.reader.binder_type(closure, values.read()).await?;
                    let mark = marks.get(index).copied().flatten();
                    let at = FieldAt {
                        group,
                        type_,
                        context,
                        mark,
                    };
                    next = match each {
                        Each::Built => next.ask(
                            self,
                            self.part(Property::Built, at.type_, at.context),
                            at.group,
                            None,
                        ),
                        Each::Field => self.field(next, at),
                        Each::BuiltField if built[at.group] => self.field(next, at),
                        Each::BuiltField => next,
                    };
                    values = values.push(self, self.store().variable(self.world.depth(context)));
                    context = self.world.bind(context, type_, None);
                }
            }
        }
        Ok(next)
    }

    /// What is in memory of a `type` is what can be built: `NoSize`
    /// reads each constructor that can be, none having no byte and two of
    /// a `type` that needs a tag having one; `Plain` reads the one, and
    /// fails at none or at more, as no list of bytes is a value of a type
    /// of no value and a tag is no free byte.
    #[waits]
    fn built<'a>(
        self,
        judgment: Judgment,
        fields: &'a [usize],
        answers: &'a [PartAnswer],
    ) -> Result<Next, Wrong> {
        let type_ = self.reader.weak_head(self.asked.type_).await?;
        let Node::Rigid {
            global,
            instance,
            arguments,
        } = self.store().node(type_)
        else {
            return Err(Wrong::Malformed);
        };
        let built = self.freeze_each(fields.iter().scan(0, |at, count| {
            let can_build = answers[*at..*at + count]
                .iter()
                .all(|answer| *answer == PartAnswer::Number(1));
            *at += count;
            Some(can_build)
        }));
        let can = built.iter().filter(|can_build| **can_build).count();
        let fails = match judgment {
            Judgment::NoSize if can == 0 => return Ok(Next::Answer(Judged::HOLDS.word())),
            Judgment::NoSize if can > 1 => self.needs_tag(global, instance).await?,
            Judgment::Plain => can != 1,
            _ => false,
        };
        if fails {
            return Ok(Next::Answer(Judged::FAILS.word()));
        }
        let mut next = self
            .each_field((global, instance, arguments), (Each::BuiltField, built))
            .await?;
        // A constructor that cannot be built adds nothing.
        for (group, can_build) in built.iter().enumerate() {
            if !can_build {
                next.groups =
                    next.groups
                        .set(self, group, PartAnswer::Number(Judged::HOLDS.word()));
            }
        }
        Ok(next.then(false, Ending::Nothing))
    }
}

/// A field of a constructor as the walk meets it: the constructor's
/// group, its type and the context it is read in, and its mark.
#[derive(Clone, Copy)]
struct FieldAt {
    group: usize,
    type_: Value,
    context: Context,
    mark: Option<Class>,
}

/// What `each_field` adds to the parts for a field: whether it can be
/// built, the field itself, or the field where its constructor can be
/// built.
#[derive(Clone, Copy)]
enum Each {
    Built,
    Field,
    BuiltField,
}

/// The parts a step asks, and what it knows of its groups already: a
/// value of the run's region, which each step that adds to it gives
/// back. A group is read and joined at its index after waits, so the
/// groups are a `FrozenList`, O(log32 n) a read or a write. Each part is
/// its question, its group and its mark, pushed together, O(1)
/// amortized.
#[derive(Clone, Copy)]
struct Parts<'w> {
    groups: FrozenList<'w, PartAnswer>,
    asks: FrozenArray<'w, (Asking, usize, Option<Class>)>,
}

impl<'w> Parts<'w> {
    fn new(walk: impl InRun<'w>, groups: &[PartAnswer]) -> Self {
        Parts {
            groups: groups
                .iter()
                .fold(FrozenList::new(), |list, group| list.push(walk, *group)),
            asks: FrozenArray::new(),
        }
    }

    fn ask(self, walk: impl InRun<'w>, asking: Asking, group: usize, mark: Option<Class>) -> Self {
        Parts {
            asks: self.asks.push(walk, (asking, group, mark)),
            ..self
        }
    }

    fn known(self, walk: impl InRun<'w>, property: Property, group: usize, answer: u64) -> Self {
        let whole = self
            .groups
            .get(group)
            .expect("a part's group is a group of its step");
        Parts {
            groups: self.groups.set(
                walk,
                group,
                PartAnswer::Number(property.join(whole.number(), answer)),
            ),
            ..self
        }
    }

    fn then(self, branches: bool, ending: Ending) -> Next {
        Next::Ask(
            self.asks.iter().map(|(asking, ..)| *asking).collect(),
            Then::Parts {
                groups: self.groups.iter().collect(),
                parts: self
                    .asks
                    .iter()
                    .map(|(_, group, mark)| (*group, *mark))
                    .collect(),
                branches,
                ending,
            },
        )
    }
}

/// The rule of a property asked as a number.
#[waits]
pub(crate) fn of_type<'w, 'b>(question: OfType, world: &'w World<'b>) -> Result<Answered, Refusal> {
    let answer = walked((question.0, question.1), world).await?;
    Ok(Answered(answer.number()))
}

/// The rule of what a type reaches (`depth.rs`).
#[waits]
pub(crate) fn reaches<'w, 'b>(question: Reaches, world: &'w World<'b>) -> Result<Reached, Refusal> {
    let answer = walked((question.0, question.1), world).await?;
    Ok(answer.reach())
}

/// The steps of the rule of a property: each question of a step asked in
/// turn and the answers handed back, until the walk answers. `former`
/// says it is asked of a `type` at its key.
#[waits]
fn walked<'w, 'b>(
    (asked_at, former): (Handle<PropertyAsked>, bool),
    world: &'w World<'b>,
) -> Result<PartAnswer, Refusal> {
    let asked = *world.properties.asked.get(asked_at);
    let within = if former { Some(asked_at) } else { asked.inside };
    // A step that reads an answer not given yet asks it and waits for it
    // in place (`waiting.rs`).
    let region = region().await;
    let walk = Walk {
        within,
        ..Walk::new(world, asked)
    }
    .in_run(region);
    let fault = move |wrong| world.block_fault(None, wrong);
    let mut next = walk.first(former).await.map_err(fault)?.kept(world);
    loop {
        match next {
            Kept::Answer(PartAnswer::Reach(reached)) => {
                let walk = Walk::new(world, asked).in_run(region);
                let reach = walk.reach_inside(reached).await;
                return reach.map(PartAnswer::Reach).map_err(fault);
            }
            Kept::Answer(answer) => return Ok(answer),
            Kept::Ask(asks, then) => {
                let mut answers = Array::new();
                for at in indices(0..asks.len()) {
                    let (asked, former) = match asks.read(world)[at] {
                        Asking::Type(asked) => (asked, false),
                        Asking::Former(asked) => (asked, true),
                    };
                    let answer = match asked.property {
                        Property::Depth => {
                            PartAnswer::Reach(ask(Reaches::new(world, asked, former)).await?)
                        }
                        _ => PartAnswer::Number(ask(OfType::new(world, asked, former)).await?.0),
                    };
                    answers = answers.with(answer, world);
                }
                next = walk
                    .then(then.read(world), answers.read(world))
                    .await
                    .map_err(fault)?
                    .kept(world);
            }
        }
    }
}

#[waits]
pub(crate) fn fits<'w, 'b>(question: Fits, world: &'w World<'b>) -> Result<(), Refusal> {
    let fitting = *world.properties.fitting.get(question.0);
    let at = world.asked(fitting.at);
    // Of a declaration of a `type` that lacks constructors, judged where
    // the block is whole, at its end.
    if world.judged_at(at.clock).is_none() {
        return Ok(());
    }
    let answer = ask(fitting.type_)
        .await
        .map_err(|refusal| world.placed(at, refusal))?
        .0;
    let class = TypeClass::of_word(answer);
    let (fits, wrong) = match fitting.fit {
        Fit::Mark(mark) => (class.takes(mark), Wrong::MarkDoesNotFit),
        Fit::Instance(mark) => (class.takes(mark), Wrong::NotOfSort),
        Fit::Unchanged(mark) => (!class.changed_by(mark), Wrong::MarkDoesNotFit),
        Fit::Sort(sort) => (class.belongs(sort), Wrong::NotOfSort),
        Fit::Alike(written, asked) => (class.alike(written, asked), Wrong::MarksDiffer),
        Fit::InProgram => (answer == 0, Wrong::ChosenInProgram),
    };
    match fits {
        true => Ok(()),
        false => Err(world.fault(at, wrong)),
    }
}
