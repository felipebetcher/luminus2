//! The properties of a type (`language/theory.md`, What a type is made
//! of): its class, the judgments read off it, whether a value of it can be
//! built (rule 5 of Rules), whether the `type`s being declared stand in
//! it only positively (`language/syntax.md`, Inductive types), and the
//! bounds of the masks it reaches (`language/proofs.md`, Depth), and
//! whether it has one value (`one_value.rs`).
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
//! The rule is a plain function from what it asked to what it asks next
//! (`Walk::start`, `Walk::then`): the coroutine asks each question of a
//! step and hands the answers back, until an answer is found.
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
pub(crate) mod judgments;
mod one_value;
pub(crate) mod positivity;
pub(crate) mod proofs;
pub(crate) mod stated;

use luminus_rules::{Feature, Question, Refusal, ValueId, ask, rule};
use luminus_structures::{Id, Interned};
use luminus_terms::{Class, Declaration, Judgment, Kind, Known, Polarity, Read, Table, Term};

use crate::World;
use crate::evaluate::{Budget, Reader, Work};
use crate::values::{
    Closure, Elimination, Environment, Global, Head, Instance, Node, Source, Spine, Value, Values,
};
use crate::waiting::ask_wanted;
use crate::world::{Asked, Clock, Context, Fault, Missing, Wrong};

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

impl Property {
    fn code(self) -> u8 {
        match self {
            Property::Class => 0,
            Property::Fields => 1,
            Property::Built => 2,
            Property::Positive => 3,
            Property::Depth => 4,
            Property::Code => 5,
            Property::Chooses => 6,
            Property::OneValue => 7,
            Property::Holds(Sought::Frame) => 8,
            Property::Holds(Sought::Opened) => 9,
            Property::Judgment(judgment) => 10 + judgments::code(judgment),
        }
    }

    fn of_code(code: u8) -> Property {
        match code {
            0 => Property::Class,
            1 => Property::Fields,
            2 => Property::Built,
            3 => Property::Positive,
            4 => Property::Depth,
            5 => Property::Code,
            6 => Property::Chooses,
            7 => Property::OneValue,
            8 => Property::Holds(Sought::Frame),
            9 => Property::Holds(Sought::Opened),
            code => Property::Judgment(judgments::of_code(code - 10)),
        }
    }

    /// The answer of a cycle, and of a `type` of no constructor.
    fn assumed(self) -> u64 {
        match self {
            Property::Class | Property::Fields => TypeClass::GHOST.word(),
            Property::Judgment(_) => Judged::HOLDS.word(),
            Property::Built | Property::Code => 0,
            Property::Positive => 1,
            Property::Depth => depth::NOTHING,
            Property::Chooses | Property::Holds(_) => 0,
            // A `type` met again inside its own fields has no value built
            // of them, and so not one.
            Property::OneValue => 0,
        }
    }

    /// The answer of a value of no part, which the parts of a
    /// constructor join to.
    fn whole(self) -> u64 {
        match self {
            Property::Built | Property::OneValue => 1,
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
            Property::Built | Property::Positive | Property::OneValue => whole & part,
            Property::Code => whole | part,
            Property::Chooses | Property::Holds(_) => whole | part,
            // The walk joins bounds in the world (`Walk::join`).
            Property::Depth => whole,
        }
    }

    /// What two constructors of a `type` give together, each the join of
    /// its fields; and what a round makes of what it assumed and what it
    /// found, which moves only one way. A round of `depth` keeps what it
    /// assumed (`depth.rs`).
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
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct PropertyAsked {
    pub(crate) property: Property,
    pub(crate) type_: Value,
    pub(crate) context: Context,
    pub(crate) clock: Clock,
    /// The facts in scope, for a judgment: the types of the hypotheses
    /// of a decided hole. A fact is named by its place in the list.
    pub(crate) facts: Values,
    /// The variables of the context that stand for a type of a known
    /// answer (`canonical.rs`).
    pub(crate) standing: Standing,
    /// The `type` at its key whose fields it is a part of, where it is
    /// one: so a part met again inside another `type`'s fields is
    /// another question, and a cycle is always met at a `type`.
    pub(crate) inside: Option<Id<PropertyAsked>>,
    /// The `match`es that wait whose branches it is a part of, by their
    /// terms: a branch that is the same `match` again does not count.
    pub(crate) matching: Matching,
}

/// The `match`es being read, each its term, its block and the
/// environment it was read under.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Matching(Option<Id<Box<[Opened]>>>);

/// A `match` being read: its block, its term, and the environment it was
/// read under.
type Opened = (Source, Term, Environment);

impl Matching {
    pub(crate) const NONE: Matching = Matching(None);
}

/// The variables that stand for a type of a known answer, each with it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Standing(Option<Id<Box<[Stand]>>>);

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

/// What a class is asked to fit: the mark of a binder, a marked sort a
/// type is given for, or two marks of one binder, written and asked,
/// which must hold a value of the type alike.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Fit {
    Mark(Class),
    Sort(Class),
    Alike(Option<Class>, Option<Class>),
}

/// That the class of a type fits, where a term asks it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Fitting {
    at: Id<Asked>,
    type_: OfType,
    fit: Fit,
}

/// The tables of the questions of properties.
pub(crate) struct Tables {
    asked: Interned<PropertyAsked>,
    standing: Interned<Box<[Stand]>>,
    fitting: Interned<Fitting>,
    matching: Interned<Box<[Opened]>>,
    proofs: Interned<proofs::ProofRead>,
    bounds: Interned<Box<[depth::Bound]>>,
}

impl Tables {
    pub(crate) fn new() -> Tables {
        Tables {
            asked: Interned::new(),
            standing: Interned::new(),
            fitting: Interned::new(),
            matching: Interned::new(),
            proofs: Interned::new(),
            bounds: Interned::new(),
        }
    }
}

/// A property of a type; or, where it says so, of a `type` at its
/// arguments asked at its key, which answers a cycle by its assumption.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct OfType(Id<PropertyAsked>, bool, u8);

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
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Fits(Id<Fitting>);

/// The answer of a property, as the property writes it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Answered(pub(crate) u64);

impl luminus_rules::Value for Answered {
    fn id(self) -> ValueId {
        ValueId(self.0)
    }
    fn of(id: ValueId) -> Answered {
        Answered(id.0)
    }
}

fn handle<T>(id: ValueId) -> Id<T> {
    Id::from_word(id.0 as u32).expect("a handle of a property asked")
}

impl luminus_rules::Value for OfType {
    fn id(self) -> ValueId {
        ValueId(u64::from(self.0.word()) | u64::from(self.1) << 32 | u64::from(self.2) << 33)
    }
    fn of(id: ValueId) -> OfType {
        OfType(handle(id), id.0 >> 32 & 1 == 1, (id.0 >> 33) as u8)
    }
}

impl luminus_rules::Value for Fits {
    fn id(self) -> ValueId {
        ValueId(u64::from(self.0.word()))
    }
    fn of(id: ValueId) -> Fits {
        Fits(handle(id))
    }
}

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

impl Question for Fits {
    type Answer = ();
    type Owner = Properties;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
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
            facts: Values::NONE,
            standing: Standing::NONE,
            inside: None,
            matching: Matching::NONE,
        })
    }

    pub(crate) fn property_asked(&self, asked: PropertyAsked) -> OfType {
        OfType::new(self, asked, false)
    }

    /// That the class of `type_`, read where `at` is, fits `fit`.
    pub(crate) fn fits_class(&self, at: Asked, type_: Value, context: Context, fit: Fit) -> Fits {
        let type_ = self.property(Property::Class, type_, context, self.whole_clock());
        Fits(self.properties.fitting.intern(Fitting {
            at: self.asked.intern(at),
            type_,
            fit,
        }))
    }

    /// The clock where the block is whole: a class is judged where every
    /// `type` has its constructors and every definition its body.
    pub(crate) fn whole_clock(&self) -> Clock {
        Clock {
            declared: self.block.members().count() as u32,
            position: u32::MAX,
        }
    }

    /// A refusal of a property, placed at the term that asked it where
    /// it names no term.
    pub(crate) fn placed(&self, at: Asked, refusal: Refusal) -> Refusal {
        match self.fault_of(refusal) {
            Some(Fault {
                term: None, wrong, ..
            }) => self.fault(at, wrong),
            _ => refusal,
        }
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

/// What the walk does next.
#[derive(Clone, Debug)]
enum Next {
    Answer(u64),
    Ask(Vec<Asking>, Then),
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
        groups: Vec<u64>,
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
        arguments: Values,
    },
    /// A `type` of the block in work declared and not yet whole at the
    /// clock: its declared type alone is known.
    Ahead {
        global: Global,
        instance: Instance,
        arguments: Values,
    },
    /// A declared former: an `external` that gives a sort.
    Declared {
        global: Global,
        instance: Instance,
        arguments: Values,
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
struct Walk<'w, 'b> {
    world: &'w World<'b>,
    asked: PropertyAsked,
    reader: Reader<'w, 'b>,
    /// The `type` at its key whose fields the parts asked are of.
    within: Option<Id<PropertyAsked>>,
}

impl<'w, 'b> Walk<'w, 'b> {
    fn new(world: &'w World<'b>, asked: PropertyAsked) -> Walk<'w, 'b> {
        Walk {
            world,
            asked,
            within: asked.inside,
            reader: Reader {
                world,
                clock: asked.clock,
                refinements: world.refinements(asked.context),
                context: asked.context,
                depth: world.depth(asked.context),
            },
        }
    }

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

    /// The step at the start of `OfType`.
    fn start(&self, work: &mut Work<'_>) -> Result<Next, Wrong> {
        let (type_, shape) = self.shape(work, self.asked.type_)?;
        if let Property::Judgment(judgment) = self.asked.property {
            if !matches!(shape, Shape::Standing(_))
                && let Some(fact) = self.fact_answering(work, judgment, type_)?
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
        self.by_shape(work, type_, shape)
    }

    /// The step of a type by its shape.
    fn by_shape(&self, work: &mut Work<'_>, type_: Value, shape: Shape) -> Result<Next, Wrong> {
        let property = self.asked.property;
        match shape {
            Shape::Standing(answer) => Ok(Next::Answer(match property {
                // A type that holds one of those being declared stands as
                // a part of the type it is given to: in a position the
                // walk reads, it is that type's occurrence.
                Property::Positive => 1,
                _ => answer,
            })),
            Shape::Tuple(closure) => self.fields(work, closure, Ending::Nothing),
            Shape::Former {
                global,
                instance,
                arguments,
            } => self.abstracted(work, global, instance, arguments, type_),
            Shape::Branches {
                level,
                scrutinee,
                closure,
            } => self.branches(work, (level, scrutinee), closure, type_),
            _ => match property {
                Property::Class | Property::Fields => self.class_leaf(work, type_, shape),
                Property::Judgment(judgment) => self.judgment_leaf(work, judgment, type_, shape),
                Property::Built => Ok(Next::Answer(1)),
                Property::Positive => self.positive_leaf(work, type_, shape),
                Property::Depth => self.depth_leaf(work, type_, shape),
                Property::Code => self.code_leaf(work, shape),
                Property::Chooses => self.chooses_leaf(work, shape),
                Property::OneValue => self.one_value_leaf(work, type_, shape),
                Property::Holds(sought) => self.holds_leaf(work, shape, sought),
            },
        }
    }

    /// A `type` at its arguments: one being declared stands where
    /// positivity reads it, and is not read.
    fn former_shape(&self, global: Global, instance: Instance, arguments: Values) -> Shape {
        if self.whole(global)
            && !(self.asked.property == Property::Positive && self.being_declared(global))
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
        }
    }

    /// The type at its weak head, and its shape.
    fn shape(&self, work: &mut Work<'_>, type_: Value) -> Result<(Value, Shape), Wrong> {
        let mut type_ = self.reader.weak_head(work, type_)?;
        let store = self.store();
        if let Node::Waits { head, spine } = store.node(type_)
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
            let scrutinee = store.value(Node::Waits { head, spine });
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
        let shape = match store.node(type_) {
            Node::Sort { .. } => Shape::Sort,
            Node::FunctionType { kind, closure } => Shape::Function { kind, closure },
            Node::TupleType(closure) => Shape::Tuple(closure),
            Node::Rigid {
                global,
                instance,
                arguments,
            } => match self.reader.declaration(global) {
                Some(Declaration::Former { .. }) => self.former_shape(global, instance, arguments),
                _ => return Err(Wrong::NotAType),
            },
            Node::Waits {
                head: Head::Global(global, instance),
                spine,
            } => {
                let arguments = match store.eliminations(spine)[..] {
                    [] => Some(Values::NONE),
                    [Elimination::Apply(arguments)] => Some(arguments),
                    _ => None,
                };
                let whole = self.world.source(global.source).declaration(global.member);
                match (self.reader.declaration(global), whole, arguments) {
                    (Some(Declaration::External { .. }), _, Some(arguments)) => Shape::Declared {
                        global,
                        instance,
                        arguments,
                    },
                    (
                        Some(Declaration::Declared { .. }),
                        Some(Declaration::Former { .. }),
                        Some(arguments),
                    ) => Shape::Ahead {
                        global,
                        instance,
                        arguments,
                    },
                    // A mention read before its `type` was declared, read
                    // where it is.
                    (Some(Declaration::Former { .. }), _, Some(arguments)) => {
                        type_ = store.value(Node::Rigid {
                            global,
                            instance,
                            arguments,
                        });
                        self.former_shape(global, instance, arguments)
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
    fn fields(&self, work: &mut Work<'_>, closure: Closure, ending: Ending) -> Result<Next, Wrong> {
        let property = self.asked.property;
        let mut next = Parts::new(vec![property.identity()]);
        let mut context = self.asked.context;
        let mut values = Vec::new();
        let binders = binders_of(self.world, closure);
        for index in 0..self.reader.binders(closure) {
            let mark = binders.get(index).and_then(|mark| *mark);
            let type_ = self.reader.binder_type(work, closure, &values)?;
            self.field(
                &mut next,
                FieldAt {
                    group: 0,
                    type_,
                    context,
                    mark,
                },
            );
            values.push(self.store().variable(self.world.depth(context)));
            context = self.world.bind(context, type_, None);
        }
        Ok(next.then(false, ending))
    }

    /// A field of a value, a part under its mark: a judgment of what is
    /// in memory reads a field held `ghost` or `tracked` as having no
    /// byte, and `NoMask` one held `ghost` as holding no token.
    fn field(&self, next: &mut Parts, at: FieldAt) {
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
            Some(answer) => next.known(property, group, answer.word()),
            None => next.ask(
                self.part(property.of_part(mark), type_, context),
                group,
                mark,
            ),
        }
    }

    /// A `type` at its arguments: the answer of each argument that is a
    /// type is asked first, and the `type` is asked at its key with it.
    fn abstracted(
        &self,
        work: &mut Work<'_>,
        global: Global,
        instance: Instance,
        arguments: Values,
        type_: Value,
    ) -> Result<Next, Wrong> {
        let property = self.asked.property;
        let arguments_list = self.store().list(arguments).to_vec();
        let sorts = self.sort_binders(work, global, instance, &arguments_list)?;
        let mut asks = Vec::new();
        let mut types = Vec::new();
        for (position, argument) in arguments_list.iter().enumerate() {
            let of_a_sort = sorts.get(position).copied().unwrap_or(false);
            if property == Property::Positive {
                let holds = self.mentions_declared(work, *argument)?;
                match (of_a_sort, holds) {
                    // An index or a value is compared and never held.
                    (false, true) => return Ok(Next::Answer(0)),
                    (false, false) => {}
                    (true, false) => types.push((position, Some(0))),
                    (true, true) => {
                        types.push((position, None));
                        asks.push(self.part(property, *argument, self.asked.context));
                    }
                }
                continue;
            }
            // A bound a type reaches is a value of it, which no answer
            // stands for: the type stays in the key.
            if of_a_sort && property != Property::Depth {
                types.push((position, None));
                let asked = match property {
                    Property::Fields => Property::Class,
                    property => property,
                };
                asks.push(self.part(asked, *argument, self.asked.context));
            }
        }
        Ok(Next::Ask(asks, Then::Former { node: type_, types }))
    }

    /// Whether each binder of the declared type of a member, at the
    /// arguments, is a sort.
    fn sort_binders(
        &self,
        work: &mut Work<'_>,
        global: Global,
        instance: Instance,
        arguments: &[Value],
    ) -> Result<Vec<bool>, Wrong> {
        let declared = self.declared_type(work, global, instance)?;
        let Node::FunctionType { closure, .. } =
            self.store().node(self.reader.weak_head(work, declared)?)
        else {
            return Ok(Vec::new());
        };
        let count = self.reader.binders(closure).min(arguments.len());
        let mut sorts = Vec::with_capacity(count);
        for position in 0..count {
            let binder = self
                .reader
                .binder_type(work, closure, &arguments[..position])?;
            let binder = self.reader.weak_head(work, binder)?;
            sorts.push(matches!(self.store().node(binder), Node::Sort { .. }));
        }
        Ok(sorts)
    }

    /// The declared type of a member, read under `instance`.
    fn declared_type(
        &self,
        work: &mut Work<'_>,
        global: Global,
        instance: Instance,
    ) -> Result<Value, Wrong> {
        self.reader.declared_type(work, global, instance)
    }

    /// The class the sort that ends the declared type of a member writes,
    /// at its arguments. None where it writes none.
    fn stated_class(
        &self,
        work: &mut Work<'_>,
        global: Global,
        instance: Instance,
        arguments: Values,
    ) -> Result<Option<Class>, Wrong> {
        let mut sort = self.declared_type(work, global, instance)?;
        let arguments = self.store().list(arguments).to_vec();
        // Applied to all it takes, of none where it takes none.
        if let Node::FunctionType { closure, .. } =
            self.store().node(self.reader.weak_head(work, sort)?)
        {
            sort = self.reader.result(work, closure, &arguments)?;
        } else if !arguments.is_empty() {
            return Err(Wrong::Malformed);
        }
        match self.store().node(self.reader.weak_head(work, sort)?) {
            Node::Sort { class, .. } => Ok(class),
            _ => Err(Wrong::NotAType),
        }
    }

    /// The branches of a `match` that waits, over new variables for the
    /// fields of each constructor of the type of its scrutinee: on the
    /// variable at `level`, the type read again with the variable solved
    /// as the constructor; on anything else, the branch.
    fn branches(
        &self,
        work: &mut Work<'_>,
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
            return self.again(work, closure, *environment, type_);
        }
        let mut matching = open.to_vec();
        matching.push((closure.source, closure.term, closure.environment));
        let matching = Matching(Some(self.world.properties.matching.intern(matching.into())));
        let Some(scrutinee_type) = self.type_of_waiting(work, scrutinee, self.asked.context)?
        else {
            return self.waiting_leaf(work, type_);
        };
        let scrutinee_type = self.reader.weak_head(work, scrutinee_type)?;
        // A closed scrutinee that waits on an answer not given yet is a
        // value once it is, which takes one branch (`waiting.rs`).
        let waited = work.waited();
        self.reader.weak_head(work, scrutinee)?;
        if work.waited() != waited && self.closed(work, scrutinee)? {
            return Err(Wrong::Missing(Missing::Asked));
        }
        // No value being declared chooses the branch: no type being
        // declared stands in the scrutinee or its type.
        if property == Property::Positive
            && (self.mentions_declared(work, scrutinee)?
                || self.mentions_declared(work, scrutinee_type)?)
        {
            return Ok(Next::Answer(0));
        }
        let Node::Rigid {
            global,
            instance,
            arguments,
        } = self.store().node(scrutinee_type)
        else {
            return self.waiting_leaf(work, type_);
        };
        let Some(Declaration::Former { parameters, .. }) = self.reader.declaration(global) else {
            return self.waiting_leaf(work, type_);
        };
        let arguments = self.store().list(arguments).to_vec();
        let parameters = &arguments[..(parameters as usize).min(arguments.len())];
        let constructors = self.constructors(global);
        let mut next = Parts::new(vec![property.identity(); constructors.len()]);
        for (number, constructor) in constructors.into_iter().enumerate() {
            let (value, context) =
                self.constructed(work, constructor, instance, parameters, self.asked.context)?;
            let (branch, context) = match level {
                Some(level) => {
                    let refinements =
                        self.store()
                            .refine(self.world.refinements(context), level, value);
                    (type_, self.world.refine(context, refinements))
                }
                None => (
                    self.reader
                        .eliminate(work, value, &[Elimination::Match(closure)])?,
                    context,
                ),
            };
            next.ask(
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
            return Ok(Next::Answer(property.assumed()));
        }
        let ending = match property {
            Property::Class | Property::Fields => {
                match self.waiting_sort(work, type_, self.asked.context)? {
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
    fn again(
        &self,
        work: &mut Work<'_>,
        closure: Closure,
        environment: Environment,
        type_: Value,
    ) -> Result<Next, Wrong> {
        match self.asked.property {
            Property::Positive => {}
            Property::Depth => return self.waiting_leaf(work, type_),
            // The same `match` at another value waits on that value, and
            // what waits is never shown to have no value (rule 5 of
            // Rules): `10 < natural(f)` can be built.
            Property::Built => return Ok(Next::Answer(1)),
            _ => return Ok(Next::Answer(NOT_COUNTED)),
        }
        let store = self.store();
        let range = self.world.source(closure.source).free_range(closure.term);
        for index in 0..range {
            let inner = store.lookup(closure.environment, index);
            let outer = store.lookup(environment, index);
            if let Some(inner) = inner
                && inner != outer.unwrap_or(inner)
                && self.mentions_declared(work, inner)?
            {
                return Ok(Next::Answer(0));
            }
        }
        Ok(Next::Answer(1))
    }

    /// Whether every constructor of a `type` is declared at the clock.
    fn whole(&self, former: Global) -> bool {
        self.constructors(former)
            .into_iter()
            .all(|constructor| self.reader.declaration(constructor).is_some())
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
    fn constructor_closure(
        &self,
        work: &mut Work<'_>,
        constructor: Global,
        instance: Instance,
    ) -> Result<Option<Closure>, Wrong> {
        let declared = self.declared_type(work, constructor, instance)?;
        Ok(match self.store().node(declared) {
            Node::FunctionType { closure, .. } => Some(closure),
            _ => None,
        })
    }

    /// A constructor at `parameters` over new variables for its fields,
    /// bound in `context`: the value, and the context.
    fn constructed(
        &self,
        work: &mut Work<'_>,
        constructor: Global,
        instance: Instance,
        parameters: &[Value],
        context: Context,
    ) -> Result<(Value, Context), Wrong> {
        let mut arguments = parameters.to_vec();
        let mut context = context;
        if let Some(closure) = self.constructor_closure(work, constructor, instance)? {
            for _ in parameters.len()..self.reader.binders(closure) {
                let type_ = self.reader.binder_type(work, closure, &arguments)?;
                arguments.push(self.store().variable(self.world.depth(context)));
                context = self.world.bind(context, type_, None);
            }
        }
        Ok((
            self.reader.constructed(constructor, instance, &arguments),
            context,
        ))
    }

    /// The type of a value that waits, read in `context`, where it is
    /// known.
    fn type_of_waiting(
        &self,
        work: &mut Work<'_>,
        value: Value,
        context: Context,
    ) -> Result<Option<Value>, Wrong> {
        Reader {
            context,
            depth: self.world.depth(context),
            refinements: self.world.refinements(context),
            ..self.reader
        }
        .type_of(work, value)
    }

    /// The class of the sort a value that waits, read in `context`,
    /// belongs to; none where its type is not found. `Err(NotAType)` where its type is no sort.
    fn waiting_sort(
        &self,
        work: &mut Work<'_>,
        value: Value,
        context: Context,
    ) -> Result<Option<Option<Class>>, Wrong> {
        let Some(type_) = self.type_of_waiting(work, value, context)? else {
            return Ok(None);
        };
        match self.store().node(self.reader.weak_head(work, type_)?) {
            Node::Sort { class, .. } => Ok(Some(class)),
            _ => Err(Wrong::NotAType),
        }
    }

    /// A value that waits, where the walk reads it by what it waits on.
    fn waiting_leaf(&self, work: &mut Work<'_>, type_: Value) -> Result<Next, Wrong> {
        self.by_shape_leaf(work, type_, Shape::Waiting)
    }

    fn by_shape_leaf(
        &self,
        work: &mut Work<'_>,
        type_: Value,
        shape: Shape,
    ) -> Result<Next, Wrong> {
        match self.asked.property {
            Property::Class | Property::Fields => self.class_leaf(work, type_, shape),
            Property::Judgment(judgment) => self.judgment_leaf(work, judgment, type_, shape),
            Property::Built => Ok(Next::Answer(1)),
            Property::Positive => self.positive_leaf(work, type_, shape),
            Property::Depth => self.depth_leaf(work, type_, shape),
            Property::Code => self.code_leaf(work, shape),
            Property::Chooses => self.chooses_leaf(work, shape),
            Property::OneValue => self.one_value_leaf(work, type_, shape),
            Property::Holds(sought) => self.holds_leaf(work, shape, sought),
        }
    }

    /// Whether a type the walk reads without its parts holds a code
    /// address: a function type that runs does; a declared former holds
    /// what the arguments it contains hold; anything else holds none.
    fn code_leaf(&self, work: &mut Work<'_>, shape: Shape) -> Result<Next, Wrong> {
        match shape {
            Shape::Function { kind, .. } => Ok(Next::Answer(u64::from(kind == Kind::Runs))),
            Shape::Declared {
                global,
                instance,
                arguments,
            } => self.contained(work, global, instance, arguments),
            _ => Ok(Next::Answer(0)),
        }
    }

    /// Whether a type the walk reads without its parts holds a value of
    /// the known former `sought`: that former does; another declared
    /// former holds what the arguments it contains hold; anything else
    /// holds none.
    fn holds_leaf(&self, work: &mut Work<'_>, shape: Shape, sought: Sought) -> Result<Next, Wrong> {
        match shape {
            Shape::Declared { global, .. } if self.reader.known(global) == Some(sought.known()) => {
                Ok(Next::Answer(1))
            }
            Shape::Declared {
                global,
                instance,
                arguments,
            } => self.contained(work, global, instance, arguments),
            _ => Ok(Next::Answer(0)),
        }
    }

    /// The arguments of a declared former, each with the polarity its
    /// declaration states of its binder: `Mixed` where it states none or
    /// the binder is no sort.
    fn polarities(
        &self,
        work: &mut Work<'_>,
        global: Global,
        instance: Instance,
        arguments: Values,
    ) -> Result<Vec<(Value, Polarity)>, Wrong> {
        let Some(Declaration::External { polarities, .. }) = self.reader.declaration(global) else {
            return Err(Wrong::Malformed);
        };
        let arguments = self.store().list(arguments).to_vec();
        let sorts = self.sort_binders(work, global, instance, &arguments)?;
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
    fn contained(
        &self,
        work: &mut Work<'_>,
        global: Global,
        instance: Instance,
        arguments: Values,
    ) -> Result<Next, Wrong> {
        let property = self.asked.property;
        let mut next = Parts::new(vec![property.whole()]);
        for (argument, polarity) in self.polarities(work, global, instance, arguments)? {
            if polarity == Polarity::Contained {
                next.ask(self.part(property, argument, self.asked.context), 0, None);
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
    fn join(&self, whole: u64, part: u64) -> u64 {
        match self.asked.property {
            Property::Depth => self.world.reach_join(whole, part),
            property => property.join(whole, part),
        }
    }

    /// The step after the questions of a step are answered.
    fn then(&self, work: &mut Work<'_>, then: Then, answers: &[u64]) -> Result<Next, Wrong> {
        let property = self.asked.property;
        match then {
            Then::Same => Ok(Next::Answer(answers[0])),
            Then::Renamed(renaming) => self
                .reach_back(work, answers[0], &renaming)
                .map(Next::Answer),
            Then::Parts {
                mut groups,
                parts,
                branches,
                ending,
            } => {
                // A part that is a `match` met again does not count, and
                // neither does a branch that is nothing else.
                let mut counted = vec![false; groups.len()];
                for ((group, mark), answer) in parts.iter().zip(answers) {
                    if *answer == NOT_COUNTED {
                        continue;
                    }
                    counted[*group] = true;
                    groups[*group] = self.join(groups[*group], property.marked(*answer, *mark));
                }
                let mut whole = None;
                for (group, counted) in groups.into_iter().zip(counted) {
                    if branches && !counted {
                        continue;
                    }
                    whole = Some(match whole {
                        None => group,
                        Some(whole) if property == Property::Depth => {
                            self.world.reach_join(whole, group)
                        }
                        Some(whole) if branches => property.across(whole, group),
                        Some(whole) => property.either(whole, group),
                    });
                }
                match whole {
                    Some(whole) => self.ended(work, whole, ending).map(Next::Answer),
                    // A `match` none of whose branches counts does not
                    // count either.
                    None if branches => Ok(Next::Answer(NOT_COUNTED)),
                    None => Ok(Next::Answer(property.assumed())),
                }
            }
            Then::ByClass(judgment) => {
                let class = TypeClass::of_word(answers[0]);
                if class.in_program == class::Answer::No {
                    // What is not in the program has no byte, and no list
                    // of bytes is a value of it.
                    return Ok(Next::Answer(if judgment == Judgment::NoSize {
                        Judged::HOLDS.word()
                    } else {
                        Judged::FAILS.word()
                    }));
                }
                let (type_, shape) = self.shape(work, self.asked.type_)?;
                self.by_shape(work, type_, shape)
            }
            Then::Former { node, types } => self.former_key(work, node, &types, answers),
            Then::Function(kind) => Ok(Next::Answer(
                TypeClass {
                    proposition: answers[0] != NOT_COUNTED
                        && TypeClass::of_word(answers[0]).proposition,
                    ..class::kind_class(kind)
                }
                .word(),
            )),
            Then::Built { judgment, fields } => self.built(work, judgment, &fields, answers),
            Then::Premises { start } => {
                Ok(Next::Answer(answers.iter().fold(start, |whole, answer| {
                    property.join(whole, *answer)
                })))
            }
        }
    }

    /// The answer of a whole, ended as it says.
    fn ended(&self, work: &mut Work<'_>, whole: u64, ending: Ending) -> Result<u64, Wrong> {
        match ending {
            Ending::Nothing => Ok(whole),
            Ending::Tagged(former, instance) => {
                let mut class = TypeClass::of_word(whole);
                if class.used_once != class::Answer::No
                    && class.in_program < class.used_once
                    && self.needs_tag(work, former, instance)?
                {
                    class.in_program = class.used_once;
                }
                Ok(class.word())
            }
            Ending::Sorted(sort) => Ok(TypeClass::of_word(whole).sorted(sort).word()),
        }
    }

    /// The step at the start of `OfFormer`: the fields of each
    /// constructor of the `type` at its key, unless the property answers
    /// by what the `type` states.
    fn former_start(&self, work: &mut Work<'_>) -> Result<Next, Wrong> {
        let property = self.asked.property;
        let Node::Rigid {
            global,
            instance,
            arguments,
        } = self.store().node(self.asked.type_)
        else {
            return Err(Wrong::Malformed);
        };
        let stated = self.stated_class(work, global, instance, arguments)?;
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
                let mut built = Parts::new(Vec::new());
                let fields = self.each_field(
                    work,
                    global,
                    instance,
                    arguments,
                    &mut |walk, next, at| {
                        next.ask(
                            walk.part(Property::Built, at.type_, at.context),
                            at.group,
                            None,
                        );
                    },
                    &mut built,
                )?;
                return Ok(Next::Ask(built.asks, Then::Built { judgment, fields }));
            }
            Property::Judgment(Judgment::Splits) => {}
            Property::Judgment(_) if stated == Some(Class::Proposition) => {
                return Ok(Next::Answer(Judged::HOLDS.word()));
            }
            // A proposition reaches nothing (rule 4 of Rules).
            Property::Depth if stated == Some(Class::Proposition) => {
                return Ok(Next::Answer(depth::NOTHING));
            }
            Property::OneValue => {
                if let Some(answer) = self.one_value_of_former(global, stated) {
                    return Ok(Next::Answer(answer));
                }
            }
            _ => {}
        }
        let mut next = Parts::new(Vec::new());
        self.each_field(
            work,
            global,
            instance,
            arguments,
            &mut |walk, next, at| walk.field(next, at),
            &mut next,
        )?;
        let ending = match property {
            Property::Class | Property::Fields => Ending::Tagged(global, instance),
            _ => Ending::Nothing,
        };
        Ok(next.then(false, ending))
    }

    /// Each field of each constructor of a `type` at its arguments, each
    /// under new variables for those before it, the constructor its group.
    /// The answer is how many fields each constructor has.
    fn each_field(
        &self,
        work: &mut Work<'_>,
        former: Global,
        instance: Instance,
        arguments: Values,
        each: &mut dyn FnMut(&Self, &mut Parts, FieldAt),
        next: &mut Parts,
    ) -> Result<Vec<usize>, Wrong> {
        let property = self.asked.property;
        let Some(Declaration::Former { parameters, .. }) = self.reader.declaration(former) else {
            return Err(Wrong::Malformed);
        };
        let arguments = self.store().list(arguments).to_vec();
        let parameters = &arguments[..(parameters as usize).min(arguments.len())];
        let mut counts = Vec::new();
        for constructor in self.constructors(former) {
            let group = next.groups.len();
            next.groups.push(property.whole());
            let mut count = 0;
            if let Some(closure) = self.constructor_closure(work, constructor, instance)? {
                let marks = binders_of(self.world, closure);
                let mut values = parameters.to_vec();
                let mut context = self.asked.context;
                for index in parameters.len()..self.reader.binders(closure) {
                    let type_ = self.reader.binder_type(work, closure, &values)?;
                    let mark = marks.get(index).and_then(|mark| *mark);
                    each(
                        self,
                        next,
                        FieldAt {
                            group,
                            type_,
                            context,
                            mark,
                        },
                    );
                    values.push(self.store().variable(self.world.depth(context)));
                    context = self.world.bind(context, type_, None);
                    count += 1;
                }
            }
            counts.push(count);
        }
        Ok(counts)
    }

    /// What is in memory of a `type` is what can be built: `NoSize`
    /// reads each constructor that can be, none having no byte and two of
    /// a `type` that needs a tag having one; `Plain` reads the one, and
    /// fails at none or at more, as no list of bytes is a value of a type
    /// of no value and a tag is no free byte.
    fn built(
        &self,
        work: &mut Work<'_>,
        judgment: Judgment,
        fields: &[usize],
        answers: &[u64],
    ) -> Result<Next, Wrong> {
        let Node::Rigid {
            global,
            instance,
            arguments,
        } = self.store().node(self.asked.type_)
        else {
            return Err(Wrong::Malformed);
        };
        let mut at = 0;
        let mut built = Vec::with_capacity(fields.len());
        for count in fields {
            built.push(answers[at..at + count].iter().all(|answer| *answer == 1));
            at += count;
        }
        let can = built.iter().filter(|built| **built).count();
        let fails = Ok(Next::Answer(Judged::FAILS.word()));
        match judgment {
            Judgment::NoSize if can == 0 => return Ok(Next::Answer(Judged::HOLDS.word())),
            Judgment::NoSize if can > 1 && self.needs_tag(work, global, instance)? => return fails,
            Judgment::Plain if can != 1 => return fails,
            _ => {}
        }
        let mut next = Parts::new(Vec::new());
        self.each_field(
            work,
            global,
            instance,
            arguments,
            &mut |walk, next, at| {
                if built[at.group] {
                    walk.field(next, at);
                }
            },
            &mut next,
        )?;
        // A constructor that cannot be built adds nothing.
        let groups = next
            .groups
            .iter()
            .zip(&built)
            .map(|(group, built)| if *built { *group } else { Judged::HOLDS.word() })
            .collect();
        next.groups = groups;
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

/// The parts a step asks, and what it knows of its groups already.
struct Parts {
    groups: Vec<u64>,
    asks: Vec<Asking>,
    parts: Vec<(usize, Option<Class>)>,
}

impl Parts {
    fn new(groups: Vec<u64>) -> Parts {
        Parts {
            groups,
            asks: Vec::new(),
            parts: Vec::new(),
        }
    }

    fn ask(&mut self, asking: Asking, group: usize, mark: Option<Class>) {
        self.asks.push(asking);
        self.parts.push((group, mark));
    }

    fn known(&mut self, property: Property, group: usize, answer: u64) {
        self.groups[group] = property.join(self.groups[group], answer);
    }

    fn then(self, branches: bool, ending: Ending) -> Next {
        Next::Ask(
            self.asks,
            Then::Parts {
                groups: self.groups,
                parts: self.parts,
                branches,
                ending,
            },
        )
    }
}

/// The mark of each binder of the form of a closure.
pub(crate) fn binders_of(world: &World<'_>, closure: Closure) -> Vec<Option<Class>> {
    match world.source(closure.source).form(closure.term) {
        luminus_terms::Form::FunctionType { binders, .. }
        | luminus_terms::Form::Function { binders, .. }
        | luminus_terms::Form::TupleType { binders } => (0..binders.len())
            .map(|index| binders.get(index).mark)
            .collect(),
        _ => Vec::new(),
    }
}

/// The steps of the rule of a property: each question of a step asked in
/// turn and the answers handed back, until the walk answers.
#[rule]
pub(crate) fn of_type<'b>(question: OfType, world: &World<'b>) -> Result<Answered, Refusal> {
    let asked = *world.properties.asked.get(question.0);
    let mut budget = Budget::new();
    let within = if question.1 {
        Some(question.0)
    } else {
        asked.inside
    };
    // A step that read an answer not given yet asks it and is taken
    // again (`waiting.rs`): what it found may have opened further.
    let mut next = loop {
        let (started, wanted) = {
            let walk = Walk {
                within,
                ..Walk::new(world, asked)
            };
            let mut work = budget.work();
            let started = if question.1 {
                walk.former_start(&mut work)
            } else {
                walk.start(&mut work)
            };
            (started, work.wanted().to_vec())
        };
        match started {
            started if !wanted.is_empty() && !matches!(started, Err(Wrong::Bound)) => {
                let _ = started;
                ask_wanted(None, wanted, world).await?;
            }
            started => break started.map_err(|wrong| world.block_fault(None, wrong))?,
        }
    };
    loop {
        match next {
            Next::Answer(answer) if asked.property == Property::Depth => {
                let walk = Walk::new(world, asked);
                return walk
                    .reach_inside(&mut budget.work(), answer)
                    .map(Answered)
                    .map_err(|wrong| world.block_fault(None, wrong));
            }
            Next::Answer(answer) => return Ok(Answered(answer)),
            Next::Ask(asks, then) => {
                let mut answers = Vec::with_capacity(asks.len());
                for asking in asks {
                    let (asked, former) = match asking {
                        Asking::Type(asked) => (asked, false),
                        Asking::Former(asked) => (asked, true),
                    };
                    let answer = ask(OfType::new(world, asked, former)).await?;
                    answers.push(answer.0);
                }
                next = loop {
                    let (stepped, wanted) = {
                        let mut work = budget.work();
                        let stepped = Walk {
                            within,
                            ..Walk::new(world, asked)
                        }
                        .then(&mut work, then.clone(), &answers);
                        (stepped, work.wanted().to_vec())
                    };
                    match stepped {
                        stepped if !wanted.is_empty() && !matches!(stepped, Err(Wrong::Bound)) => {
                            let _ = stepped;
                            ask_wanted(None, wanted, world).await?;
                        }
                        stepped => {
                            break stepped.map_err(|wrong| world.block_fault(None, wrong))?;
                        }
                    }
                };
            }
        }
    }
}

/// The class of `type_`, read in `context`, where the question `asked`
/// needs it.
#[rule]
pub(crate) fn class_of<'b>(
    asked: Asked,
    (type_, context): (Value, Context),
    world: &World<'b>,
) -> Result<TypeClass, Refusal> {
    let class = ask(world.property(Property::Class, type_, context, world.whole_clock()))
        .await
        .map_err(|refusal| world.placed(asked, refusal))?;
    Ok(TypeClass::of_word(class.0))
}

#[rule]
pub(crate) fn fits<'b>(question: Fits, world: &World<'b>) -> Result<(), Refusal> {
    let fitting = *world.properties.fitting.get(question.0);
    let at = world.asked(fitting.at);
    let class = ask(fitting.type_)
        .await
        .map_err(|refusal| world.placed(at, refusal))?;
    let class = TypeClass::of_word(class.0);
    let fits = match fitting.fit {
        Fit::Mark(mark) => class.takes(mark),
        Fit::Sort(sort) => class.belongs(sort),
        Fit::Alike(written, asked) => class.alike(written, asked),
    };
    if fits {
        Ok(())
    } else {
        Err(world.fault(
            at,
            match fitting.fit {
                Fit::Mark(_) => Wrong::MarkDoesNotFit,
                Fit::Sort(_) => Wrong::NotOfSort,
                Fit::Alike(..) => Wrong::MarksDiffer,
            },
        ))
    }
}
