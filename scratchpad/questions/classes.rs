//! Classes and the count of uses as the language has them
//! (`language/theory.md`, Classes, Where marks are written, The class).
//!
//! **The class of a type** answers two questions, each yes, no or not
//! known: is a value of it in the program, and is it used once. It comes
//! from the type (`ClassOf`), never from a binder. A binder **holds** its
//! value by its mark and the class of its type; a type whose class is not
//! known counts as used once in the body that is generic in it, and each
//! call reads the class of the type it gives. What a function is at run
//! time comes from its binders and its result (`KindOf`).
//!
//! The marks are pieces of this file: a mark on a binder (`Held`), on a
//! sort (`Classed`), and a function type that states its kind (`Stated`).
//! The comparisons, fits and joins of typing see through them by rules of
//! this file.
//!
//! **The count** is a question of its own (`Count`), asked of a block
//! once typing has admitted it: the uses once of a term where it stands,
//! a position that the parent gives each part. A use counts nowhere where
//! it is erased, once where it runs or is tracked, and as a copy where it
//! flows into a binder held `free`; an erased part is not walked. It reads
//! the type of a callee from what typing remembered.
//!
//! Time: the count is O(the parts not erased), each type found by a
//! lookup. The class of a type is O(the calls at its head), once for each
//! type and scope.

use std::rc::Rc;

use crate::elaborator::Elaborates;
use crate::elaborator::{Elaborate, Elaborated};
use crate::engine::{
    App, Asked, Beneath, Context, Free, Got, Has, Language, Numbered, Parts, Phase, Question, Rules, Scope, Shaped, Stop, Term, Value,
    Variable, Waiting, Written, Wrote, fresh, make, no_rule, write,
};
use crate::program::{Program, apply, digits, lambda, named, sort};

/// The first number of the kinds of this file.
const KINDS: u16 = crate::engine::FIRST_KIND + 3 * 48;
use crate::typing::{
    Bare, BlockOf, Call, Choose, Defined, Equal, Fits, Flag, Function, FunctionType, IsSort, Match, Natural, Read, Successor, Type, Types,
    Within, bare, compare, sort_of,
};

/// A mark on a binder or on `Type`, and the class a declared type states.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Class {
    Free,
    Linear,
    Tracked,
    Ghost,
}

/// An answer about a type that may depend on what its variables stand
/// for.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Answer {
    No,
    Maybe,
    Yes,
}

/// The class of a type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TypeClass {
    pub in_program: Answer,
    pub used_once: Answer,
}

impl TypeClass {
    pub const FREE: TypeClass = TypeClass { in_program: Answer::Yes, used_once: Answer::No };
    pub const LINEAR: TypeClass = TypeClass { in_program: Answer::Yes, used_once: Answer::Yes };
    pub const TRACKED: TypeClass = TypeClass { in_program: Answer::No, used_once: Answer::Yes };
    pub const GHOST: TypeClass = TypeClass { in_program: Answer::No, used_once: Answer::No };
    pub const UNKNOWN: TypeClass = TypeClass { in_program: Answer::Maybe, used_once: Answer::Maybe };

    /// The class a declared type states.
    pub fn stated(class: Class) -> TypeClass {
        match class {
            Class::Free => Self::FREE,
            Class::Linear => Self::LINEAR,
            Class::Tracked => Self::TRACKED,
            Class::Ghost => Self::GHOST,
        }
    }

    /// The class of a variable whose type is a sort with this mark: what
    /// the sort selects, and no more.
    pub fn selected(mark: Option<Class>) -> TypeClass {
        match mark {
            None => Self::UNKNOWN,
            Some(Class::Linear) => TypeClass { in_program: Answer::Yes, used_once: Answer::Maybe },
            Some(Class::Tracked) => TypeClass { in_program: Answer::No, used_once: Answer::Maybe },
            Some(class) => Self::stated(class),
        }
    }

    /// Whether the class is one the sort with this mark holds.
    pub fn belongs(self, mark: Option<Class>) -> bool {
        match mark {
            None => true,
            Some(Class::Free) => self == Self::FREE,
            Some(Class::Ghost) => self == Self::GHOST,
            Some(Class::Linear) => self.in_program == Answer::Yes,
            Some(Class::Tracked) => self.in_program == Answer::No,
        }
    }

    /// What a binder of a mark adds to the class of its type.
    pub fn marked(self, mark: Option<Class>) -> TypeClass {
        match mark {
            Some(Class::Ghost) => Self::GHOST,
            Some(Class::Tracked) => TypeClass { in_program: Answer::No, used_once: self.used_once },
            Some(Class::Linear) => TypeClass { in_program: self.in_program, used_once: Answer::Yes },
            _ => self,
        }
    }

    /// Whether the type is known to be used once.
    pub fn known_used_once(self) -> bool {
        self.used_once == Answer::Yes || self == TypeClass { in_program: Answer::No, used_once: Answer::Maybe }
    }
}

/// How a binder holds its value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Holding {
    Free,
    Linear,
    Tracked,
    Ghost,
}

impl Holding {
    /// How a binder of a mark holds a value of a class. What is not known
    /// counts as yes: a generic body counts its type as used once.
    pub fn of(mark: Option<Class>, class: TypeClass) -> Holding {
        match mark {
            Some(Class::Ghost) => Holding::Ghost,
            Some(Class::Tracked) if class.used_once != Answer::No => Holding::Tracked,
            Some(Class::Tracked) => Holding::Ghost,
            Some(Class::Linear) => Holding::Linear,
            Some(Class::Free) => Holding::Free,
            None => match (class.in_program != Answer::No, class.used_once != Answer::No) {
                (true, true) => Holding::Linear,
                (true, false) => Holding::Free,
                (false, true) => Holding::Tracked,
                (false, false) => Holding::Ghost,
            },
        }
    }

    fn once(self) -> bool {
        matches!(self, Holding::Linear | Holding::Tracked)
    }
}

/// What a function is at runtime.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Kind {
    /// It is code.
    Runs,
    /// It is a lemma, a family or a function of specification: nothing of
    /// it is in the program, and nothing in its body is counted. Its
    /// binders and its result make it so.
    Erased,
    /// It is erased because it is written `ghost function`.
    Ghost,
}

impl Kind {
    pub fn erased(self) -> bool {
        self != Kind::Runs
    }
}

/// Why the count refuses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fault {
    UsedTwice,
    NeverUsed,
    BranchesDisagree,
    /// A value used once flows into a binder held `free`.
    Copied,
    /// An erased value is used where a value must exist.
    ErasedUsed,
    /// A token is given where a value must exist in the program.
    TokenWhereValueRuns,
    /// A `match` that runs looks at a value that is not in the program,
    /// whose type has several constructors.
    NothingToLookAt,
}

impl Fault {
    pub fn says(self) -> &'static str {
        match self {
            Fault::UsedTwice => "a value used once is used again",
            Fault::NeverUsed => "a value used once is not used",
            Fault::BranchesDisagree => "a value used once is used by a branch and not by another",
            Fault::Copied => "a value used once flows into a binder held free",
            Fault::ErasedUsed => "an erased value is used where a value must exist",
            Fault::TokenWhereValueRuns => "a token is given where a value must exist in the program",
            Fault::NothingToLookAt => "a match that runs looks at a value that is not in the program",
        }
    }
}

// ---------------------------------------------------------------- the marks

/// A type with the mark of the binder that holds a value of it.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Held<P: Phase> {
    pub mark: Class,
    pub type_: P,
}

/// A sort that holds the types of one class.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Classed<P: Phase> {
    pub class: Class,
    pub sort: P,
}

/// A function type that states what the function is at run time.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Stated<P: Phase> {
    pub kind: Kind,
    pub function: P,
}

impl<P: Phase> Numbered for Held<P> {
    const KIND: u16 = KINDS + 3 * 0 + P::PHASE;
}

impl<P: Phase> Shaped<P> for Held<P> {
    const NAME: &'static str = "marked type";
    type In<Q: Phase> = Held<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Held<Q> {
        Held { mark: self.mark, type_: parts.piece(self.type_) }
    }
}

impl<P: Phase> Numbered for Classed<P> {
    const KIND: u16 = KINDS + 3 * 1 + P::PHASE;
}

impl<P: Phase> Shaped<P> for Classed<P> {
    const NAME: &'static str = "marked sort";
    type In<Q: Phase> = Classed<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Classed<Q> {
        Classed { class: self.class, sort: parts.piece(self.sort) }
    }
}

impl<P: Phase> Numbered for Stated<P> {
    const KIND: u16 = KINDS + 3 * 2 + P::PHASE;
}

impl<P: Phase> Shaped<P> for Stated<P> {
    const NAME: &'static str = "stated function type";
    type In<Q: Phase> = Stated<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Stated<Q> {
        Stated { kind: self.kind, function: parts.piece(self.function) }
    }
}

/// A type written with the mark of its binder: `linear Word`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Marked {
    pub mark: Class,
    pub type_: Written,
}

/// `Type` written with a mark: `free Type`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct MarkedSort {
    pub class: Class,
    pub sort: Written,
}

impl Numbered for Marked {
    const KIND: u16 = KINDS + 3 * 8 + 0;
}
impl Wrote for Marked {
    const NAME: &'static str = "marked";
}
impl Numbered for MarkedSort {
    const KIND: u16 = KINDS + 3 * 8 + 1;
}
impl Wrote for MarkedSort {
    const NAME: &'static str = "marked sort";
}

// ---------------------------------------------------------- the questions

/// The class of a type among open variables.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct ClassOf {
    pub type_: Value,
    pub scope: Types,
}

impl Question for ClassOf {
    type Subject = Value;
    type Answer = TypeClass;
    const VERB: &'static str = "class";
    fn subject(&self) -> Value {
        self.type_
    }
    /// A type that mentions no variable is classed alone, at its place.
    fn alone(self) -> Self {
        match self.type_.reach() {
            0 => ClassOf { scope: Scope::empty(), ..self },
            _ => self,
        }
    }
}

impl<L: Language> Asked<L> for ClassOf {
    /// A sort holds no value in the program. Any other type is classed by
    /// its head: a variable by what its sort selects, a block by the mark
    /// of the sort its type ends in. What is not known counts as used once
    /// and in the program.
    fn otherwise(self, context: &mut Context<L>) -> Got<TypeClass> {
        if context.ask(IsSort { of: self.type_ })? {
            return Ok(TypeClass::GHOST);
        }
        let mut head = self.type_;
        loop {
            if let Some(call) = head.is::<Call<Value>>() {
                head = call.function;
            } else if let Some(read) = head.is::<Read<Value>>() {
                head = read.definition;
            } else {
                break;
            }
        }
        if let Some(variable) = head.is::<Free>() {
            let Some(&type_) = self.scope.entries().get(variable.level as usize) else { return Ok(TypeClass::UNKNOWN) };
            return Ok(ending(context, type_, self.scope)?.map_or(TypeClass::UNKNOWN, TypeClass::selected));
        }
        if let Some(waiting) = head.is::<Waiting>() {
            return match context.ask(BlockOf { cell: head })? {
                Some(block) => match ending(context, block.type_.given(head), Scope::empty())? {
                    Some(Some(class)) => Ok(TypeClass::stated(class)),
                    _ => Ok(TypeClass::UNKNOWN),
                },
                None => Err(Stop::Waits(waiting.cell)),
            };
        }
        Ok(TypeClass::UNKNOWN)
    }
}

/// What a function type is at run time, from its binders and its result.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct KindOf {
    pub function: Value,
    pub scope: Types,
}

impl Question for KindOf {
    type Subject = Value;
    type Answer = Kind;
    const VERB: &'static str = "tell the kind of";
    fn subject(&self) -> Value {
        self.function
    }
    /// A type that mentions no variable is classed alone, at its place.
    fn alone(self) -> Self {
        match self.function.reach() {
            0 => KindOf { scope: Scope::empty(), ..self },
            _ => self,
        }
    }
}

impl<L: Language> Asked<L> for KindOf {
    fn otherwise(self, _: &mut Context<L>) -> Got<Self::Answer> {
        Err(no_rule(&self))
    }
}

/// Where a part stands, as the count reads it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum At {
    Erased,
    /// It runs or is tracked: what flows here is used once.
    Once {
        tracked: bool,
    },
    /// It flows into a binder held `free`.
    Copied,
    /// It is the result of a function.
    Result,
    /// A result whose type is ghost by its class alone: nothing is
    /// counted of what flows here.
    Unheld,
    Callee,
    Taken,
}

impl At {
    /// Whether code runs where a part stands here.
    fn runs(self) -> bool {
        !matches!(self, At::Erased | At::Unheld)
    }
}

/// What the count finds of a term, before its parent says where it
/// stands: the variables it uses once, and the variables that are its
/// value, each with how its binder holds it, for each way its branches
/// may go. Variables are counted from the innermost. A variable alone,
/// the most common, is held with nothing made for it.
#[derive(Clone, Default, PartialEq)]
pub enum Counted {
    #[default]
    Nothing,
    Variable(u32, Holding),
    Usage(Rc<Usage>),
}

#[derive(PartialEq)]
pub struct Usage {
    /// The first fault found, in the order of the parts.
    fault: Option<Fault>,
    /// The ways the branches of matches in the value may go.
    ways: Vec<Way>,
    /// The value is a match that looks at what is not in the program: a
    /// fault where it runs.
    looks_at_nothing: bool,
}

#[derive(Clone, PartialEq)]
struct Way {
    used: Vec<u32>,
    values: Vec<(u32, Holding)>,
}

impl Counted {
    fn faulty(fault: Fault) -> Counted {
        Counted::Usage(Rc::new(Usage { fault: Some(fault), ways: Vec::new(), looks_at_nothing: false }))
    }
    fn of_ways(ways: Vec<Way>, looks_at_nothing: bool) -> Counted {
        let nothing = !looks_at_nothing && ways.iter().all(|way| way.used.is_empty() && way.values.is_empty());
        if nothing { Counted::default() } else { Counted::Usage(Rc::new(Usage { fault: None, ways, looks_at_nothing })) }
    }
    /// What the count found, as ways.
    fn usage(&self) -> Option<Rc<Usage>> {
        match self {
            Counted::Nothing => None,
            &Counted::Variable(index, held) => {
                let ways = vec![Way { used: Vec::new(), values: vec![(index, held)] }];
                Some(Rc::new(Usage { fault: None, ways, looks_at_nothing: false }))
            }
            Counted::Usage(usage) => Some(usage.clone()),
        }
    }
    fn used(used: Vec<u32>) -> Counted {
        if used.is_empty() {
            return Counted::default();
        }
        Counted::of_ways(vec![Way { used, values: Vec::new() }], false)
    }
    fn from(result: Result<Counted, Fault>) -> Counted {
        result.unwrap_or_else(Counted::faulty)
    }

    /// The variables used once where the parent says the term stands. Every
    /// way the branches may go must use the same.
    fn at(&self, at: At) -> Result<Vec<u32>, Fault> {
        let usage = match self {
            Counted::Nothing => return Ok(Vec::new()),
            _ if at == At::Erased => return Ok(Vec::new()),
            &Counted::Variable(index, held) => return Ok(held_at(at, held)?.then(|| vec![index]).unwrap_or_default()),
            Counted::Usage(usage) => usage,
        };
        if let Some(fault) = usage.fault {
            return Err(fault);
        }
        if usage.looks_at_nothing && at.runs() {
            return Err(Fault::NothingToLookAt);
        }
        let mut agreed: Option<Vec<u32>> = None;
        for way in &usage.ways {
            let mut used = way.used.clone();
            for &(index, held) in &way.values {
                if held_at(at, held)? {
                    used = both(&used, &[index])?;
                }
            }
            match &agreed {
                Some(agreed) if *agreed != used => return Err(Fault::BranchesDisagree),
                Some(_) => {}
                None => agreed = Some(used),
            }
        }
        Ok(agreed.unwrap_or_default())
    }

    /// The same, outside the innermost binder, and whether some way used it.
    fn outside(&self) -> Counted {
        let usage = match self {
            Counted::Nothing | Counted::Variable(0, _) => return Counted::default(),
            &Counted::Variable(index, held) => return Counted::Variable(index - 1, held),
            Counted::Usage(usage) => usage,
        };
        if usage.fault.is_some() {
            return self.clone();
        }
        let shift = |index: u32| index.checked_sub(1);
        let ways = usage
            .ways
            .iter()
            .map(|way| Way {
                used: way.used.iter().filter_map(|&index| shift(index)).collect(),
                values: way.values.iter().filter_map(|&(index, held)| Some((shift(index)?, held))).collect(),
            })
            .collect();
        Counted::of_ways(ways, usage.looks_at_nothing)
    }
}

/// Whether a value held so is used once where it stands here, or a fault.
fn held_at(at: At, held: Holding) -> Result<bool, Fault> {
    match (at, held) {
        (At::Unheld | At::Callee, _) | (_, Holding::Free) | (At::Taken, Holding::Ghost) => Ok(false),
        (_, Holding::Ghost) => Err(Fault::ErasedUsed),
        (At::Copied, Holding::Linear) => Err(Fault::Copied),
        (At::Copied | At::Once { tracked: false }, Holding::Tracked) => Err(Fault::TokenWhereValueRuns),
        _ => Ok(true),
    }
}

fn refused(fault: Fault) -> Stop {
    Stop::Wrong(fault.says())
}

/// The variables two parts of one path use once: one used by both is used
/// twice.
fn both(left: &[u32], right: &[u32]) -> Result<Vec<u32>, Fault> {
    if left.iter().any(|index| right.contains(index)) {
        return Err(Fault::UsedTwice);
    }
    let mut all: Vec<u32> = left.iter().chain(right).copied().collect();
    all.sort_unstable();
    Ok(all)
}

// ---------------------------------------------------------------- classes

/// The class of a type.
pub fn class_of<L: Language>(context: &mut Context<L>, type_: Value, scope: Types) -> Got<TypeClass> {
    context.ask(ClassOf { type_, scope })
}

/// What a function type is at run time.
pub fn kind_of<L: Language>(context: &mut Context<L>, function: Value, scope: Types) -> Got<Kind> {
    context.ask(KindOf { function, scope })
}

/// The mark of the sort a type ends in, past its binders, where it ends in
/// one: what a variable or a block of this type selects.
fn ending<L: Language>(context: &mut Context<L>, mut type_: Value, scope: Types) -> Got<Option<Option<Class>>> {
    loop {
        if let Some(classed) = type_.is::<Classed<Value>>() {
            return Ok(Some(Some(classed.class)));
        }
        if context.ask(IsSort { of: type_ })? {
            return Ok(Some(None));
        }
        if let Some(held) = type_.is::<Held<Value>>() {
            type_ = held.type_;
            continue;
        }
        let Some(function) = type_.is::<FunctionType<Value>>() else { return Ok(None) };
        type_ = function.result.given(fresh(function.result, scope)?);
    }
}

/// How a binder of this type holds its value.
fn holding<L: Language>(context: &mut Context<L>, type_: Value, scope: Types) -> Got<Holding> {
    match type_.is::<Held<Value>>() {
        Some(held) => Ok(Holding::of(Some(held.mark), class_of(context, held.type_, scope)?)),
        None => Ok(Holding::of(None, class_of(context, type_, scope)?)),
    }
}

fn class_of_held<L: Language>(question: ClassOf, held: Held<Value>, context: &mut Context<L>) -> Got<TypeClass> {
    Ok(class_of(context, held.type_, question.scope)?.marked(Some(held.mark)))
}

fn class_of_classed<L: Language>(_: ClassOf, _: Classed<Value>, _: &mut Context<L>) -> Got<TypeClass> {
    Ok(TypeClass::GHOST)
}

fn class_of_natural<L: Language>(_: ClassOf, _: Natural, _: &mut Context<L>) -> Got<TypeClass> {
    Ok(TypeClass::GHOST)
}

fn class_of_flag<L: Language>(_: ClassOf, _: Flag, _: &mut Context<L>) -> Got<TypeClass> {
    Ok(TypeClass::FREE)
}

fn class_of_function_type<L: Language>(question: ClassOf, _: FunctionType<Value>, context: &mut Context<L>) -> Got<TypeClass> {
    let kind = kind_of(context, question.type_, question.scope)?;
    Ok(if kind.erased() { TypeClass::GHOST } else { TypeClass::FREE })
}

fn class_of_stated<L: Language>(_: ClassOf, stated: Stated<Value>, _: &mut Context<L>) -> Got<TypeClass> {
    Ok(if stated.kind.erased() { TypeClass::GHOST } else { TypeClass::FREE })
}

/// The kind the binders and the result of a function give, read at the
/// first binder: erased where the result is a type, or where the result
/// is of class `ghost` and no binder is of a type known to be used once.
fn kind_of_function_type<L: Language>(question: KindOf, first: FunctionType<Value>, context: &mut Context<L>) -> Got<Kind> {
    let (mut binder, mut scope, mut once) = (first, question.scope, false);
    let result = loop {
        let (mark, type_) = match binder.parameter.is::<Held<Value>>() {
            Some(held) => (Some(held.mark), held.type_),
            None => (None, binder.parameter),
        };
        let class = class_of(context, type_, scope)?;
        once |= mark == Some(Class::Tracked) || class.marked(mark).known_used_once();
        let (inner, variable) = scope.bind(binder.parameter)?;
        scope = inner;
        let result = binder.result.given(variable);
        match result.is::<FunctionType<Value>>() {
            Some(next) if !next.first => binder = next,
            _ => break result,
        }
    };
    if context.ask(IsSort { of: result })? {
        return Ok(Kind::Erased);
    }
    Ok(if class_of(context, result, scope)? != TypeClass::GHOST || once { Kind::Runs } else { Kind::Erased })
}

fn kind_of_stated<L: Language>(_: KindOf, stated: Stated<Value>, _: &mut Context<L>) -> Got<Kind> {
    Ok(stated.kind)
}

// ------------------------------------------------------------------ typing

/// A type with a mark is a type of the sort of the type.
fn type_of_held<L: Language>(question: Type, held: Held<Term>, context: &mut Context<L>) -> Got<Value> {
    sort_of(context, question.of(held.type_, None))
}

fn type_of_classed<L: Language>(question: Type, classed: Classed<Term>, context: &mut Context<L>) -> Got<Value> {
    sort_of(context, question.of(classed.sort, None))?;
    context.ask(question.of(classed.sort, None))
}

/// A function type that states its kind states the one its binders and
/// its result give, or `ghost`.
fn type_of_stated<L: Language>(question: Type, stated: Stated<Term>, context: &mut Context<L>) -> Got<Value> {
    let sort = sort_of(context, question.of(stated.function, None))?;
    let Some(function) = question.value(stated.function).is::<FunctionType<Value>>() else {
        return Err(Stop::Wrong("what states a kind is no function type"));
    };
    let found = kind_of_function_type(KindOf { function: make(function), scope: question.scope }, function, context)?;
    if stated.kind != Kind::Ghost && stated.kind != found {
        return Err(Stop::Wrong("a function type states a kind its binders and its result do not give"));
    }
    Ok(sort)
}

fn write_marked<L: Language>(question: Elaborate, marked: Marked, context: &mut Context<L>) -> Got<Elaborated> {
    let (type_, sort) = crate::elaborator::type_written(context, question.of(marked.type_, None))?;
    Ok(Elaborated { term: make(Held { mark: marked.mark, type_ }), type_: sort })
}

fn write_marked_sort<L: Language>(question: Elaborate, marked: MarkedSort, context: &mut Context<L>) -> Got<Elaborated> {
    let sort = context.ask(question.of(marked.sort, None))?;
    Ok(Elaborated { term: make(Classed { class: marked.class, sort: sort.term }), type_: sort.type_ })
}

// ---------------------------------------------------- seeing through marks

/// Whether a type is one of a sort marked with a class: what the subject is
/// must be of the class.
fn holds<L: Language>(context: &mut Context<L>, question: &Fits, class: Class) -> Got<()> {
    match class_of(context, question.subject, question.scope) {
        Ok(found) if !found.belongs(Some(class)) => Err(Stop::Wrong("the class of a type is not one the sort holds")),
        Err(stop @ Stop::Wrong(_)) => Err(stop),
        _ => Ok(()),
    }
}

/// A type fits a sort marked with a class where it fits the sort and
/// what it is is of the class.
fn fit_expected_classed<L: Language>(question: Fits, pair: (Value, Classed<Value>), context: &mut Context<L>) -> Got<()> {
    holds(context, &question, pair.1.class)?;
    context.ask(Fits { expected: pair.1.sort, ..question })
}

/// A type fits a type with the mark of a binder where it fits the type.
fn fit_expected_held<L: Language>(question: Fits, pair: (Value, Held<Value>), context: &mut Context<L>) -> Got<()> {
    context.ask(Fits { expected: pair.1.type_, ..question })
}

/// A marked type is, bare, the type it marks.
fn bare_held<L: Language>(_: Bare, held: Held<Value>, context: &mut Context<L>) -> Got<Value> {
    bare(context, held.type_)
}

fn bare_classed<L: Language>(_: Bare, classed: Classed<Value>, context: &mut Context<L>) -> Got<Value> {
    bare(context, classed.sort)
}

/// Two marked types are one where their marks and their types are.
fn equal_both_held<L: Language>(question: Equal, pair: (Held<Value>, Held<Value>), context: &mut Context<L>) -> Got<()> {
    if pair.0.mark != pair.1.mark {
        return Err(Stop::Wrong("the two types differ in a mark"));
    }
    compare(context, pair.0.type_, pair.1.type_, question.relation)
}

fn equal_both_classed<L: Language>(question: Equal, pair: (Classed<Value>, Classed<Value>), context: &mut Context<L>) -> Got<()> {
    if pair.0.class != pair.1.class {
        return Err(Stop::Wrong("the two sorts select different classes"));
    }
    compare(context, pair.0.sort, pair.1.sort, question.relation)
}

// --------------------------------------------------------------- the count

type Below<'b, L> = Beneath<'b, L, Counted>;

/// A variable is the value of where it stands, held as its binder holds
/// it; a variable held `free` counts nowhere.
fn count_variable<L: Language<Host = Type>>(
    question: &Type,
    variable: Variable,
    _: &Value,
    _: &Below<L>,
    context: &mut Context<L>,
) -> Counted {
    let Some(type_) = question.scope.entry(variable.index) else { return Counted::default() };
    match holding(context, type_, question.scope) {
        Ok(Holding::Free) => Counted::default(),
        Ok(held) => Counted::Variable(variable.index, held),
        Err(_) => Counted::default(),
    }
}

/// How a binder of this type holds the argument given to it: where the
/// argument stands.
fn standing<L: Language>(context: &mut Context<L>, function: Value, parameter: Value, scope: Types) -> Got<At> {
    if kind_of(context, function, scope)?.erased() {
        return Ok(At::Erased);
    }
    Ok(match holding(context, parameter, scope)? {
        Holding::Ghost => At::Erased,
        Holding::Free => At::Copied,
        Holding::Linear => At::Once { tracked: false },
        Holding::Tracked => At::Once { tracked: true },
    })
}

/// A call: the function is looked at, and the argument stands where the
/// binder it is given to holds it.
fn count_call<L: Language<Host = Type>>(
    question: &Type,
    call: Call<Term>,
    _: &Value,
    parts: &Below<L>,
    context: &mut Context<L>,
) -> Counted {
    let Some((&function_type, callee)) = parts.of(|asked| asked.of == call.function && asked.expected.is_none()) else {
        return Counted::default();
    };
    let Some(binder) = function_type.is::<FunctionType<Value>>() else { return Counted::default() };
    let argument = parts.of(|asked| asked.of == call.argument && asked.expected == Some(binder.parameter));
    let counted = || -> Result<Counted, Fault> {
        let at = standing(context, function_type, binder.parameter, question.scope).map_err(|_| Fault::NothingToLookAt)?;
        let looked = callee.at(At::Callee)?;
        let given = argument.map_or(Ok(Vec::new()), |(_, argument)| argument.at(at))?;
        Ok(Counted::used(both(&looked, &given)?))
    };
    Counted::from(counted())
}

/// A function: its body is its result, and a binder held once is used.
fn count_function<L: Language<Host = Type>>(
    question: &Type,
    function: Function<Term>,
    _: &Value,
    parts: &Below<L>,
    context: &mut Context<L>,
) -> Counted {
    let Some(whole) = question.expected else { return Counted::default() };
    let Some(expected) = whole.is::<FunctionType<Value>>() else { return Counted::default() };
    let Some((_, body)) = parts.of(|asked| asked.of == function.body.term()) else { return Counted::default() };
    let mut counted = || -> Got<Result<Counted, Fault>> {
        if kind_of(context, whole, question.scope)?.erased() {
            return Ok(Ok(Counted::default()));
        }
        let held = holding(context, expected.parameter, question.scope)?;
        let (scope, variable) = question.scope.bind(expected.parameter)?;
        let at = match Holding::of(None, class_of(context, expected.result.given(variable), scope)?) {
            Holding::Ghost => At::Unheld,
            _ => At::Result,
        };
        Ok(body.at(at).and_then(|used| match used.first() == Some(&0) || !held.once() {
            true => Ok(Counted::used(used).outside()),
            false => Err(Fault::NeverUsed),
        }))
    };
    match counted() {
        Ok(counted) => Counted::from(counted),
        Err(_) => Counted::default(),
    }
}

/// A match looks at a value; where it runs, there must be one to look at
/// where the type has several constructors. Its value is the value of a
/// branch, and every branch must use the same.
fn count_branches<L: Language>(
    question: &Type,
    on: (Term, Value),
    looked: Option<&Counted>,
    branches: [Option<Counted>; 2],
    context: &mut Context<L>,
) -> Counted {
    let looks_at_nothing = matches!(holding(context, on.1, question.scope), Ok(Holding::Tracked | Holding::Ghost));
    let counted = || -> Result<Counted, Fault> {
        let looked = looked.map_or(Ok(Vec::new()), |looked| looked.at(At::Taken))?;
        let mut ways = Vec::new();
        for branch in branches.iter().flatten() {
            let Some(usage) = &branch.usage() else {
                ways.push(Way { used: looked.clone(), values: Vec::new() });
                continue;
            };
            if let Some(fault) = usage.fault {
                return Err(fault);
            }
            for way in &usage.ways {
                ways.push(Way { used: both(&looked, &way.used)?, values: way.values.clone() });
            }
        }
        Ok(Counted::of_ways(ways, looks_at_nothing))
    };
    Counted::from(counted())
}

fn count_match<L: Language<Host = Type>>(
    question: &Type,
    matched: Match<Term>,
    result: &Value,
    parts: &Below<L>,
    context: &mut Context<L>,
) -> Counted {
    let looked = parts.of(|asked| asked.of == matched.on).map(|(_, found)| found.clone());
    let zero = parts.of(|asked| asked.of == matched.zero && asked.expected == Some(*result)).map(|(_, found)| found.clone());
    let successor = parts.of(|asked| asked.of == matched.successor.term()).map(|(_, found)| found.outside());
    count_branches(question, (matched.on, make(Natural)), looked.as_ref(), [zero, successor], context)
}

fn count_choose<L: Language<Host = Type>>(
    question: &Type,
    chosen: Choose<Term>,
    result: &Value,
    parts: &Below<L>,
    context: &mut Context<L>,
) -> Counted {
    let looked = parts.of(|asked| asked.of == chosen.flag).map(|(_, found)| found.clone());
    let off = parts.of(|asked| asked.of == chosen.off && asked.expected == Some(*result)).map(|(_, found)| found.clone());
    let on = parts.of(|asked| asked.of == chosen.on && asked.expected == Some(*result)).map(|(_, found)| found.clone());
    count_branches(question, (chosen.flag, make(Flag)), looked.as_ref(), [off, on], context)
}

/// A successor is its number, where it stands.
fn count_successor<L: Language<Host = Type>>(
    _: &Type,
    successor: Successor<Term>,
    _: &Value,
    parts: &Below<L>,
    _: &mut Context<L>,
) -> Counted {
    parts.of(|asked| asked.of == successor.of).map_or(Counted::default(), |(_, found)| found.clone())
}

/// The count of a block typing admitted: its body is its result, and uses
/// each variable it binds as the binder holds it.
fn count_block<L: Language<Host = Type>, I: 'static>(node: Term, context: &mut Context<L>) -> Got<Option<String>>
where
    L::Found: Has<Counted, I>,
{
    let Some(block) = node.is::<Defined<Term>>() else { return Ok(None) };
    let within = Within { block: block.cell, root: block.root };
    let expected = crate::engine::evaluate(block.type_, crate::engine::Environment::EMPTY);
    let question = Type { of: block.body, scope: Scope::empty(), expected: Some(expected), within };
    context.ask(question)?;
    let counted: Counted = context.found(&question).map(|all| <L::Found as Has<Counted, I>>::of_finds(&all).clone()).unwrap_or_default();
    counted.at(At::Result).map_err(refused)?;
    Ok(None)
}

/// The marks, in every language: their classes, the kind of a function,
/// and how typing sees through them.
fn marks<L: Language>(app: App<L, impl Rules<L>>) -> App<L, impl Rules<L>> {
    app.answer(class_of_held)
        .answer(class_of_classed)
        .answer(class_of_natural)
        .answer(class_of_flag)
        .answer(class_of_function_type)
        .answer(class_of_stated)
        .answer(kind_of_function_type)
        .answer(kind_of_stated)
        .answer(fit_expected_classed)
        .answer(fit_expected_held)
        .answer(bare_held)
        .answer(bare_classed)
        .answer(equal_both_held)
        .answer(equal_both_classed)
}

/// Classes and the count in the kernel: the count finds beside typing,
/// and is checked of each block.
pub fn kernel<L: Language<Host = Type>, I: 'static>(app: App<L, impl Rules<L>>) -> App<L, impl Rules<L>>
where
    L::Found: Has<Counted, I>,
{
    app.add_plugin(marks)
        .answer(type_of_held)
        .answer(type_of_classed)
        .answer(type_of_stated)
        .find(count_variable)
        .find(count_call)
        .find(count_function)
        .find(count_match)
        .find(count_choose)
        .find(count_successor)
        .check(count_block::<L, I>)
}

/// Classes in the elaborator: the marks written, and the fit by class.
pub fn elaborator<L: Elaborates<Host = Elaborate>>(app: App<L, impl Rules<L>>) -> App<L, impl Rules<L>> {
    app.add_plugin(marks).answer(write_marked).answer(write_marked_sort)
}

// ---------------------------------------------------------------- the cases

/// `Type`, with a mark or none.
fn marked_sort(class: Option<Class>) -> Written {
    match class {
        Some(class) => write(MarkedSort { class, sort: sort() }),
        None => sort(),
    }
}

/// `function (binders) -> result`, a binder written with a mark or none.
fn function(binders: &[(&'static str, Option<Class>, Written)], result: Written) -> Written {
    let unmarked: Vec<(&'static str, Written)> =
        binders.iter().map(|&(name, mark, type_)| (name, mark.map_or(type_, |mark| write(Marked { mark, type_ })))).collect();
    crate::program::function(&unmarked, result)
}

/// What the cases of classes and of the count show.
pub fn cases<E: Elaborates<Host = Elaborate>, K: Language<Host = Type>>() {
    use Class::{Free, Ghost, Linear, Tracked};
    let mut program = Program::<E, K>::new();
    let (word, token) = (|| named("Word"), || named("Token"));
    program.declare("Word", marked_sort(Some(Free)));
    program.declare("Token", marked_sort(Some(Tracked)));
    program.declare("word", word());
    program.declare("take", function(&[("token", None, token())], word()));
    program.declare("both", function(&[("first", None, token()), ("second", None, token())], word()));
    program.declare("keep", function(&[("value", None, word())], word()));
    program.declare("two", function(&[("first", None, word()), ("second", None, word())], word()));
    program.declare("About", function(&[("token", None, token())], marked_sort(Some(Ghost))));

    println!();
    println!("== CLASSES AND THE COUNT: the class comes from the type; the count is a question of its own, asked of each block");
    println!("-- a token is used exactly once (tests/usage/count_errors.lus)");
    let spends = || function(&[("t", None, token())], word());
    program.block(
        "once : function (t: Token) -> Word = fn t. take t",
        "once",
        spends(),
        Some(lambda(&["t"], apply(named("take"), &[named("t")]))),
    );
    program.block(
        "double : function (t: Token) -> Word = fn t. both t t",
        "double",
        spends(),
        Some(lambda(&["t"], apply(named("both"), &[named("t"), named("t")]))),
    );
    program.block("lost : function (t: Token) -> Word = fn t. word", "lost", spends(), Some(lambda(&["t"], named("word"))));

    println!("-- a type sees the erased fragment: a moved token may stand in a type (tests/usage/counts.lus, `measure`)");
    let measured = function(&[("t", None, token()), ("about", None, apply(named("About"), &[named("t")]))], word());
    program.block(
        "measure : function (t: Token, about: About t) -> Word = fn t about. take t",
        "measure",
        measured,
        Some(lambda(&["t", "about"], apply(named("take"), &[named("t")]))),
    );

    println!("-- a type whose class is not known counts as used once in the generic body, and each call reads the class it gives");
    let generic = function(&[("T", None, sort()), ("value", None, named("T"))], named("T"));
    program.block(
        "identity : function (T: Type, value: T) -> T = fn T value. value",
        "identity",
        generic,
        Some(lambda(&["T", "value"], named("value"))),
    );
    let pairs = function(
        &[
            ("T", None, sort()),
            ("pair", None, function(&[("a", None, named("T")), ("b", None, named("T"))], named("T"))),
            ("value", None, named("T")),
        ],
        named("T"),
    );
    program.block(
        "twice : function (T: Type, pair: function (a: T, b: T) -> T, value: T) -> T = fn T pair value. pair value value",
        "twice",
        pairs,
        Some(lambda(&["T", "pair", "value"], apply(named("pair"), &[named("value"), named("value")]))),
    );
    let through = |type_: Written, value: Written| apply(named("identity"), &[type_, value]);
    let copies = lambda(&["w"], apply(named("two"), &[through(word(), named("w")), named("w")]));
    program.block(
        "copied : function (w: Word) -> Word = fn w. two (identity Word w) w",
        "copied",
        function(&[("w", None, word())], word()),
        Some(copies),
    );
    let moves = lambda(&["t"], apply(named("both"), &[through(token(), named("t")), named("t")]));
    program.block("moved : function (t: Token) -> Word = fn t. both (identity Token t) t", "moved", spends(), Some(moves));

    println!("-- a mark on a binder says how the binder holds its value (tests/usage/path_errors.lus `copy`, erased_errors.lus `a`)");
    let marked = |mark| function(&[("w", Some(mark), word())], word());
    let kept = || lambda(&["w"], apply(named("keep"), &[named("w")]));
    program.block("copy : function (w: linear Word) -> Word = fn w. keep w", "copy", marked(Linear), Some(kept()));
    program.block("shows : function (w: ghost Word) -> Word = fn w. keep w", "shows", marked(Ghost), Some(kept()));
    let glance = function(&[("seen", Some(Ghost), word()), ("w", None, word())], word());
    program.block(
        "glance : function (seen: ghost Word, w: Word) -> Word = fn seen w. w",
        "glance",
        glance,
        Some(lambda(&["seen", "w"], named("w"))),
    );

    println!("-- the branches of a match use the same (tests/usage/counts.lus `choose`, count_errors.lus `uneven`)");
    let chooses = || function(&[("flag", None, named("Flag")), ("t", None, token())], word());
    let taken = || apply(named("take"), &[named("t")]);
    let picks = |on: Written| lambda(&["flag", "t"], write(crate::elaborator::Pick { flag: named("flag"), off: taken(), on }));
    program.block(
        "choose : function (flag: Flag, t: Token) -> Word = fn flag t. pick flag { off => take t; on => take t }",
        "choose",
        chooses(),
        Some(picks(taken())),
    );
    program.block(
        "uneven : function (flag: Flag, t: Token) -> Word = fn flag t. pick flag { off => take t; on => word }",
        "uneven",
        chooses(),
        Some(picks(named("word"))),
    );

    println!("-- what a function is at runtime comes from its binders and its result (tests/usage/erased.lus, erased_errors.lus `d`)");
    let natural = || named("Natural");
    let cases = |on, zero, successor| write(crate::elaborator::Cases { on, zero, name: "m", successor });
    let twice = apply(named("double_of"), &[named("m")]);
    let doubles = lambda(&["n"], cases(named("n"), digits(0), twice));
    program.block("double_of : function (n: Natural) -> Natural = fn n. cases n { zero => 0; successor m => double_of m }   (erased: a match on what is not in the program)", "double_of", function(&[("n", None, natural())], natural()), Some(doubles));
    let peeks = lambda(&["n", "w"], cases(named("n"), named("w"), named("w")));
    program.block(
        "peek : function (n: Natural, w: Word) -> Word = fn n w. cases n { zero => w; successor m => w }   (it runs)",
        "peek",
        function(&[("n", None, natural()), ("w", None, word())], word()),
        Some(peeks),
    );
    program.by_hand("a function type from Token to Word that states it is erased", |program, root| {
        let mut mention = |name: &'static str, site| -> Term {
            let definition = Term::reference(program.cell(name));
            make(Read { definition, instance: make(crate::typing::Instance { under: root, site }) })
        };
        let (parameter, result) = (mention("Token", 1), mention("Word", 2));
        let function: Term = make(FunctionType { first: true, parameter, result: crate::engine::Body::under(result) });
        (make(Stated { kind: Kind::Erased, function }), None)
    });

    println!("-- an argument for a binder of a marked sort has a class the sort holds, at each call (tests/usage/class_errors.lus)");
    program.declare("only_free", function(&[("T", Some(Free), marked_sort(Some(Free)))], sort()));
    program.block("fits : Type = only_free Word", "fits", sort(), Some(apply(named("only_free"), &[word()])));
    program.block("misfit : Type = only_free Token", "misfit", sort(), Some(apply(named("only_free"), &[token()])));

    println!("-- the elaborator with marks: a try that fails is taken back whole");
    let mut program = Program::<E, K>::new();
    let blank = || write(crate::elaborator::Blank);
    let same = function(&[("A", None, sort()), ("x", Some(Ghost), named("A")), ("y", Some(Ghost), named("A"))], natural());
    program.block(
        "same : function (A: Type, x: ghost A, y: ghost A) -> Natural = fn A x y. 0",
        "same",
        same,
        Some(lambda(&["A", "x", "y"], digits(0))),
    );
    let first = apply(named("same"), &[blank(), digits(0), sort()]);
    let either = write(crate::elaborator::Either { first, second: digits(2) });
    program.block("tried : Natural = either (same _ 0 Type) 2", "tried", natural(), Some(either));
    println!("-- a comparison that waits for a blank is made when the blank is decided");
    let family = || function(&[("n", None, natural())], sort());
    let kind = lambda(&["n"], cases(named("n"), natural(), function(&[("x", None, natural())], natural())));
    program.block(
        "kind : function (n: Natural) -> Type = fn n. cases n { zero => Natural; successor m => function (x: Natural) -> Natural }",
        "kind",
        family(),
        Some(kind),
    );
    let takes = function(
        &[
            ("P", None, family()),
            ("n", None, natural()),
            ("k", Some(Ghost), apply(named("kind"), &[named("n")])),
            ("p", Some(Ghost), apply(named("P"), &[named("n")])),
        ],
        natural(),
    );
    program.block(
        "takes : function (P: function (n: Natural) -> Type, n: Natural, k: ghost kind n, p: ghost P n) -> Natural = fn P n k p. 0",
        "takes",
        takes,
        Some(lambda(&["P", "n", "k", "p"], digits(0))),
    );
    let waited = function(&[("P", None, family()), ("p", Some(Ghost), apply(named("P"), &[digits(0)]))], natural());
    let waits = lambda(&["P", "p"], apply(named("takes"), &[named("P"), blank(), digits(0), named("p")]));
    program.block(
        "waited : function (P: function (n: Natural) -> Type, p: ghost P 0) -> Natural = fn P p. takes P _ 0 p",
        "waited",
        waited,
        Some(waits),
    );
}
