//! Classes and the count of uses as the language has them
//! (`language/theory.md`, Classes, Where marks are written, The class).
//!
//! **The class of a type** answers two questions, each yes, no or not
//! known: is a value of it in the program, and is it used once. It comes
//! from the type (`ClassOf`), never from a binder. A binder **holds** its
//! value by its mark and the class of its type; a type whose class is not
//! known counts as used once in the body that is generic in it, and each
//! call reads the class of the type it gives. What a function is at run
//! time comes from its binders and its result (`RuntimeOf`).
//!
//! The marks are pieces of this file: a mark on a binder (`Held`), on a
//! sort (`Classed`), and a function type that states what it is at run
//! time (`Stated`). The comparisons, fits and joins of typing see through
//! them by rules of this file.
//!
//! **The count** is a question of its own (`Count`), about a question
//! typing answered: the uses once of a term where it stands, a position
//! the parent gives each part. A use counts nowhere where it is erased,
//! once where it runs or is tracked, and as a copy where it flows into a
//! binder held `free`; an erased part is not walked. A rule of the count
//! reads what typing asked of each part of its piece, and the answer, by
//! place from typing's record (`Cx::parts`), so the count never says
//! again which part is typed against what. It is asked of each block
//! typing admits (`Valid`).
//!
//! Time: the count is O(the parts not erased), each type found by a
//! lookup. The class of a type is O(the calls at its head), once for each
//! type and scope.

use std::rc::Rc;

use crate::elaborator::{Cases, Elaborate, Elaborated, Pick, type_written};
use crate::engine::{
    App, Asked, Cx, Free, Got, Kind, Language, Node, Parts, Phase, Question, Reason, Rules, refuse, Stop, Term, Value, Variable, Waiting, cell, fresh, make,
};
use crate::program::{Program, apply, digits, lambda, named, sort};
use crate::typing::{
    Admit, Bare, BlockOf, Call, Choose, Defined, Equal, Fits, Flag, Function, FunctionType, Instance, IsSort, Lowest, Match, Natural,
    Read, Sort, Statements, Successor, Type, Typed, Valid, bare, compare, sort_of,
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

/// What a function is at run time.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Runtime {
    /// It is code.
    Runs,
    /// It is a lemma, a family or a function of specification: nothing of
    /// it is in the program, and nothing in its body is counted. Its
    /// binders and its result make it so.
    Erased,
    /// It is erased because it is written `ghost function`.
    Ghost,
}

impl Runtime {
    pub fn erased(self) -> bool {
        self != Runtime::Runs
    }
}

/// Why the count refuses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fault {
    /// The variable, counted from the innermost where the fault was found.
    UsedTwice {
        variable: u32,
    },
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
            Fault::UsedTwice { .. } => "a value used once is used again",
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
    pub runtime: Runtime,
    pub function: P,
}

impl<P: Phase> Kind<P> for Held<P> {
    const NAME: &'static str = "marked type";
    type In<Q: Phase> = Held<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Held<Q> {
        Held { mark: self.mark, type_: parts.piece(self.type_) }
    }
}

impl<P: Phase> Kind<P> for Classed<P> {
    const NAME: &'static str = "marked sort";
    type In<Q: Phase> = Classed<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Classed<Q> {
        Classed { class: self.class, sort: parts.piece(self.sort) }
    }
}

impl<P: Phase> Kind<P> for Stated<P> {
    const NAME: &'static str = "stated function type";
    type In<Q: Phase> = Stated<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Stated<Q> {
        Stated { runtime: self.runtime, function: parts.piece(self.function) }
    }
}

/// A type written with the mark of its binder: `linear Word`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Marked<P> {
    pub mark: Class,
    pub type_: P,
}

/// `Type` written with a mark: `free Type`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct MarkedSort<P> {
    pub class: Class,
    pub sort: P,
}

impl<P: Phase> Kind<P> for Marked<P> {
    const NAME: &'static str = "marked";
    type In<Q: Phase> = Marked<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Marked<Q> {
        Marked { mark: self.mark, type_: parts.piece(self.type_) }
    }
}

impl<P: Phase> Kind<P> for MarkedSort<P> {
    const NAME: &'static str = "marked sort written";
    type In<Q: Phase> = MarkedSort<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> MarkedSort<Q> {
        MarkedSort { class: self.class, sort: parts.piece(self.sort) }
    }
}

// ---------------------------------------------------------- the questions

/// The class of a type among the open variables.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct ClassOf {
    pub type_: Value,
}

impl Question for ClassOf {
    type Answer = TypeClass;
    type Subject = Value;
    const NAME: &'static str = "class";
    fn subject(&self) -> Value {
        self.type_
    }
    /// A sort holds no value in the program. Any other type is classed by
    /// its head (`class_by_head`).
    fn otherwise<L: Language>(self, cx: &mut Cx<L>) -> Got<TypeClass> {
        class_by_head(cx, self.type_)
    }
    /// The class of a type that holds itself is found from the least
    /// class, which holds nothing, until it changes no more.
    fn assumed(&self) -> Option<TypeClass> {
        Some(TypeClass::GHOST)
    }
    /// Of two classes, the one that holds the more of each: what holds a
    /// value in the program is in the program, and what holds a value used
    /// once is used once.
    fn join(first: TypeClass, second: TypeClass) -> Got<TypeClass> {
        Ok(TypeClass { in_program: first.in_program.max(second.in_program), used_once: first.used_once.max(second.used_once) })
    }
}

/// The class of a type no rule names: a sort holds no value in the
/// program; any other type is classed by its head, a variable by what its
/// sort selects, a block by the mark of the sort its type ends in. What is
/// not known counts as used once and in the program.
pub fn class_by_head<L: Language>(cx: &mut Cx<L>, type_: Value) -> Got<TypeClass> {
    if cx.ask(IsSort { of: type_ })? {
        return Ok(TypeClass::GHOST);
    }
    let mut head = type_;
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
        let Some(type_) = cx.entry(variable.level) else { return Ok(TypeClass::UNKNOWN) };
        return Ok(ending(cx, type_)?.map_or(TypeClass::UNKNOWN, TypeClass::selected));
    }
    if let Some(waiting) = head.is::<Waiting>() {
        let block = cx.ask(BlockOf { cell: waiting.cell })?;
        return match ending(cx, block.type_.given(head))? {
            Some(Some(class)) => Ok(TypeClass::stated(class)),
            _ => Ok(TypeClass::UNKNOWN),
        };
    }
    Ok(TypeClass::UNKNOWN)
}

/// What a function type is at run time, from its binders and its result.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct RuntimeOf {
    pub function: Value,
}

impl Question for RuntimeOf {
    type Answer = Runtime;
    type Subject = Value;
    const NAME: &'static str = "runtime";
    const VERB: &'static str = "tell the runtime of";
    fn subject(&self) -> Value {
        self.function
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

/// The uses once of a term, as a question about the question typing
/// answered of it: typing's record says what it asked of each part.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Count {
    pub typed: Type,
}

impl Question for Count {
    type Answer = Counted;
    type Subject = Term;
    const NAME: &'static str = "count";
    fn subject(&self) -> Term {
        self.typed.of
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

    /// The same, outside the innermost binder.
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

impl Reason for Fault {
    fn says(&self) -> String {
        Fault::says(*self).to_string()
    }
    fn as_any(&self) -> &dyn std::any::Any {
        self
    }
}

/// The variables two parts of one path use once: one used by both is used
/// twice.
fn both(left: &[u32], right: &[u32]) -> Result<Vec<u32>, Fault> {
    if let Some(&variable) = left.iter().find(|index| right.contains(index)) {
        return Err(Fault::UsedTwice { variable });
    }
    let mut all: Vec<u32> = left.iter().chain(right).copied().collect();
    all.sort_unstable();
    Ok(all)
}

// ---------------------------------------------------------------- classes

/// The class of a type.
pub fn class_of<L: Language>(cx: &mut Cx<L>, type_: Value) -> Got<TypeClass> {
    let type_ = cx.head(type_)?;
    cx.ask(ClassOf { type_ })
}

/// What a function type is at run time.
pub fn runtime_of<L: Language>(cx: &mut Cx<L>, function: Value) -> Got<Runtime> {
    let function = cx.head(function)?;
    cx.ask(RuntimeOf { function })
}

/// The mark of the sort a type ends in, past its binders, where it ends in
/// one: what a variable or a block of this type selects.
fn ending<L: Language>(cx: &mut Cx<L>, mut type_: Value) -> Got<Option<Option<Class>>> {
    loop {
        type_ = cx.head(type_)?;
        if let Some(classed) = type_.is::<Classed<Value>>() {
            return Ok(Some(Some(classed.class)));
        }
        if cx.ask(IsSort { of: type_ })? {
            return Ok(Some(None));
        }
        if let Some(held) = type_.is::<Held<Value>>() {
            type_ = held.type_;
            continue;
        }
        let Some(function) = type_.is::<FunctionType<Value>>() else { return Ok(None) };
        let depth = cx.depth();
        type_ = function.result.given(fresh(function.result, depth)?);
    }
}

/// How a binder of this type holds its value.
fn holding<L: Language>(cx: &mut Cx<L>, type_: Value) -> Got<Holding> {
    let type_ = cx.head(type_)?;
    match type_.is::<Held<Value>>() {
        Some(held) => Ok(Holding::of(Some(held.mark), class_of(cx, held.type_)?)),
        None => Ok(Holding::of(None, class_of(cx, type_)?)),
    }
}

fn class_of_held<L: Language>(_: ClassOf, held: Held<Value>, cx: &mut Cx<L>) -> Got<TypeClass> {
    Ok(class_of(cx, held.type_)?.marked(Some(held.mark)))
}

fn class_of_classed<L: Language>(_: ClassOf, _: Classed<Value>, _: &mut Cx<L>) -> Got<TypeClass> {
    Ok(TypeClass::GHOST)
}

fn class_of_natural<L: Language>(_: ClassOf, _: Natural, _: &mut Cx<L>) -> Got<TypeClass> {
    Ok(TypeClass::GHOST)
}

fn class_of_flag<L: Language>(_: ClassOf, _: Flag, _: &mut Cx<L>) -> Got<TypeClass> {
    Ok(TypeClass::FREE)
}

fn class_of_function_type<L: Language>(question: ClassOf, _: FunctionType<Value>, cx: &mut Cx<L>) -> Got<TypeClass> {
    let runtime = runtime_of(cx, question.type_)?;
    Ok(if runtime.erased() { TypeClass::GHOST } else { TypeClass::FREE })
}

fn class_of_stated<L: Language>(_: ClassOf, stated: Stated<Value>, _: &mut Cx<L>) -> Got<TypeClass> {
    Ok(if stated.runtime.erased() { TypeClass::GHOST } else { TypeClass::FREE })
}

/// What the binders and the result of a function give, read at the first
/// binder: erased where the result is a type, or where the result is of
/// class `ghost` and no binder is of a type known to be used once.
fn runtime_of_function_type<L: Language>(_: RuntimeOf, first: FunctionType<Value>, cx: &mut Cx<L>) -> Got<Runtime> {
    binders(cx, first, false)
}

/// The rest of the binders of a function, from this one: `once` says one
/// before it is of a type known to be used once.
fn binders<L: Language>(cx: &mut Cx<L>, binder: FunctionType<Value>, once: bool) -> Got<Runtime> {
    let (mark, type_) = match cx.head(binder.parameter)?.is::<Held<Value>>() {
        Some(held) => (Some(held.mark), held.type_),
        None => (None, binder.parameter),
    };
    let class = class_of(cx, type_)?;
    let once = once || mark == Some(Class::Tracked) || class.marked(mark).known_used_once();
    cx.scope(|cx| {
        let variable = cx.bind(binder.parameter)?;
        let result = cx.head(binder.result.given(variable))?;
        match result.is::<FunctionType<Value>>() {
            Some(next) if !next.first => binders(cx, next, once),
            _ if cx.ask(IsSort { of: result })? => Ok(Runtime::Erased),
            _ => {
                let class = class_of(cx, result)?;
                Ok(if class != TypeClass::GHOST || once { Runtime::Runs } else { Runtime::Erased })
            }
        }
    })
}

fn runtime_of_stated<L: Language>(_: RuntimeOf, stated: Stated<Value>, _: &mut Cx<L>) -> Got<Runtime> {
    Ok(stated.runtime)
}

// ------------------------------------------------------------------ typing

/// A type with a mark is a type of the sort of the type.
fn type_of_held<L: Language>(question: Type, held: Held<Term>, cx: &mut Cx<L>) -> Typed<Held<Asked<Type>>> {
    let type_ = sort_of(cx, question.of(held.type_, None))?;
    Ok((Held { mark: held.mark, type_ }, type_.answer()?))
}

/// A sort marked with a class is of the type of the sort.
fn type_of_classed<L: Language>(question: Type, classed: Classed<Term>, cx: &mut Cx<L>) -> Typed<Classed<Asked<Type>>> {
    let sort = sort_of(cx, question.of(classed.sort, None))?;
    Ok((Classed { class: classed.class, sort }, sort.answer()?))
}

/// A function type that states what it is at run time states what its
/// binders and its result give, or `ghost`.
fn type_of_stated<L: Language>(question: Type, stated: Stated<Term>, cx: &mut Cx<L>) -> Typed<Stated<Asked<Type>>> {
    let function = sort_of(cx, question.of(stated.function, None))?;
    let stated_function = cx.value(stated.function);
    let Some(function_type) = cx.head(stated_function)?.is::<FunctionType<Value>>() else {
        return Err(refuse("what states a runtime is no function type"));
    };
    let found = runtime_of(cx, make(function_type))?;
    if stated.runtime != Runtime::Ghost && stated.runtime != found {
        return Err(refuse("a function type states a kind its binders and its result do not give"));
    }
    Ok((Stated { runtime: stated.runtime, function }, function.answer()?))
}

fn write_marked<L: Language>(question: Elaborate, marked: Marked<Term>, cx: &mut Cx<L>) -> Got<Elaborated> {
    let (type_, sort) = type_written(cx, question.of(marked.type_, None))?;
    Ok(Elaborated { term: make(Held { mark: marked.mark, type_ }), type_: sort })
}

fn write_marked_sort<L: Language>(question: Elaborate, marked: MarkedSort<Term>, cx: &mut Cx<L>) -> Got<Elaborated> {
    let sort = cx.ask(question.of(marked.sort, None))?;
    Ok(Elaborated { term: make(Classed { class: marked.class, sort: sort.term }), type_: sort.type_ })
}

// ---------------------------------------------------- seeing through marks

/// Whether a type is one of a sort marked with a class: what the subject is
/// must be of the class. Where the class is not known yet, nothing is
/// refused.
fn holds<L: Language>(cx: &mut Cx<L>, question: &Fits, class: Class) -> Got<()> {
    match class_of(cx, question.subject) {
        Ok(found) if !found.belongs(Some(class)) => Err(refuse("the class of a type is not one the sort holds")),
        Err(stop @ Stop::Wrong(_)) => Err(stop),
        _ => Ok(()),
    }
}

/// A type fits a sort marked with a class where it fits the sort and
/// what it is is of the class.
fn fit_expected_classed<L: Language>(question: Fits, pair: (Value, Classed<Value>), cx: &mut Cx<L>) -> Got<()> {
    holds(cx, &question, pair.1.class)?;
    cx.ask(Fits { expected: pair.1.sort, ..question })
}

/// A type fits a type with the mark of a binder where it fits the type.
fn fit_expected_held<L: Language>(question: Fits, pair: (Value, Held<Value>), cx: &mut Cx<L>) -> Got<()> {
    cx.ask(Fits { expected: pair.1.type_, ..question })
}

/// A marked type is, bare, the type it marks.
fn bare_held<L: Language>(_: Bare, held: Held<Value>, cx: &mut Cx<L>) -> Got<Value> {
    bare(cx, held.type_)
}

fn bare_classed<L: Language>(_: Bare, classed: Classed<Value>, cx: &mut Cx<L>) -> Got<Value> {
    bare(cx, classed.sort)
}

/// Two marked types are one where their marks and their types are.
fn equal_both_held<L: Language>(question: Equal, pair: (Held<Value>, Held<Value>), cx: &mut Cx<L>) -> Got<()> {
    if pair.0.mark != pair.1.mark {
        return Err(refuse("the two types differ in a mark"));
    }
    compare(cx, pair.0.type_, pair.1.type_, question.relation)
}

fn equal_both_classed<L: Language>(question: Equal, pair: (Classed<Value>, Classed<Value>), cx: &mut Cx<L>) -> Got<()> {
    if pair.0.class != pair.1.class {
        return Err(refuse("the two sorts select different classes"));
    }
    compare(cx, pair.0.sort, pair.1.sort, question.relation)
}

// --------------------------------------------------------------- the count

/// The count of a part, as typing asked of it.
fn count_part<L: Language>(cx: &mut Cx<L>, part: Asked<Type>) -> Got<Counted> {
    cx.scope(|cx| {
        cx.under(&part);
        cx.ask(Count { typed: part.question()? })
    })
}

/// A variable is the value of where it stands, held as its binder holds
/// it; a variable held `free` counts nowhere.
fn count_variable<L: Language>(_: Count, variable: Variable, cx: &mut Cx<L>) -> Got<Counted> {
    let depth = cx.depth();
    let level = depth.checked_sub(1 + variable.index).ok_or(refuse("a variable that nothing binds"))?;
    let type_ = cx.entry(level).ok_or(refuse("a variable that nothing binds"))?;
    Ok(match holding(cx, type_)? {
        Holding::Free => Counted::default(),
        held => Counted::Variable(variable.index, held),
    })
}

/// How a binder of this type holds the argument given to it: where the
/// argument stands.
fn standing<L: Language>(cx: &mut Cx<L>, function: Value, parameter: Value) -> Got<At> {
    if runtime_of(cx, function)?.erased() {
        return Ok(At::Erased);
    }
    Ok(match holding(cx, parameter)? {
        Holding::Ghost => At::Erased,
        Holding::Free => At::Copied,
        Holding::Linear => At::Once { tracked: false },
        Holding::Tracked => At::Once { tracked: true },
    })
}

/// A call: the function is looked at, and the argument stands where the
/// binder it is given to holds it.
fn count_call<L: Language>(question: Count, call: Call<Term>, cx: &mut Cx<L>) -> Got<Counted> {
    let typed = cx.parts(question.typed, call)?;
    let function_type = cx.head(typed.function.answer()?)?;
    let Some(binder) = function_type.is::<FunctionType<Value>>() else {
        return Err(refuse("what is called is not a function"));
    };
    let at = standing(cx, function_type, binder.parameter)?;
    let callee = count_part(cx, typed.function)?;
    let argument = if at == At::Erased { Counted::Nothing } else { count_part(cx, typed.argument)? };
    Ok(Counted::from(callee.at(At::Callee).and_then(|looked| both(&looked, &argument.at(at)?)).map(Counted::used)))
}

/// A function: its body is its result, and a binder held once is used.
fn count_function<L: Language>(question: Count, function: Function<Term>, cx: &mut Cx<L>) -> Got<Counted> {
    let Some(whole) = question.typed.expected else {
        return Err(refuse("a function is typed against the type expected of it"));
    };
    let Some(expected) = cx.head(whole)?.is::<FunctionType<Value>>() else {
        return Err(refuse("a function stands where no function is expected"));
    };
    if runtime_of(cx, whole)?.erased() {
        return Ok(Counted::default());
    }
    let typed = cx.parts(question.typed, function)?;
    let held = holding(cx, expected.parameter)?;
    let (class, body) = cx.scope(|cx| {
        cx.under(&typed.body);
        let variable = cx.value(Term::variable(0));
        let class = class_of(cx, expected.result.given(variable))?;
        Ok((class, cx.ask(Count { typed: typed.body.question()? })?))
    })?;
    let at = match Holding::of(None, class) {
        Holding::Ghost => At::Unheld,
        _ => At::Result,
    };
    Ok(Counted::from(body.at(at).and_then(|used| match used.first() == Some(&0) || !held.once() {
        true => Ok(Counted::used(used).outside()),
        false => Err(Fault::NeverUsed),
    })))
}

/// A match looks at a value; where it runs, there must be one to look at
/// where the type has several constructors. Its value is the value of a
/// branch, and every branch must use the same.
fn count_branches<L: Language>(on: Value, looked: Counted, branches: [Counted; 2], cx: &mut Cx<L>) -> Got<Counted> {
    let looks_at_nothing = matches!(holding(cx, on)?, Holding::Tracked | Holding::Ghost);
    let counted = || -> Result<Counted, Fault> {
        let looked = looked.at(At::Taken)?;
        let mut ways = Vec::new();
        for branch in &branches {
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
    Ok(Counted::from(counted()))
}

fn count_match<L: Language>(question: Count, matched: Match<Term>, cx: &mut Cx<L>) -> Got<Counted> {
    let typed = cx.parts(question.typed, matched)?;
    let on = count_part(cx, typed.on)?;
    let zero = count_part(cx, typed.zero)?;
    let successor = count_part(cx, typed.successor)?;
    count_branches(make(Natural), on, [zero, successor.outside()], cx)
}

fn count_choose<L: Language>(question: Count, chosen: Choose<Term>, cx: &mut Cx<L>) -> Got<Counted> {
    let typed = cx.parts(question.typed, chosen)?;
    let flag = count_part(cx, typed.flag)?;
    let branches = [count_part(cx, typed.off)?, count_part(cx, typed.on)?];
    count_branches(make(Flag), flag, branches, cx)
}

/// What a sequence uses: from its last statement back, what the
/// statements after a statement use with its binder, given what the
/// statement's value uses where the binder takes it. A value whose binder
/// is the value of what follows flows out as the sequence's value.
fn count_statements<L: Language>(question: Count, statements: Statements<Term>, cx: &mut Cx<L>) -> Got<Counted> {
    let typed = cx.parts(question.typed, statements)?;
    let items = typed.items.items();
    let Some((&last, before)) = items.split_last() else { return Err(refuse("a sequence with no statement")) };
    let mut after = count_part(cx, last)?;
    for &item in before.iter().rev() {
        let type_ = item.answer()?;
        let held = cx.scope(|cx| {
            cx.under(&item);
            holding(cx, type_)
        })?;
        let value = count_part(cx, item)?;
        after = Counted::from(bound(&after, &value, held));
    }
    Ok(after)
}

/// What follows a binder, outside it, with the value the binder holds.
fn bound(after: &Counted, value: &Counted, held: Holding) -> Result<Counted, Fault> {
    let at = match held {
        Holding::Ghost => At::Erased,
        Holding::Free => At::Copied,
        Holding::Linear => At::Once { tracked: false },
        Holding::Tracked => At::Once { tracked: true },
    };
    let Some(usage) = after.usage() else {
        return match held.once() {
            true => Err(Fault::NeverUsed),
            false => Ok(Counted::used(value.at(at)?)),
        };
    };
    if let Some(fault) = usage.fault {
        return Err(fault);
    }
    let shift = |index: &u32| index.checked_sub(1);
    let mut ways = Vec::new();
    for way in &usage.ways {
        let flows = way.values.iter().any(|&(index, _)| index == 0);
        if held.once() && !flows && !way.used.contains(&0) {
            return Err(Fault::NeverUsed);
        }
        let used: Vec<u32> = way.used.iter().filter_map(shift).collect();
        let values: Vec<(u32, Holding)> = way.values.iter().filter_map(|&(index, held)| Some((shift(&index)?, held))).collect();
        if !flows {
            ways.push(Way { used: both(&used, &value.at(at)?)?, values });
            continue;
        }
        match value.usage() {
            None => ways.push(Way { used, values }),
            Some(flowing) => {
                if let Some(fault) = flowing.fault {
                    return Err(fault);
                }
                for out in &flowing.ways {
                    ways.push(Way { used: both(&used, &out.used)?, values: values.iter().chain(&out.values).copied().collect() });
                }
            }
        }
    }
    Ok(Counted::of_ways(ways, usage.looks_at_nothing))
}

/// A piece that holds no value used once, where it stands: a type, a
/// constant, a mention of a block.
fn uses_nothing<L: Language, N: Node<Term>>(_: Count, _: N, _: &mut Cx<L>) -> Got<Counted> {
    Ok(Counted::Nothing)
}

/// A successor is its number, where it stands.
fn count_successor<L: Language>(question: Count, successor: Successor<Term>, cx: &mut Cx<L>) -> Got<Counted> {
    let typed = cx.parts(question.typed, successor)?;
    count_part(cx, typed.of)
}

/// The count of a block typing admits: its body is its result, and uses
/// each variable it binds as the binder holds it.
fn count_block<L: Language>(_: Valid, block: Defined<Term>, cx: &mut Cx<L>) -> Got<Vec<String>> {
    let expected = cx.value(block.type_);
    let typed = Type { of: block.body, expected: Some(expected) };
    cx.ask(Count { typed })?.at(At::Result).map_err(refuse)?;
    Ok(Vec::new())
}

/// The marks, in every language: their classes, what a function is at
/// run time, and how typing sees through them.
fn marks<L: Language>(app: App<L, impl Rules<L>>) -> App<L, impl Rules<L>> {
    app.answer(class_of_held)
        .answer(class_of_classed)
        .answer(class_of_natural)
        .answer(class_of_flag)
        .answer(class_of_function_type)
        .answer(class_of_stated)
        .answer(runtime_of_function_type)
        .answer(runtime_of_stated)
        .answer(fit_expected_classed)
        .answer(fit_expected_held)
        .answer(bare_held)
        .answer(bare_classed)
        .answer(equal_both_held)
        .answer(equal_both_classed)
}

/// Classes and the count in the kernel: the count is asked of each block.
pub fn kernel<L: Language>(app: App<L, impl Rules<L>>) -> App<L, impl Rules<L>> {
    app.add_plugin(marks)
        .by_parts(type_of_held)
        .by_parts(type_of_classed)
        .by_parts(type_of_stated)
        .answer(count_variable)
        .answer(count_call)
        .answer(count_function)
        .answer(count_match)
        .answer(count_choose)
        .answer(count_successor)
        .answer(count_statements)
        .answer(uses_nothing::<L, Natural>)
        .answer(uses_nothing::<L, crate::typing::Zero>)
        .answer(uses_nothing::<L, Flag>)
        .answer(uses_nothing::<L, crate::typing::Off>)
        .answer(uses_nothing::<L, crate::typing::On>)
        .answer(uses_nothing::<L, Read<Term>>)
        .answer(uses_nothing::<L, Sort<Term>>)
        .answer(uses_nothing::<L, FunctionType<Term>>)
        .answer(uses_nothing::<L, Held<Term>>)
        .answer(uses_nothing::<L, Classed<Term>>)
        .answer(uses_nothing::<L, Stated<Term>>)
        .answer(count_block)
}

/// Classes in the elaborator: the marks written, and the fit by class.
pub fn elaborator<L: Language>(app: App<L, impl Rules<L>>) -> App<L, impl Rules<L>> {
    app.add_plugin(marks).answer(write_marked).answer(write_marked_sort)
}

// ---------------------------------------------------------------- the cases

/// `Type`, with a mark or none.
fn marked_sort(class: Option<Class>) -> Term {
    match class {
        Some(class) => make(MarkedSort { class, sort: sort() }),
        None => sort(),
    }
}

/// `function (binders) -> result`, a binder written with a mark or none.
fn function(binders: &[(&'static str, Option<Class>, Term)], result: Term) -> Term {
    let unmarked: Vec<(&'static str, Term)> =
        binders.iter().map(|&(name, mark, type_)| (name, mark.map_or(type_, |mark| make(Marked { mark, type_ })))).collect();
    crate::program::function(&unmarked, result)
}

/// The base alone, `B`, shown a block whose body is a piece of classes:
/// `Held Natural`.
pub fn shown_to_the_base<B: Language>() {
    let (cell, root) = (cell(0), cell(0));
    let type_ = make(Sort { level: make(Lowest) });
    let body = make(Held { mark: Class::Free, type_: make(Natural) });
    let verdict = match Cx::<B>::new().ask(Admit { block: make(Defined { cell, root, type_, body }) }) {
        Ok(_) => "admitted".to_string(),
        Err(stop) => format!("refused by the kernel: {}", crate::program::said(stop)),
    };
    println!("-- a piece of a kind no rule of the language names is refused where it is met");
    println!("the base alone, shown `Held Natural : Type`\n      -> {verdict}");
}

/// What the cases of classes and of the count show.
pub fn cases<E: Language, K: Language>() {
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
    let refusal = program.refusal("again", spends(), lambda(&["t"], apply(named("both"), &[named("t"), named("t")])));
    let fault = refusal.as_ref().and_then(|refusal| refusal.is::<Fault>());
    println!("double, again: what the count's refusal carries\n      -> {fault:?}");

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
    let through = |type_: Term, value: Term| apply(named("identity"), &[type_, value]);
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
    let picks = |on: Term| lambda(&["flag", "t"], make(Pick { flag: named("flag"), off: taken(), on }));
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
    let cases = |on, zero, successor| make(Cases { on, zero, name: "m", successor });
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
        let mut mention = |name: &'static str| -> Term {
            let definition = Term::reference(program.cell(name));
            make(Read { definition, instance: make(Instance { under: root, site: cell(0) }) })
        };
        let (parameter, result) = (mention("Token"), mention("Word"));
        let function: Term = make(FunctionType { first: true, parameter, result: crate::engine::Body::under(result) });
        (make(Stated { runtime: Runtime::Erased, function }), None)
    });

    println!("-- an argument for a binder of a marked sort has a class the sort holds, at each call (tests/usage/class_errors.lus)");
    program.declare("only_free", function(&[("T", Some(Free), marked_sort(Some(Free)))], sort()));
    program.block("fits : Type = only_free Word", "fits", sort(), Some(apply(named("only_free"), &[word()])));
    program.block("misfit : Type = only_free Token", "misfit", sort(), Some(apply(named("only_free"), &[token()])));

    println!("-- the elaborator with marks: a try that fails is taken back whole");
    let mut program = Program::<E, K>::new();
    let blank = || make(crate::elaborator::Blank);
    let same = function(&[("A", None, sort()), ("x", Some(Ghost), named("A")), ("y", Some(Ghost), named("A"))], natural());
    program.block(
        "same : function (A: Type, x: ghost A, y: ghost A) -> Natural = fn A x y. 0",
        "same",
        same,
        Some(lambda(&["A", "x", "y"], digits(0))),
    );
    let first = apply(named("same"), &[blank(), digits(0), sort()]);
    let either = make(crate::elaborator::Either { first, second: digits(2) });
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
