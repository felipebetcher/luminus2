//! A small language with dependent types, written as rules alone: no
//! rule names another, and each construct is a block of plain functions.
//!
//! A construct has what is written of it in a program (`Pair`) and what
//! it is once computed (`PairValue`): two kinds of piece.

use crate::engine::*;

macro_rules! kinds {
    ($class:ident: $($name:ident),*) => { $(impl Kind for $name { const NAME: &'static str = stringify!($name); const CLASS: Class = Class::$class; })* };
}

// ------------------------------------------------ what may be asked
/// The value of a term in an environment.
#[derive(Clone)] pub struct Value(pub Piece);
impl Answer for Value { const NAME: &'static str = "Value"; const COVERS: &'static [Cover] = &[Cover::Each(Class::Term)]; }
pub fn value(ask: Ask, term: Piece, environment: Piece) -> Got<Piece> { Ok(ask.the::<Value>((term, environment))?.0) }

/// A function value given an argument.
#[derive(Clone)] pub struct Applied(pub Piece);
impl Answer for Applied { const NAME: &'static str = "Applied"; }
pub fn applied(ask: Ask, function: Piece, argument: Piece) -> Got<Piece> { Ok(ask.the::<Applied>((function, argument))?.0) }

/// The first and the second of a pair value.
#[derive(Clone)] pub struct FirstOf(pub Piece);
impl Answer for FirstOf { const NAME: &'static str = "FirstOf"; }
#[derive(Clone)] pub struct SecondOf(pub Piece);
impl Answer for SecondOf { const NAME: &'static str = "SecondOf"; }

/// Whether two values are the same, under a number of binders.
#[derive(Clone, Copy, PartialEq, Debug)] pub enum Same { Yes, No }
impl Answer for Same {
    const NAME: &'static str = "Same";
    const TRIED: bool = true;
    const COVERS: &'static [Cover] = &[Cover::Pair(Class::Value)];
    fn holds(&self) -> bool { *self == Same::Yes }
}
pub fn same(ask: Ask, left: Piece, right: Piece, depth: Piece) -> Got<Same> { ask.the((left, right, depth)) }
/// Whether each pair is the same.
pub fn all_same(ask: Ask, pairs: &[(Piece, Piece)], depth: Piece) -> Got<Same> {
    for (left, right) in pairs {
        if same(ask, *left, *right, depth)? == Same::No {
            return Ok(Same::No);
        }
    }
    Ok(Same::Yes)
}

/// A term has a type in a context.
#[derive(Clone, Debug)] pub struct Checked;
impl Answer for Checked { const NAME: &'static str = "Checked"; }
pub fn checked(ask: Ask, term: Piece, type_: Piece, context: Piece) -> Got<Checked> { ask.the((term, type_, context)) }

/// The type of a term in a context.
#[derive(Clone)] pub struct TypeFound(pub Piece);
impl Answer for TypeFound { const NAME: &'static str = "TypeFound"; }
pub fn type_found(ask: Ask, term: Piece, context: Piece) -> Got<Piece> { Ok(ask.the::<TypeFound>((term, context))?.0) }

/// The type of a call, by the type of what is called.
#[derive(Clone)] pub struct TypeOfCall(pub Piece);
impl Answer for TypeOfCall { const NAME: &'static str = "TypeOfCall"; }
/// The type of the first and of the second of a term, by the type of the term.
#[derive(Clone)] pub struct TypeOfFirst(pub Piece);
impl Answer for TypeOfFirst { const NAME: &'static str = "TypeOfFirst"; }
#[derive(Clone)] pub struct TypeOfSecond(pub Piece);
impl Answer for TypeOfSecond { const NAME: &'static str = "TypeOfSecond"; }

/// How many of the binders around a term it reads: none where it is
/// closed, and then its value is the same in every environment.
#[derive(Clone, Copy)] pub struct Reads(pub u32);
impl Answer for Reads { const NAME: &'static str = "Reads"; const COVERS: &'static [Cover] = &[Cover::Each(Class::Term)]; }
/// The most of the binders around some terms that one of them reads,
/// with `inside` binders of their own around them.
pub fn reads(ask: Ask, terms: &[Piece], inside: u32) -> Got<Reads> {
    let mut most = 0;
    for term in terms {
        most = most.max(ask.the::<Reads>(*term)?.0.saturating_sub(inside));
    }
    Ok(Reads(most))
}

// ------------------------------------------------ binding: shared pieces
/// The environment with no value.
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Nothing;
/// An environment with one value more.
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Binding { pub value: Piece, pub rest: Piece }
/// How many binders are around.
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Depth(pub u32);
/// Where a term is typed: the value and the type of each binder around.
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Context { pub environment: Piece, pub types: Piece, pub depth: u32 }
/// The parameter of a binder, which stands for any value: by the
/// number of binders around its binder.
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Parameter(pub u32);
/// What waits on a parameter: the parameter and what was done to it.
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Waiting { pub on: Piece, pub uses: Piece }
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Uses { pub last: Piece, pub before: Piece }
kinds!(Other: Nothing, Binding, Depth, Context, Parameter, Uses);
kinds!(Value: Waiting);

/// The parameter of the binder under `depth` binders, as a value.
pub fn parameter(ask: Ask, depth: u32) -> Piece {
    ask.make(Waiting { on: ask.make(Parameter(depth)), uses: ask.make(Nothing) })
}
/// A parameter of a type, and the context inside its binder.
pub fn inside(ask: Ask, context: &Context, type_: Piece) -> (Piece, Piece) {
    let parameter = parameter(ask, context.depth);
    let inside = ask.make(Context {
        environment: ask.make(Binding { value: parameter, rest: context.environment }),
        types: ask.make(Binding { value: type_, rest: context.types }),
        depth: context.depth + 1,
    });
    (parameter, inside)
}
/// What a binder holds: the term inside it, and the environment the
/// term reads, which is none where it reads none.
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Held { pub term: Piece, pub environment: Piece }
pub fn held(ask: Ask, term: Piece, environment: Piece) -> Got<Held> {
    let environment = if reads(ask, &[term], 1)?.0 == 0 { ask.make(Nothing) } else { environment };
    Ok(Held { term, environment })
}
/// The value of what a binder holds, given the value of its parameter.
pub fn given(ask: Ask, held: &Held, parameter: Piece) -> Got<Piece> {
    let environment = if reads(ask, &[held.term], 0)?.0 == 0 {
        ask.make(Nothing)
    } else {
        ask.make(Binding { value: parameter, rest: held.environment })
    };
    value(ask, held.term, environment)
}

pub mod variables {
    use super::*;
    /// A variable, by the number of binders between it and its own.
    pub struct Variable { pub binders_between: u32 }
    kinds!(Term: Variable);

    fn bound<'e>(ask: Ask<'e>, mut list: &'e Binding, steps: u32) -> Got<Piece> {
        for _ in 0..steps {
            list = ask.get::<Binding>(list.rest).ok_or(Stop::Wrong("a variable no binder binds"))?;
        }
        Ok(list.value)
    }
    fn value_of_variable(variable: &Variable, environment: &Binding, ask: Ask) -> Got<Value> {
        Ok(Value(bound(ask, environment, variable.binders_between)?))
    }
    fn type_of_variable(variable: &Variable, context: &Context, ask: Ask) -> Got<TypeFound> {
        let types = ask.get::<Binding>(context.types).ok_or(Stop::Wrong("a variable no binder binds"))?;
        Ok(TypeFound(bound(ask, types, variable.binders_between)?))
    }
    fn variable_reads(variable: &Variable) -> Reads { Reads(variable.binders_between + 1) }

    fn same_parameter(left: &Parameter, right: &Parameter, _: &Depth) -> Same { if left.0 == right.0 { Same::Yes } else { Same::No } }
    fn same_waiting(left: &Waiting, right: &Waiting, depth: &Entry<Depth>, ask: Ask) -> Got<Same> {
        all_same(ask, &[(left.on, right.on), (left.uses, right.uses)], depth.piece)
    }
    fn same_uses(left: &Uses, right: &Uses, depth: &Entry<Depth>, ask: Ask) -> Got<Same> {
        all_same(ask, &[(left.last, right.last), (left.before, right.before)], depth.piece)
    }
    fn same_nothing(_: &Nothing, _: &Nothing, _: &Depth) -> Same { Same::Yes }
    /// Two known pieces no rule compares are of two kinds: not the same.
    fn apart(_: &Known, _: &Known, _: &Depth) -> Same { Same::No }

    pub fn rules() -> Set {
        set((value_of_variable, type_of_variable, variable_reads, same_parameter, same_waiting, same_uses, same_nothing, apart))
    }
}

pub mod functions {
    use super::*;
    pub struct Function { pub body: Piece }
    pub struct Call { pub function: Piece, pub argument: Piece }
    pub struct FunctionType { pub parameter: Piece, pub result: Piece }
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct FunctionValue { pub body: Held }
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct FunctionTypeValue { pub parameter: Piece, pub result: Held }
    /// A use of what waits: it was given an argument.
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct Given { pub argument: Piece }
    kinds!(Term: Function, Call, FunctionType);
    kinds!(Value: FunctionValue, FunctionTypeValue);
    kinds!(Other: Given);

    fn function_reads(function: &Function, ask: Ask) -> Got<Reads> { reads(ask, &[function.body], 1) }
    fn call_reads(call: &Call, ask: Ask) -> Got<Reads> { reads(ask, &[call.function, call.argument], 0) }
    fn function_type_reads(type_: &FunctionType, ask: Ask) -> Got<Reads> {
        Ok(Reads(reads(ask, &[type_.parameter], 0)?.0.max(reads(ask, &[type_.result], 1)?.0)))
    }

    fn value_of_function(function: &Function, environment: &Piece, ask: Ask) -> Got<Value> {
        Ok(Value(ask.make(FunctionValue { body: held(ask, function.body, *environment)? })))
    }
    fn value_of_function_type(type_: &FunctionType, environment: &Piece, ask: Ask) -> Got<Value> {
        let parameter = value(ask, type_.parameter, *environment)?;
        Ok(Value(ask.make(FunctionTypeValue { parameter, result: held(ask, type_.result, *environment)? })))
    }
    fn value_of_call(call: &Call, environment: &Piece, ask: Ask) -> Got<Value> {
        let function = value(ask, call.function, *environment)?;
        let argument = value(ask, call.argument, *environment)?;
        Ok(Value(applied(ask, function, argument)?))
    }

    // a use meets a making: the function is given its argument
    fn function_applied(function: &FunctionValue, argument: &Piece, ask: Ask) -> Got<Applied> {
        Ok(Applied(given(ask, &function.body, *argument)?))
    }
    // a use meets what waits: it waits too
    fn waiting_applied(function: &Waiting, argument: &Piece, ask: Ask) -> Applied {
        let uses = ask.make(Uses { last: ask.make(Given { argument: *argument }), before: function.uses });
        Applied(ask.make(Waiting { on: function.on, uses }))
    }

    fn same_given(left: &Given, right: &Given, depth: &Entry<Depth>, ask: Ask) -> Got<Same> {
        same(ask, left.argument, right.argument, depth.piece)
    }
    /// A parameter for the binders of two things compared, and the depth inside them.
    fn under(ask: Ask, depth: &Depth) -> (Piece, Piece) { (parameter(ask, depth.0), ask.make(Depth(depth.0 + 1))) }
    fn same_function(left: &FunctionValue, right: &FunctionValue, depth: &Depth, ask: Ask) -> Got<Same> {
        let (parameter, inside) = under(ask, depth);
        same(ask, given(ask, &left.body, parameter)?, given(ask, &right.body, parameter)?, inside)
    }
    // a function is the same as what waits where, given one parameter, both are
    fn same_function_and_waiting(left: &FunctionValue, right: &Entry<Waiting>, depth: &Depth, ask: Ask) -> Got<Same> {
        let (parameter, inside) = under(ask, depth);
        same(ask, given(ask, &left.body, parameter)?, applied(ask, right.piece, parameter)?, inside)
    }
    fn same_waiting_and_function(left: &Entry<Waiting>, right: &FunctionValue, depth: &Depth, ask: Ask) -> Got<Same> {
        let (parameter, inside) = under(ask, depth);
        same(ask, applied(ask, left.piece, parameter)?, given(ask, &right.body, parameter)?, inside)
    }
    fn same_function_type(left: &FunctionTypeValue, right: &FunctionTypeValue, depth: &Entry<Depth>, ask: Ask) -> Got<Same> {
        if same(ask, left.parameter, right.parameter, depth.piece)? == Same::No {
            return Ok(Same::No);
        }
        let (parameter, inside) = under(ask, depth);
        same(ask, given(ask, &left.result, parameter)?, given(ask, &right.result, parameter)?, inside)
    }

    fn check_function(function: &Function, wanted: &FunctionTypeValue, context: &Context, ask: Ask) -> Got<Checked> {
        let (parameter, inside) = inside(ask, context, wanted.parameter);
        checked(ask, function.body, given(ask, &wanted.result, parameter)?, inside)
    }
    fn type_of_function_type(type_: &FunctionType, context: &Entry<Context>, ask: Ask) -> Got<TypeFound> {
        let sort = ask.make(crate::language::sorts::SortValue);
        checked(ask, type_.parameter, sort, context.piece)?;
        let parameter = value(ask, type_.parameter, context.environment)?;
        let (_, inside) = inside(ask, context, parameter);
        checked(ask, type_.result, sort, inside)?;
        Ok(TypeFound(sort))
    }
    fn type_of_call(call: &Call, context: &Entry<Context>, ask: Ask) -> Got<TypeFound> {
        let function = type_found(ask, call.function, context.piece)?;
        Ok(TypeFound(ask.the::<TypeOfCall>((function, call.argument, context.piece))?.0))
    }
    // what is called is of a function type: no rule looks whether it is
    fn type_of_call_of_function(function: &FunctionTypeValue, argument: &Piece, context: &Entry<Context>, ask: Ask) -> Got<TypeOfCall> {
        checked(ask, *argument, function.parameter, context.piece)?;
        let argument = value(ask, *argument, context.environment)?;
        Ok(TypeOfCall(given(ask, &function.result, argument)?))
    }

    pub fn rules() -> Set {
        set((
            set((function_reads, call_reads, function_type_reads)),
            set((value_of_function, value_of_function_type, value_of_call, function_applied, waiting_applied)),
            set((same_given, same_function, same_function_and_waiting, same_waiting_and_function, same_function_type)),
            set((check_function, type_of_function_type, type_of_call, type_of_call_of_function)),
        ))
    }
}

pub mod pairs {
    use super::*;
    pub struct Pair { pub first: Piece, pub second: Piece }
    /// The type of a pair: the type of its second may read the first.
    pub struct PairType { pub first: Piece, pub second: Piece }
    pub struct TakeFirst { pub of: Piece }
    pub struct TakeSecond { pub of: Piece }
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct PairValue { pub first: Piece, pub second: Piece }
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct PairTypeValue { pub first: Piece, pub second: Held }
    /// Two uses of what waits: its first was taken, its second was taken.
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct FirstTaken;
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct SecondTaken;
    kinds!(Term: Pair, PairType, TakeFirst, TakeSecond);
    kinds!(Value: PairValue, PairTypeValue);
    kinds!(Other: FirstTaken, SecondTaken);

    fn pair_reads(pair: &Pair, ask: Ask) -> Got<Reads> { reads(ask, &[pair.first, pair.second], 0) }
    fn pair_type_reads(type_: &PairType, ask: Ask) -> Got<Reads> {
        Ok(Reads(reads(ask, &[type_.first], 0)?.0.max(reads(ask, &[type_.second], 1)?.0)))
    }
    fn take_first_reads(take: &TakeFirst, ask: Ask) -> Got<Reads> { reads(ask, &[take.of], 0) }
    fn take_second_reads(take: &TakeSecond, ask: Ask) -> Got<Reads> { reads(ask, &[take.of], 0) }

    fn value_of_pair(pair: &Pair, environment: &Piece, ask: Ask) -> Got<Value> {
        let first = value(ask, pair.first, *environment)?;
        let second = value(ask, pair.second, *environment)?;
        Ok(Value(ask.make(PairValue { first, second })))
    }
    fn value_of_pair_type(type_: &PairType, environment: &Piece, ask: Ask) -> Got<Value> {
        let first = value(ask, type_.first, *environment)?;
        Ok(Value(ask.make(PairTypeValue { first, second: held(ask, type_.second, *environment)? })))
    }
    fn value_of_take_first(take: &TakeFirst, environment: &Piece, ask: Ask) -> Got<Value> {
        Ok(Value(ask.the::<FirstOf>(value(ask, take.of, *environment)?)?.0))
    }
    fn value_of_take_second(take: &TakeSecond, environment: &Piece, ask: Ask) -> Got<Value> {
        Ok(Value(ask.the::<SecondOf>(value(ask, take.of, *environment)?)?.0))
    }

    // a use meets a making: the pair gives its part
    fn first_of_pair(pair: &PairValue) -> FirstOf { FirstOf(pair.first) }
    fn second_of_pair(pair: &PairValue) -> SecondOf { SecondOf(pair.second) }
    // a use meets what waits: it waits too
    fn used(ask: Ask, waiting: &Waiting, last: Piece) -> Piece {
        ask.make(Waiting { on: waiting.on, uses: ask.make(Uses { last, before: waiting.uses }) })
    }
    fn first_of_waiting(waiting: &Waiting, ask: Ask) -> FirstOf { FirstOf(used(ask, waiting, ask.make(FirstTaken))) }
    fn second_of_waiting(waiting: &Waiting, ask: Ask) -> SecondOf { SecondOf(used(ask, waiting, ask.make(SecondTaken))) }

    fn same_first_taken(_: &FirstTaken, _: &FirstTaken, _: &Depth) -> Same { Same::Yes }
    fn same_second_taken(_: &SecondTaken, _: &SecondTaken, _: &Depth) -> Same { Same::Yes }
    fn same_pair(left: &PairValue, right: &PairValue, depth: &Entry<Depth>, ask: Ask) -> Got<Same> {
        all_same(ask, &[(left.first, right.first), (left.second, right.second)], depth.piece)
    }
    fn same_pair_type(left: &PairTypeValue, right: &PairTypeValue, depth: &Entry<Depth>, ask: Ask) -> Got<Same> {
        if same(ask, left.first, right.first, depth.piece)? == Same::No {
            return Ok(Same::No);
        }
        let parameter = parameter(ask, depth.0);
        same(ask, given(ask, &left.second, parameter)?, given(ask, &right.second, parameter)?, ask.make(Depth(depth.0 + 1)))
    }

    // the type of the second depends on the value of the first
    fn check_pair(pair: &Pair, wanted: &PairTypeValue, context: &Entry<Context>, ask: Ask) -> Got<Checked> {
        checked(ask, pair.first, wanted.first, context.piece)?;
        let first = value(ask, pair.first, context.environment)?;
        checked(ask, pair.second, given(ask, &wanted.second, first)?, context.piece)
    }
    fn type_of_pair_type(type_: &PairType, context: &Entry<Context>, ask: Ask) -> Got<TypeFound> {
        let sort = ask.make(crate::language::sorts::SortValue);
        checked(ask, type_.first, sort, context.piece)?;
        let first = value(ask, type_.first, context.environment)?;
        let (_, inside) = inside(ask, context, first);
        checked(ask, type_.second, sort, inside)?;
        Ok(TypeFound(sort))
    }
    fn type_of_take_first(take: &TakeFirst, context: &Entry<Context>, ask: Ask) -> Got<TypeFound> {
        let of = type_found(ask, take.of, context.piece)?;
        Ok(TypeFound(ask.the::<TypeOfFirst>(of)?.0))
    }
    fn type_of_take_second(take: &TakeSecond, context: &Entry<Context>, ask: Ask) -> Got<TypeFound> {
        let of = type_found(ask, take.of, context.piece)?;
        Ok(TypeFound(ask.the::<TypeOfSecond>((of, take.of, context.piece))?.0))
    }
    fn type_of_first(of: &PairTypeValue) -> TypeOfFirst { TypeOfFirst(of.first) }
    fn type_of_second(of: &PairTypeValue, pair: &Piece, context: &Context, ask: Ask) -> Got<TypeOfSecond> {
        let first = ask.the::<FirstOf>(value(ask, *pair, context.environment)?)?.0;
        Ok(TypeOfSecond(given(ask, &of.second, first)?))
    }

    pub fn rules() -> Set {
        set((
            set((pair_reads, pair_type_reads, take_first_reads, take_second_reads)),
            set((value_of_pair, value_of_pair_type, value_of_take_first, value_of_take_second)),
            set((first_of_pair, second_of_pair, first_of_waiting, second_of_waiting)),
            set((same_first_taken, same_second_taken, same_pair, same_pair_type)),
            set((check_pair, type_of_pair_type, type_of_take_first, type_of_take_second, type_of_first, type_of_second)),
        ))
    }
}

pub mod numbers {
    use super::*;
    pub struct Number { pub value: u64 }
    pub struct NaturalType;
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct NumberValue { pub value: u64 }
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct NaturalTypeValue;
    kinds!(Term: Number, NaturalType);
    kinds!(Value: NumberValue, NaturalTypeValue);

    fn number_reads(_: &Number) -> Reads { Reads(0) }
    fn natural_type_reads(_: &NaturalType) -> Reads { Reads(0) }
    fn value_of_number(number: &Number, _: &Piece, ask: Ask) -> Value { Value(ask.make(NumberValue { value: number.value })) }
    fn value_of_natural_type(_: &NaturalType, _: &Piece, ask: Ask) -> Value { Value(ask.make(NaturalTypeValue)) }
    fn same_number(left: &NumberValue, right: &NumberValue, _: &Depth) -> Same { if left.value == right.value { Same::Yes } else { Same::No } }
    fn same_natural_type(_: &NaturalTypeValue, _: &NaturalTypeValue, _: &Depth) -> Same { Same::Yes }
    fn type_of_number(_: &Number, _: &Context, ask: Ask) -> TypeFound { TypeFound(ask.make(NaturalTypeValue)) }
    fn type_of_natural_type(_: &NaturalType, _: &Context, ask: Ask) -> TypeFound { TypeFound(ask.make(crate::language::sorts::SortValue)) }

    pub fn rules() -> Set {
        set((number_reads, natural_type_reads, value_of_number, value_of_natural_type, same_number, same_natural_type, type_of_number, type_of_natural_type))
    }
}

pub mod sorts {
    use super::*;
    /// The type of types.
    pub struct Sort;
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct SortValue;
    kinds!(Term: Sort);
    kinds!(Value: SortValue);

    fn sort_reads(_: &Sort) -> Reads { Reads(0) }
    fn value_of_sort(_: &Sort, _: &Piece, ask: Ask) -> Value { Value(ask.make(SortValue)) }
    fn same_sort(_: &SortValue, _: &SortValue, _: &Depth) -> Same { Same::Yes }
    fn type_of_sort(_: &Sort, _: &Context, ask: Ask) -> TypeFound { TypeFound(ask.make(SortValue)) }

    pub fn rules() -> Set { set((sort_reads, value_of_sort, same_sort, type_of_sort)) }
}

pub mod stated {
    use super::*;
    /// A term with the type it is stated to have.
    pub struct Stated { pub term: Piece, pub type_: Piece }
    kinds!(Term: Stated);

    fn stated_reads(stated: &Stated, ask: Ask) -> Got<Reads> { reads(ask, &[stated.term, stated.type_], 0) }
    fn value_of_stated(stated: &Stated, environment: &Piece, ask: Ask) -> Got<Value> { ask.the((stated.term, *environment)) }
    fn type_of_stated(stated: &Stated, context: &Entry<Context>, ask: Ask) -> Got<TypeFound> {
        checked(ask, stated.type_, ask.make(crate::language::sorts::SortValue), context.piece)?;
        let type_ = value(ask, stated.type_, context.environment)?;
        checked(ask, stated.term, type_, context.piece)?;
        Ok(TypeFound(type_))
    }
    /// A term no rule checks against the type expected: its type is
    /// found, and is the type expected.
    fn check_by_the_type_found(term: &Piece, wanted: &Known, context: &Entry<Context>, ask: Ask) -> Got<Checked> {
        let found = type_found(ask, *term, context.piece)?;
        match same(ask, found, wanted.0, ask.make(Depth(context.depth)))? {
            Same::Yes => Ok(Checked),
            Same::No => Err(Stop::Wrong("the type found is not the type expected")),
        }
    }

    pub fn rules() -> Set { set((stated_reads, value_of_stated, type_of_stated, check_by_the_type_found)) }
}

pub mod holes {
    use super::*;
    /// A `_` of the source: the unknown it stands for.
    pub struct Hole { pub unknown: Piece }
    kinds!(Term: Hole);

    fn hole_reads(_: &Hole) -> Reads { Reads(0) }
    fn value_of_hole(hole: &Hole, _: &Piece) -> Value { Value(hole.unknown) }
    fn check_hole(_: &Hole, _: &Known, _: &Context) -> Checked { Checked }
    // an unknown is the same as a value where it is solved to it
    fn same_unknown_and_any(unknown: &Unknown, other: &Piece, _: &Depth, ask: Ask) -> Same {
        if ask.get::<Unknown>(*other).is_none_or(|other| other.0 != unknown.0) {
            ask.solve(unknown, *other);
        }
        Same::Yes
    }
    fn same_known_and_unknown(other: &Known, unknown: &Unknown, _: &Depth, ask: Ask) -> Same {
        ask.solve(unknown, other.0);
        Same::Yes
    }

    pub fn rules() -> Set { set((hole_reads, value_of_hole, check_hole, same_unknown_and_any, same_known_and_unknown)) }
}

/// An analysis, added beside the constructs: it names none of them but
/// by the parts each has.
pub mod size {
    use super::*;
    use super::functions::{Call, Function, FunctionType};
    use super::pairs::{Pair, PairType, TakeFirst, TakeSecond};
    use super::stated::Stated;
    #[derive(Clone)] pub struct Parts(pub Vec<Piece>);
    impl Answer for Parts { const NAME: &'static str = "Parts"; const COVERS: &'static [Cover] = &[Cover::Each(Class::Term)]; }
    #[derive(Clone, Debug)] pub struct Size(pub u64);
    impl Answer for Size { const NAME: &'static str = "Size"; }

    fn parts_of_function(function: &Function) -> Parts { Parts(vec![function.body]) }
    fn parts_of_call(call: &Call) -> Parts { Parts(vec![call.function, call.argument]) }
    fn parts_of_function_type(type_: &FunctionType) -> Parts { Parts(vec![type_.parameter, type_.result]) }
    fn parts_of_pair(pair: &Pair) -> Parts { Parts(vec![pair.first, pair.second]) }
    fn parts_of_pair_type(type_: &PairType) -> Parts { Parts(vec![type_.first, type_.second]) }
    fn parts_of_take_first(take: &TakeFirst) -> Parts { Parts(vec![take.of]) }
    fn parts_of_take_second(take: &TakeSecond) -> Parts { Parts(vec![take.of]) }
    fn parts_of_stated(stated: &Stated) -> Parts { Parts(vec![stated.term, stated.type_]) }
    fn no_parts(_: &Known) -> Parts { Parts(Vec::new()) }
    fn size(term: &Known, ask: Ask) -> Got<Size> {
        let mut size = 1;
        for part in ask.the::<Parts>(term.0)?.0 {
            size += ask.the::<Size>(part)?.0;
        }
        Ok(Size(size))
    }

    pub fn rules() -> Set {
        set((
            set((parts_of_function, parts_of_call, parts_of_function_type, parts_of_pair, parts_of_pair_type)),
            set((parts_of_take_first, parts_of_take_second, parts_of_stated, no_parts, size)),
        ))
    }
}

pub fn rules() -> Set {
    set((variables::rules(), functions::rules(), pairs::rules(), numbers::rules(), sorts::rules(), stated::rules(), holes::rules()))
}
