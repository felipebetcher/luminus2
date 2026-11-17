//! The law: the terms of a finished program, and what a valid one is.
//! Its three questions are what a term computes to (`Value`), whether
//! two values are the same (`Same`), and whether a term has a type
//! (`Check`, `TypeOf`); the others are parts of those. Each construct
//! is a block of functions, and none names a function of another.
//!
//! A construct has what is written of it in a term (`Pair`) and what it
//! is once computed (`PairValue`): two kinds of piece.

use crate::engine::*;
use crate::question;
use std::rc::Rc;

macro_rules! kinds {
    ($class:ident: $($name:ident),*) => { $(impl Kind for $name { const NAME: &'static str = stringify!($name); const CLASS: Class = Class::$class; })* };
}
pub(crate) use kinds;

// ------------------------------------------------ what the law is asked
question!(/// What a term computes to in an environment.
    Value<T, E> { term: T, environment: E } -> Piece, const COVERS: &'static [Cover] = &[Cover::Each(Class::Term)];);
question!(/// A function value given an argument.
    Applied<F, A> { function: F, argument: A } -> Piece);
question!(/// The first of a pair value.
    FirstOf<P> { pair: P } -> Piece);
question!(/// The second of a pair value.
    SecondOf<P> { pair: P } -> Piece);
question!(/// A number value taken apart by the branches of a match.
    Matched<N, B, E> { number: N, branches: B, environment: E } -> Piece);

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Verdict { Same, Different }
question!(/// Whether two values are the same, under a number of binders.
    Same<L, R, D> { left: L, right: R, depth: D } -> Verdict, const COVERS: &'static [Cover] = &[Cover::Pair(Class::Value)];);

question!(/// Whether a term has a type, in a context.
    Check<T, E, C> { term: T, expected: E, context: C } -> ());
question!(/// The type of a term, in a context.
    TypeOf<T, C> { term: T, context: C } -> Piece);
question!(/// The type of a call, by the type of what is called.
    TypeOfCall<F, A, C> { function_type: F, argument: A, context: C } -> Piece);
question!(/// The type of the first of a term, by the type of the term.
    TypeOfFirst<P> { pair_type: P } -> Piece);
question!(/// The type of the second of a term, by the type of the term.
    TypeOfSecond<P, T, C> { pair_type: P, pair: T, context: C } -> Piece);

question!(/// How many of the binders around a term it reads.
    Reads<T> { term: T } -> u32, const COVERS: &'static [Cover] = &[Cover::Each(Class::Term)];);
question!(/// The parts of a term, with how each stands in it.
    Parts<T> { term: T } -> Rc<Vec<Part>>, const COVERS: &'static [Cover] = &[Cover::Each(Class::Term)];);
question!(/// The same term with other parts.
    WithParts<T, L> { term: T, parts: L } -> Piece);
question!(/// The term a value is written back as, under a number of binders.
    Quote<V, D> { value: V, depth: D } -> Piece);
question!(/// A term with one more thing done to it, as a term.
    QuoteStep<S, T, D> { step: S, of: T, depth: D } -> Piece);
question!(/// The variable a term is, where it is one.
    AsVariable<T> { term: T } -> Option<u32>);
question!(/// The definition a term mentions, where it mentions one.
    AsMention<T> { term: T } -> Option<Piece>);
question!(/// The function and the argument of a term, where it is a call.
    AsCall<T> { term: T } -> Option<(Piece, Piece)>);

/// How a binder holds its parameter.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Mark { Many, Once }
/// How a part stands in its term.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Role {
    /// It runs where the term runs.
    Runs,
    /// It runs where no other alternative of the term does.
    Alternative,
    /// It runs later, as often as what the term makes is used.
    Later,
    /// It never runs: it is a type.
    Type,
}
/// What a part binds around itself.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Bind {
    pub mark: Mark,
    /// The term its parameter is a smaller piece of.
    pub smaller_than: Option<Piece>,
}
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Part { pub term: Piece, pub role: Role, pub binds: Option<Bind> }
fn part(term: Piece, role: Role) -> Part { Part { term, role, binds: None } }
fn binding(term: Piece, role: Role, mark: Mark) -> Part { Part { term, role, binds: Some(Bind { mark, smaller_than: None }) } }

// ------------------------------------------------ binding: shared pieces
/// The environment with no value, and the list with no item.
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
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Waiting { pub on: Piece, pub steps: Piece }
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Steps { pub last: Piece, pub before: Piece }
/// Some pieces in an order.
#[derive(Clone, PartialEq, Eq, Hash)] pub struct List { pub items: Vec<Piece> }
kinds!(Other: Nothing, Binding, Depth, Context, Parameter, Steps, List);
kinds!(Value: Waiting);

/// The parameter of the binder under `depth` binders, as a value.
pub fn parameter(depth: u32) -> Piece {
    make(Waiting { on: make(Parameter(depth)), steps: make(Nothing) })
}
/// A parameter of a type, and the context inside its binder.
pub fn inside(context: &Context, type_: Piece) -> (Piece, Piece) {
    let parameter = parameter(context.depth);
    let inside = make(Context {
        environment: make(Binding { value: parameter, rest: context.environment }),
        types: make(Binding { value: type_, rest: context.types }),
        depth: context.depth + 1,
    });
    (parameter, inside)
}
/// The most of the binders around some terms that one of them reads,
/// with `inside` binders of their own around them.
pub fn most_read(terms: &[Piece], inside: u32) -> Got<u32> {
    let mut most = 0;
    for term in terms {
        most = most.max(ask(Reads { term: *term })?.saturating_sub(inside));
    }
    Ok(most)
}
/// What a binder holds: the term inside it, and the environment the
/// term reads, which is none where it reads none.
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Held { pub term: Piece, pub environment: Piece }
pub fn held(term: Piece, environment: Piece) -> Got<Held> {
    let environment = if most_read(&[term], 1)? == 0 { make(Nothing) } else { environment };
    Ok(Held { term, environment })
}
/// The value of what a binder holds, given the value of its parameter.
pub fn given(held: &Held, parameter: Piece) -> Got<Piece> {
    let environment = if most_read(&[held.term], 0)? == 0 {
        make(Nothing)
    } else {
        make(Binding { value: parameter, rest: held.environment })
    };
    ask(Value { term: held.term, environment })
}
/// Whether each pair is the same.
pub fn all_same(pairs: &[(Piece, Piece)], depth: Piece) -> Got<Verdict> {
    for (left, right) in pairs {
        if ask(Same { left: *left, right: *right, depth })? == Verdict::Different {
            return Ok(Verdict::Different);
        }
    }
    Ok(Verdict::Same)
}
/// The values of two binders compared: each given one parameter, and the depth inside.
fn under(depth: &Depth) -> (Piece, Piece) { (parameter(depth.0), make(Depth(depth.0 + 1))) }
fn item(parts: &List, at: usize) -> Got<Piece> { parts.items.get(at).copied().ok_or(Stop::Wrong("a term given too few parts")) }

pub mod variables {
    use super::*;
    /// A variable, by the number of binders between it and its own.
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct Variable { pub binders_between: u32 }
    kinds!(Term: Variable);

    fn bound(mut list: &Binding, steps: u32) -> Got<Piece> {
        for _ in 0..steps {
            list = seen::<Binding>(list.rest).ok_or(Stop::Wrong("a variable no binder binds"))?;
        }
        Ok(list.value)
    }
    fn value_of_variable(question: Value<&Variable, &Binding>) -> Got<Piece> { bound(question.environment, question.term.binders_between) }
    fn type_of_variable(question: TypeOf<&Variable, &Context>) -> Got<Piece> {
        let types = seen::<Binding>(question.context.types).ok_or(Stop::Wrong("a variable no binder binds"))?;
        bound(types, question.term.binders_between)
    }
    fn variable_reads(question: Reads<&Variable>) -> u32 { question.term.binders_between + 1 }
    fn is_variable(question: AsVariable<&Variable>) -> Option<u32> { Some(question.term.binders_between) }
    fn is_no_variable(_: AsVariable<Known>) -> Option<u32> { None }

    fn same_parameter(question: Same<&Parameter, &Parameter, Piece>) -> Verdict {
        if question.left.0 == question.right.0 { Verdict::Same } else { Verdict::Different }
    }
    fn same_waiting(question: Same<&Waiting, &Waiting, Piece>) -> Got<Verdict> {
        let (left, right) = (question.left, question.right);
        all_same(&[(left.on, right.on), (left.steps, right.steps)], question.depth)
    }
    fn same_steps(question: Same<&Steps, &Steps, Piece>) -> Got<Verdict> {
        let (left, right) = (question.left, question.right);
        all_same(&[(left.last, right.last), (left.before, right.before)], question.depth)
    }
    fn same_nothing(_: Same<&Nothing, &Nothing, Piece>) -> Verdict { Verdict::Same }
    /// Two known pieces no rule compares are of two kinds: different.
    fn different(_: Same<Known, Known, Piece>) -> Verdict { Verdict::Different }

    /// What waits is written back as its variable with each step done to it.
    fn quote_waiting(question: Quote<&Waiting, &Entry<Depth>>) -> Got<Piece> {
        let Some(on) = seen::<Parameter>(question.value.on) else { return Err(Stop::Wrong("what waits on no parameter")) };
        let variable = make(Variable { binders_between: question.depth.0 - on.0 - 1 });
        stepped(question.value.steps, variable, question.depth.piece)
    }
    fn stepped(steps: Piece, of: Piece, depth: Piece) -> Got<Piece> {
        match seen::<Steps>(steps) {
            None => Ok(of),
            Some(steps) => ask(QuoteStep { step: steps.last, of: stepped(steps.before, of, depth)?, depth }),
        }
    }
    /// A term with no parts of its own.
    fn no_parts(_: Parts<Known>) -> Rc<Vec<Part>> { Rc::new(Vec::new()) }
    fn with_no_parts(question: WithParts<Known, Known>) -> Piece { question.term.0 }

    pub fn rules() -> Set {
        set((
            set((value_of_variable, type_of_variable, variable_reads, is_variable, is_no_variable)),
            set((same_parameter, same_waiting, same_steps, same_nothing, different)),
            set((quote_waiting, no_parts, with_no_parts)),
        ))
    }
}

pub mod functions {
    use super::*;
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct Function { pub mark: Mark, pub body: Piece }
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct Call { pub function: Piece, pub argument: Piece }
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct FunctionType { pub mark: Mark, pub parameter: Piece, pub result: Piece }
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct FunctionValue { pub mark: Mark, pub body: Held }
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct FunctionTypeValue { pub mark: Mark, pub parameter: Piece, pub result: Held }
    /// A step of what waits: it was given an argument.
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct Given { pub argument: Piece }
    kinds!(Term: Function, Call, FunctionType);
    kinds!(Value: FunctionValue, FunctionTypeValue);
    kinds!(Other: Given);

    fn function_reads(question: Reads<&Function>) -> Got<u32> { most_read(&[question.term.body], 1) }
    fn call_reads(question: Reads<&Call>) -> Got<u32> { most_read(&[question.term.function, question.term.argument], 0) }
    fn function_type_reads(question: Reads<&FunctionType>) -> Got<u32> {
        Ok(most_read(&[question.term.parameter], 0)?.max(most_read(&[question.term.result], 1)?))
    }
    fn function_parts(question: Parts<&Function>) -> Rc<Vec<Part>> { Rc::new(vec![binding(question.term.body, Role::Later, question.term.mark)]) }
    fn call_parts(question: Parts<&Call>) -> Rc<Vec<Part>> { Rc::new(vec![part(question.term.function, Role::Runs), part(question.term.argument, Role::Runs)]) }
    fn function_type_parts(question: Parts<&FunctionType>) -> Rc<Vec<Part>> {
        Rc::new(vec![part(question.term.parameter, Role::Type), binding(question.term.result, Role::Type, question.term.mark)])
    }
    fn function_with_parts(question: WithParts<&Function, &List>) -> Got<Piece> {
        Ok(make(Function { mark: question.term.mark, body: item(question.parts, 0)? }))
    }
    fn call_with_parts(question: WithParts<&Call, &List>) -> Got<Piece> {
        Ok(make(Call { function: item(question.parts, 0)?, argument: item(question.parts, 1)? }))
    }
    fn function_type_with_parts(question: WithParts<&FunctionType, &List>) -> Got<Piece> {
        Ok(make(FunctionType { mark: question.term.mark, parameter: item(question.parts, 0)?, result: item(question.parts, 1)? }))
    }
    fn is_call(question: AsCall<&Call>) -> Option<(Piece, Piece)> { Some((question.term.function, question.term.argument)) }
    fn is_no_call(_: AsCall<Known>) -> Option<(Piece, Piece)> { None }

    fn value_of_function(question: Value<&Function, Piece>) -> Got<Piece> {
        Ok(make(FunctionValue { mark: question.term.mark, body: held(question.term.body, question.environment)? }))
    }
    fn value_of_function_type(question: Value<&FunctionType, Piece>) -> Got<Piece> {
        let parameter = ask(Value { term: question.term.parameter, environment: question.environment })?;
        Ok(make(FunctionTypeValue { mark: question.term.mark, parameter, result: held(question.term.result, question.environment)? }))
    }
    fn value_of_call(question: Value<&Call, Piece>) -> Got<Piece> {
        let function = ask(Value { term: question.term.function, environment: question.environment })?;
        let argument = ask(Value { term: question.term.argument, environment: question.environment })?;
        ask(Applied { function, argument })
    }
    // a use meets a making: the function is given its argument
    fn function_applied(question: Applied<&FunctionValue, Piece>) -> Got<Piece> { given(&question.function.body, question.argument) }
    // a use meets what waits: it waits too
    fn waiting_applied(question: Applied<&Waiting, Piece>) -> Piece {
        let steps = make(Steps { last: make(Given { argument: question.argument }), before: question.function.steps });
        make(Waiting { on: question.function.on, steps })
    }

    fn same_given(question: Same<&Given, &Given, Piece>) -> Got<Verdict> {
        ask(Same { left: question.left.argument, right: question.right.argument, depth: question.depth })
    }
    fn same_function(question: Same<&FunctionValue, &FunctionValue, &Depth>) -> Got<Verdict> {
        let (parameter, depth) = under(question.depth);
        ask(Same { left: given(&question.left.body, parameter)?, right: given(&question.right.body, parameter)?, depth })
    }
    // a function is the same as what waits where, given one parameter, both are
    fn same_function_and_waiting(question: Same<&FunctionValue, &Entry<Waiting>, &Depth>) -> Got<Verdict> {
        let (parameter, depth) = under(question.depth);
        let right = ask(Applied { function: question.right, argument: parameter })?;
        ask(Same { left: given(&question.left.body, parameter)?, right, depth })
    }
    fn same_waiting_and_function(question: Same<&Entry<Waiting>, &FunctionValue, &Depth>) -> Got<Verdict> {
        let (parameter, depth) = under(question.depth);
        let left = ask(Applied { function: question.left, argument: parameter })?;
        ask(Same { left, right: given(&question.right.body, parameter)?, depth })
    }
    fn same_function_type(question: Same<&FunctionTypeValue, &FunctionTypeValue, &Entry<Depth>>) -> Got<Verdict> {
        let (left, right) = (question.left, question.right);
        if left.mark != right.mark || ask(Same { left: left.parameter, right: right.parameter, depth: question.depth })? == Verdict::Different {
            return Ok(Verdict::Different);
        }
        let (parameter, depth) = under(question.depth);
        ask(Same { left: given(&left.result, parameter)?, right: given(&right.result, parameter)?, depth })
    }

    fn check_function(question: Check<&Function, &FunctionTypeValue, &Context>) -> Got<()> {
        if question.term.mark != question.expected.mark {
            return Err(Stop::Wrong("a function holds its parameter otherwise than its type says"));
        }
        let (parameter, context) = inside(question.context, question.expected.parameter);
        ask(Check { term: question.term.body, expected: given(&question.expected.result, parameter)?, context })
    }
    fn type_of_function_type(question: TypeOf<&FunctionType, &Entry<Context>>) -> Got<Piece> {
        let sort = make(crate::core::sorts::SortValue);
        ask(Check { term: question.term.parameter, expected: sort, context: question.context })?;
        let parameter = ask(Value { term: question.term.parameter, environment: question.context.environment })?;
        let (_, context) = inside(question.context, parameter);
        ask(Check { term: question.term.result, expected: sort, context })?;
        Ok(sort)
    }
    fn type_of_call(question: TypeOf<&Call, &Entry<Context>>) -> Got<Piece> {
        let function_type = ask(TypeOf { term: question.term.function, context: question.context })?;
        ask(TypeOfCall { function_type, argument: question.term.argument, context: question.context.piece })
    }
    // what is called is of a function type: no rule looks whether it is
    fn type_of_call_of_function(question: TypeOfCall<&FunctionTypeValue, Piece, &Entry<Context>>) -> Got<Piece> {
        ask(Check { term: question.argument, expected: question.function_type.parameter, context: question.context.piece })?;
        let argument = ask(Value { term: question.argument, environment: question.context.environment })?;
        given(&question.function_type.result, argument)
    }

    fn quote_function(question: Quote<&FunctionValue, &Depth>) -> Got<Piece> {
        let (parameter, depth) = under(question.depth);
        Ok(make(Function { mark: question.value.mark, body: ask(Quote { value: given(&question.value.body, parameter)?, depth })? }))
    }
    fn quote_function_type(question: Quote<&FunctionTypeValue, &Entry<Depth>>) -> Got<Piece> {
        let (parameter, depth) = under(question.depth);
        Ok(make(FunctionType {
            mark: question.value.mark,
            parameter: ask(Quote { value: question.value.parameter, depth: question.depth.piece })?,
            result: ask(Quote { value: given(&question.value.result, parameter)?, depth })?,
        }))
    }
    fn quote_given(question: QuoteStep<&Given, Piece, Piece>) -> Got<Piece> {
        Ok(make(Call { function: question.of, argument: ask(Quote { value: question.step.argument, depth: question.depth })? }))
    }

    pub fn rules() -> Set {
        set((
            set((function_reads, call_reads, function_type_reads, function_parts, call_parts, function_type_parts)),
            set((function_with_parts, call_with_parts, function_type_with_parts, is_call, is_no_call)),
            set((value_of_function, value_of_function_type, value_of_call, function_applied, waiting_applied)),
            set((same_given, same_function, same_function_and_waiting, same_waiting_and_function, same_function_type)),
            set((check_function, type_of_function_type, type_of_call, type_of_call_of_function)),
            set((quote_function, quote_function_type, quote_given)),
        ))
    }
}

pub mod pairs {
    use super::*;
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct Pair { pub first: Piece, pub second: Piece }
    /// The type of a pair: the type of its second may read the first.
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct PairType { pub first: Piece, pub second: Piece }
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct TakeFirst { pub of: Piece }
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct TakeSecond { pub of: Piece }
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct PairValue { pub first: Piece, pub second: Piece }
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct PairTypeValue { pub first: Piece, pub second: Held }
    /// Two steps of what waits: its first was taken, its second was taken.
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct FirstTaken;
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct SecondTaken;
    kinds!(Term: Pair, PairType, TakeFirst, TakeSecond);
    kinds!(Value: PairValue, PairTypeValue);
    kinds!(Other: FirstTaken, SecondTaken);

    fn pair_reads(question: Reads<&Pair>) -> Got<u32> { most_read(&[question.term.first, question.term.second], 0) }
    fn pair_type_reads(question: Reads<&PairType>) -> Got<u32> {
        Ok(most_read(&[question.term.first], 0)?.max(most_read(&[question.term.second], 1)?))
    }
    fn take_first_reads(question: Reads<&TakeFirst>) -> Got<u32> { most_read(&[question.term.of], 0) }
    fn take_second_reads(question: Reads<&TakeSecond>) -> Got<u32> { most_read(&[question.term.of], 0) }
    fn pair_parts(question: Parts<&Pair>) -> Rc<Vec<Part>> { Rc::new(vec![part(question.term.first, Role::Runs), part(question.term.second, Role::Runs)]) }
    fn pair_type_parts(question: Parts<&PairType>) -> Rc<Vec<Part>> {
        Rc::new(vec![part(question.term.first, Role::Type), binding(question.term.second, Role::Type, Mark::Many)])
    }
    fn take_first_parts(question: Parts<&TakeFirst>) -> Rc<Vec<Part>> { Rc::new(vec![part(question.term.of, Role::Runs)]) }
    fn take_second_parts(question: Parts<&TakeSecond>) -> Rc<Vec<Part>> { Rc::new(vec![part(question.term.of, Role::Runs)]) }
    fn pair_with_parts(question: WithParts<&Pair, &List>) -> Got<Piece> { Ok(make(Pair { first: item(question.parts, 0)?, second: item(question.parts, 1)? })) }
    fn pair_type_with_parts(question: WithParts<&PairType, &List>) -> Got<Piece> {
        Ok(make(PairType { first: item(question.parts, 0)?, second: item(question.parts, 1)? }))
    }
    fn take_first_with_parts(question: WithParts<&TakeFirst, &List>) -> Got<Piece> { Ok(make(TakeFirst { of: item(question.parts, 0)? })) }
    fn take_second_with_parts(question: WithParts<&TakeSecond, &List>) -> Got<Piece> { Ok(make(TakeSecond { of: item(question.parts, 0)? })) }

    fn value_of_pair(question: Value<&Pair, Piece>) -> Got<Piece> {
        let first = ask(Value { term: question.term.first, environment: question.environment })?;
        let second = ask(Value { term: question.term.second, environment: question.environment })?;
        Ok(make(PairValue { first, second }))
    }
    fn value_of_pair_type(question: Value<&PairType, Piece>) -> Got<Piece> {
        let first = ask(Value { term: question.term.first, environment: question.environment })?;
        Ok(make(PairTypeValue { first, second: held(question.term.second, question.environment)? }))
    }
    fn value_of_take_first(question: Value<&TakeFirst, Piece>) -> Got<Piece> {
        ask(FirstOf { pair: ask(Value { term: question.term.of, environment: question.environment })? })
    }
    fn value_of_take_second(question: Value<&TakeSecond, Piece>) -> Got<Piece> {
        ask(SecondOf { pair: ask(Value { term: question.term.of, environment: question.environment })? })
    }
    // a use meets a making: the pair gives its part
    fn first_of_pair(question: FirstOf<&PairValue>) -> Piece { question.pair.first }
    fn second_of_pair(question: SecondOf<&PairValue>) -> Piece { question.pair.second }
    // a use meets what waits: it waits too
    fn stepped(waiting: &Waiting, last: Piece) -> Piece {
        make(Waiting { on: waiting.on, steps: make(Steps { last, before: waiting.steps }) })
    }
    fn first_of_waiting(question: FirstOf<&Waiting>) -> Piece { stepped(question.pair, make(FirstTaken)) }
    fn second_of_waiting(question: SecondOf<&Waiting>) -> Piece { stepped(question.pair, make(SecondTaken)) }

    fn same_first_taken(_: Same<&FirstTaken, &FirstTaken, Piece>) -> Verdict { Verdict::Same }
    fn same_second_taken(_: Same<&SecondTaken, &SecondTaken, Piece>) -> Verdict { Verdict::Same }
    fn same_pair(question: Same<&PairValue, &PairValue, Piece>) -> Got<Verdict> {
        let (left, right) = (question.left, question.right);
        all_same(&[(left.first, right.first), (left.second, right.second)], question.depth)
    }
    fn same_pair_type(question: Same<&PairTypeValue, &PairTypeValue, &Entry<Depth>>) -> Got<Verdict> {
        let (left, right) = (question.left, question.right);
        if ask(Same { left: left.first, right: right.first, depth: question.depth })? == Verdict::Different {
            return Ok(Verdict::Different);
        }
        let (parameter, depth) = under(question.depth);
        ask(Same { left: given(&left.second, parameter)?, right: given(&right.second, parameter)?, depth })
    }

    // the type of the second depends on the value of the first
    fn check_pair(question: Check<&Pair, &PairTypeValue, &Entry<Context>>) -> Got<()> {
        let (pair, expected, context) = (question.term, question.expected, question.context);
        ask(Check { term: pair.first, expected: expected.first, context })?;
        let first = ask(Value { term: pair.first, environment: context.environment })?;
        ask(Check { term: pair.second, expected: given(&expected.second, first)?, context })
    }
    fn type_of_pair_type(question: TypeOf<&PairType, &Entry<Context>>) -> Got<Piece> {
        let sort = make(crate::core::sorts::SortValue);
        ask(Check { term: question.term.first, expected: sort, context: question.context })?;
        let first = ask(Value { term: question.term.first, environment: question.context.environment })?;
        let (_, context) = inside(question.context, first);
        ask(Check { term: question.term.second, expected: sort, context })?;
        Ok(sort)
    }
    fn type_of_take_first(question: TypeOf<&TakeFirst, Piece>) -> Got<Piece> {
        ask(TypeOfFirst { pair_type: ask(TypeOf { term: question.term.of, context: question.context })? })
    }
    fn type_of_take_second(question: TypeOf<&TakeSecond, Piece>) -> Got<Piece> {
        let pair_type = ask(TypeOf { term: question.term.of, context: question.context })?;
        ask(TypeOfSecond { pair_type, pair: question.term.of, context: question.context })
    }
    fn type_of_first(question: TypeOfFirst<&PairTypeValue>) -> Piece { question.pair_type.first }
    fn type_of_second(question: TypeOfSecond<&PairTypeValue, Piece, &Context>) -> Got<Piece> {
        let pair = ask(Value { term: question.pair, environment: question.context.environment })?;
        given(&question.pair_type.second, ask(FirstOf { pair })?)
    }

    fn quote_pair(question: Quote<&PairValue, Piece>) -> Got<Piece> {
        Ok(make(Pair {
            first: ask(Quote { value: question.value.first, depth: question.depth })?,
            second: ask(Quote { value: question.value.second, depth: question.depth })?,
        }))
    }
    fn quote_pair_type(question: Quote<&PairTypeValue, &Entry<Depth>>) -> Got<Piece> {
        let (parameter, depth) = under(question.depth);
        Ok(make(PairType {
            first: ask(Quote { value: question.value.first, depth: question.depth.piece })?,
            second: ask(Quote { value: given(&question.value.second, parameter)?, depth })?,
        }))
    }
    fn quote_first_taken(question: QuoteStep<&FirstTaken, Piece, Piece>) -> Piece { make(TakeFirst { of: question.of }) }
    fn quote_second_taken(question: QuoteStep<&SecondTaken, Piece, Piece>) -> Piece { make(TakeSecond { of: question.of }) }

    pub fn rules() -> Set {
        set((
            set((pair_reads, pair_type_reads, take_first_reads, take_second_reads)),
            set((pair_parts, pair_type_parts, take_first_parts, take_second_parts)),
            set((pair_with_parts, pair_type_with_parts, take_first_with_parts, take_second_with_parts)),
            set((value_of_pair, value_of_pair_type, value_of_take_first, value_of_take_second)),
            set((first_of_pair, second_of_pair, first_of_waiting, second_of_waiting)),
            set((same_first_taken, same_second_taken, same_pair, same_pair_type)),
            set((check_pair, type_of_pair_type, type_of_take_first, type_of_take_second, type_of_first, type_of_second)),
            set((quote_pair, quote_pair_type, quote_first_taken, quote_second_taken)),
        ))
    }
}

pub mod numbers {
    use super::*;
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct NaturalType;
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct Zero;
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct Successor { pub of: Piece }
    /// A number taken apart: what it gives where it is zero, and where
    /// it is the successor of a number, which its second branch binds.
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct MatchNumber { pub scrutinee: Piece, pub zero: Piece, pub successor: Piece }
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct NaturalTypeValue;
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct ZeroValue;
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct SuccessorValue { pub of: Piece }
    /// A step of what waits: it was taken apart by the branches of a match.
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct Matching { pub branches: Piece, pub environment: Piece }
    kinds!(Term: NaturalType, Zero, Successor, MatchNumber);
    kinds!(Value: NaturalTypeValue, ZeroValue, SuccessorValue);
    kinds!(Other: Matching);

    fn natural_type_reads(_: Reads<&NaturalType>) -> u32 { 0 }
    fn zero_reads(_: Reads<&Zero>) -> u32 { 0 }
    fn successor_reads(question: Reads<&Successor>) -> Got<u32> { most_read(&[question.term.of], 0) }
    fn match_reads(question: Reads<&MatchNumber>) -> Got<u32> {
        Ok(most_read(&[question.term.scrutinee, question.term.zero], 0)?.max(most_read(&[question.term.successor], 1)?))
    }
    fn successor_parts(question: Parts<&Successor>) -> Rc<Vec<Part>> { Rc::new(vec![part(question.term.of, Role::Runs)]) }
    fn match_parts(question: Parts<&MatchNumber>) -> Rc<Vec<Part>> {
        let smaller = Bind { mark: Mark::Many, smaller_than: Some(question.term.scrutinee) };
        Rc::new(vec![
            part(question.term.scrutinee, Role::Runs),
            part(question.term.zero, Role::Alternative),
            Part { term: question.term.successor, role: Role::Alternative, binds: Some(smaller) },
        ])
    }
    fn successor_with_parts(question: WithParts<&Successor, &List>) -> Got<Piece> { Ok(make(Successor { of: item(question.parts, 0)? })) }
    fn match_with_parts(question: WithParts<&MatchNumber, &List>) -> Got<Piece> {
        Ok(make(MatchNumber { scrutinee: item(question.parts, 0)?, zero: item(question.parts, 1)?, successor: item(question.parts, 2)? }))
    }

    fn value_of_natural_type(_: Value<&NaturalType, Piece>) -> Piece { make(NaturalTypeValue) }
    fn value_of_zero(_: Value<&Zero, Piece>) -> Piece { make(ZeroValue) }
    fn value_of_successor(question: Value<&Successor, Piece>) -> Got<Piece> {
        Ok(make(SuccessorValue { of: ask(Value { term: question.term.of, environment: question.environment })? }))
    }
    fn value_of_match(question: Value<&Entry<MatchNumber>, Piece>) -> Got<Piece> {
        let number = ask(Value { term: question.term.scrutinee, environment: question.environment })?;
        ask(Matched { number, branches: question.term, environment: question.environment })
    }
    // a use meets a making: the match takes its branch
    fn zero_matched(question: Matched<&ZeroValue, &MatchNumber, Piece>) -> Got<Piece> {
        ask(Value { term: question.branches.zero, environment: question.environment })
    }
    fn successor_matched(question: Matched<&SuccessorValue, &MatchNumber, Piece>) -> Got<Piece> {
        let environment = make(Binding { value: question.number.of, rest: question.environment });
        ask(Value { term: question.branches.successor, environment })
    }
    // a use meets what waits: it waits too
    fn waiting_matched(question: Matched<&Waiting, Piece, Piece>) -> Piece {
        let last = make(Matching { branches: question.branches, environment: question.environment });
        make(Waiting { on: question.number.on, steps: make(Steps { last, before: question.number.steps }) })
    }

    fn same_natural_type(_: Same<&NaturalTypeValue, &NaturalTypeValue, Piece>) -> Verdict { Verdict::Same }
    fn same_zero(_: Same<&ZeroValue, &ZeroValue, Piece>) -> Verdict { Verdict::Same }
    fn same_successor(question: Same<&SuccessorValue, &SuccessorValue, Piece>) -> Got<Verdict> {
        ask(Same { left: question.left.of, right: question.right.of, depth: question.depth })
    }
    // two matches that wait are the same where they are one match in one environment
    fn same_matching(question: Same<&Matching, &Matching, Piece>) -> Verdict {
        if question.left == question.right { Verdict::Same } else { Verdict::Different }
    }

    fn type_of_natural_type(_: TypeOf<&NaturalType, Piece>) -> Piece { make(crate::core::sorts::SortValue) }
    fn type_of_zero(_: TypeOf<&Zero, Piece>) -> Piece { make(NaturalTypeValue) }
    fn type_of_successor(question: TypeOf<&Successor, Piece>) -> Got<Piece> {
        ask(Check { term: question.term.of, expected: make(NaturalTypeValue), context: question.context })?;
        Ok(make(NaturalTypeValue))
    }
    fn check_match(question: Check<&MatchNumber, Known, &Entry<Context>>) -> Got<()> {
        let (branches, expected, context) = (question.term, question.expected, question.context);
        ask(Check { term: branches.scrutinee, expected: make(NaturalTypeValue), context })?;
        ask(Check { term: branches.zero, expected, context })?;
        let (_, context) = inside(context, make(NaturalTypeValue));
        ask(Check { term: branches.successor, expected, context })
    }

    fn quote_natural_type(_: Quote<&NaturalTypeValue, Piece>) -> Piece { make(NaturalType) }
    fn quote_zero(_: Quote<&ZeroValue, Piece>) -> Piece { make(Zero) }
    fn quote_successor(question: Quote<&SuccessorValue, Piece>) -> Got<Piece> {
        Ok(make(Successor { of: ask(Quote { value: question.value.of, depth: question.depth })? }))
    }

    pub fn rules() -> Set {
        set((
            set((natural_type_reads, zero_reads, successor_reads, match_reads, successor_parts, match_parts, successor_with_parts, match_with_parts)),
            set((value_of_natural_type, value_of_zero, value_of_successor, value_of_match, zero_matched, successor_matched, waiting_matched)),
            set((same_natural_type, same_zero, same_successor, same_matching)),
            set((type_of_natural_type, type_of_zero, type_of_successor, check_match)),
            set((quote_natural_type, quote_zero, quote_successor)),
        ))
    }
}

pub mod sorts {
    use super::*;
    /// The type of types.
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct Sort;
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct SortValue;
    kinds!(Term: Sort);
    kinds!(Value: SortValue);

    fn sort_reads(_: Reads<&Sort>) -> u32 { 0 }
    fn value_of_sort(_: Value<&Sort, Piece>) -> Piece { make(SortValue) }
    fn same_sort(_: Same<&SortValue, &SortValue, Piece>) -> Verdict { Verdict::Same }
    fn type_of_sort(_: TypeOf<&Sort, Piece>) -> Piece { make(SortValue) }
    fn quote_sort(_: Quote<&SortValue, Piece>) -> Piece { make(Sort) }

    pub fn rules() -> Set { set((sort_reads, value_of_sort, same_sort, type_of_sort, quote_sort)) }
}

pub mod stated {
    use super::*;
    /// A term with the type it is stated to have.
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct Stated { pub term: Piece, pub type_: Piece }
    kinds!(Term: Stated);

    fn stated_reads(question: Reads<&Stated>) -> Got<u32> { most_read(&[question.term.term, question.term.type_], 0) }
    fn stated_parts(question: Parts<&Stated>) -> Rc<Vec<Part>> { Rc::new(vec![part(question.term.term, Role::Runs), part(question.term.type_, Role::Type)]) }
    fn stated_with_parts(question: WithParts<&Stated, &List>) -> Got<Piece> {
        Ok(make(Stated { term: item(question.parts, 0)?, type_: item(question.parts, 1)? }))
    }
    fn value_of_stated(question: Value<&Stated, Piece>) -> Got<Piece> { ask(Value { term: question.term.term, environment: question.environment }) }
    fn type_of_stated(question: TypeOf<&Stated, &Entry<Context>>) -> Got<Piece> {
        let (stated, context) = (question.term, question.context);
        ask(Check { term: stated.type_, expected: make(crate::core::sorts::SortValue), context })?;
        let type_ = ask(Value { term: stated.type_, environment: context.environment })?;
        ask(Check { term: stated.term, expected: type_, context })?;
        Ok(type_)
    }
    /// A term no rule checks against the type expected: its type is
    /// found, and is the type expected.
    fn check_by_the_type_found(question: Check<Piece, Known, &Entry<Context>>) -> Got<()> {
        let found = ask(TypeOf { term: question.term, context: question.context })?;
        match ask(Same { left: found, right: question.expected, depth: make(Depth(question.context.depth)) })? {
            Verdict::Same => Ok(()),
            Verdict::Different => Err(Stop::Wrong("the type found is not the type expected")),
        }
    }

    pub fn rules() -> Set { set((stated_reads, stated_parts, stated_with_parts, value_of_stated, type_of_stated, check_by_the_type_found)) }
}

pub mod definitions {
    use super::*;
    /// A definition of a program: the type it states and its body.
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct Definition { pub name: &'static str, pub type_: Piece, pub body: Piece }
    /// A mention of a definition: of the unknown whoever loads the
    /// program says the definition of, so a body may mention its own.
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct Mention { pub definition: Piece }
    kinds!(Term: Mention);
    kinds!(Other: Definition);

    fn mention_reads(_: Reads<&Mention>) -> u32 { 0 }
    fn is_mention(question: AsMention<&Mention>) -> Got<Option<Piece>> { Ok(Some(defined(question.term.definition)?.piece)) }
    fn is_no_mention(_: AsMention<Known>) -> Option<Piece> { None }
    fn defined(definition: Piece) -> Got<&'static Entry<Definition>> {
        seen::<Definition>(definition).ok_or(Stop::Wrong("a mention of what is no definition"))
    }
    fn value_of_mention(question: Value<&Mention, Piece>) -> Got<Piece> {
        ask(Value { term: defined(question.term.definition)?.body, environment: make(Nothing) })
    }
    fn type_of_mention(question: TypeOf<&Mention, Piece>) -> Got<Piece> {
        ask(Value { term: defined(question.term.definition)?.type_, environment: make(Nothing) })
    }

    pub fn rules() -> Set { set((mention_reads, is_mention, is_no_mention, value_of_mention, type_of_mention)) }
}

pub mod holes {
    use super::*;
    /// What stands for a term not known yet: its unknown. The law
    /// computes through one, and types none: a program with a hole left
    /// is not valid.
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct Hole { pub unknown: Piece }
    kinds!(Term: Hole);

    fn hole_reads(_: Reads<&Hole>) -> u32 { 0 }
    fn value_of_hole(question: Value<&Hole, Piece>) -> Piece { question.term.unknown }

    pub fn rules() -> Set { set((hole_reads, value_of_hole)) }
}

pub fn rules() -> Set {
    set((variables::rules(), functions::rules(), pairs::rules(), numbers::rules(), sorts::rules(), stated::rules(), definitions::rules(), holes::rules()))
}
