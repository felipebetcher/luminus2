//! Extensions: what a person writes, turned into terms of the law.
//! Whatever a rule here does, what it wrote is a valid program only
//! where the law says so, so a wrong rule is refused, not trusted.

use crate::core::definitions::Mention;
use crate::core::functions::{Call, Function, FunctionTypeValue};
use crate::core::holes::Hole;
use crate::core::numbers::{NaturalType, NaturalTypeValue, Successor, Zero};
use crate::core::pairs::{Pair, PairTypeValue, PairValue};
use crate::core::sorts::{Sort, SortValue};
use crate::core::variables::Variable;
use crate::core::*;
use crate::engine::*;
use crate::question;

kinds!(Source: Name, Lambda, Apply, Number, Tuple, Blank, DefaultValue, Backwards);
kinds!(Other: Scope, Names, Globals);

question!(/// A piece of source written as a term, against the type expected of it, or `Nothing`.
    Write<S, E, C> { source: S, expected: E, scope: C } -> Written);
question!(/// An argument written against the type of what is called: its term, and the type of the call.
    WriteArgument<F, A, C> { function_type: F, argument: A, scope: C } -> Written);
question!(/// Whether two values are the same, solving unknowns to make them so.
    Unify<L, R, D> { left: L, right: R, depth: D } -> Verdict,
    const TRIED: bool = true; fn holds(answer: &Verdict) -> bool { *answer == Verdict::Same });
question!(/// A term of a type, found by the type alone.
    Default<T> { type_: T } -> Piece);
question!(/// A term with each hole written as what its unknown was solved to.
    Resolved<T, D> { term: T, depth: D } -> Piece);

/// What was written: the term, and its type.
#[derive(Clone, Copy)]
pub struct Written { pub term: Piece, pub type_: Piece }

/// Where source is written: the names around it, the definitions of
/// the program, and the context of the law there.
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Scope { pub names: Piece, pub globals: Piece, pub context: Piece }
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Names { pub text: &'static str, pub rest: Piece }
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Globals { pub text: &'static str, pub definition: Piece, pub rest: Piece }

fn context(scope: &Scope) -> Got<&'static Entry<Context>> { seen::<Context>(scope.context).ok_or(Stop::Wrong("a scope with no context")) }
/// What was written, where its type is the type expected.
fn fitting(written: Written, expected: Piece, scope: &Scope) -> Got<Written> {
    if seen::<Nothing>(expected).is_some() {
        return Ok(written);
    }
    match ask(Unify { left: written.type_, right: expected, depth: make(Depth(context(scope)?.depth)) })? {
        Verdict::Same => Ok(Written { term: written.term, type_: expected }),
        Verdict::Different => Err(Stop::Wrong("the type found is not the type expected")),
    }
}

// ------------------------------------------------ names
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Name { pub text: &'static str }
fn write_name(question: Write<&Name, Piece, &Scope>) -> Got<Written> {
    let (text, scope) = (question.source.text, question.scope);
    let (mut names, mut between) = (scope.names, 0);
    let mut term = None;
    while let Some(name) = seen::<Names>(names) {
        if name.text == text {
            term = Some(make(Variable { binders_between: between }));
            break;
        }
        (names, between) = (name.rest, between + 1);
    }
    let mut globals = scope.globals;
    while let (None, Some(global)) = (term, seen::<Globals>(globals)) {
        if global.text == text {
            term = Some(make(Mention { definition: global.definition }));
        }
        globals = global.rest;
    }
    let term = match (term, text) {
        (Some(term), _) => term,
        (None, "Natural") => make(NaturalType),
        (None, "Type") => make(Sort),
        (None, "zero") => make(Zero),
        (None, _) => return Err(Stop::Wrong("a name nothing gives a meaning")),
    };
    let type_ = ask(TypeOf { term, context: scope.context })?;
    fitting(Written { term, type_ }, question.expected, scope)
}

// ------------------------------------------------ functions
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Lambda { pub parameter: &'static str, pub once: bool, pub body: Piece }
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Apply { pub function: Piece, pub argument: Piece }
fn write_lambda(question: Write<&Lambda, &Entry<FunctionTypeValue>, &Scope>) -> Got<Written> {
    let (lambda, expected, scope) = (question.source, question.expected, question.scope);
    let mark = if lambda.once { Mark::Once } else { Mark::Many };
    let (parameter, context) = inside(context(scope)?, expected.parameter);
    let scope = make(Scope { names: make(Names { text: lambda.parameter, rest: scope.names }), globals: scope.globals, context });
    let body = ask(Write { source: lambda.body, expected: given(&expected.result, parameter)?, scope })?;
    Ok(Written { term: make(Function { mark, body: body.term }), type_: expected.piece })
}
fn write_apply(question: Write<&Apply, Piece, &Entry<Scope>>) -> Got<Written> {
    let function = ask(Write { source: question.source.function, expected: make(Nothing), scope: question.scope })?;
    let argument = ask(WriteArgument { function_type: function.type_, argument: question.source.argument, scope: question.scope.piece })?;
    let call = make(Call { function: function.term, argument: argument.term });
    fitting(Written { term: call, type_: argument.type_ }, question.expected, question.scope)
}
// what is called is of a function type: where its type is not known yet, this waits
fn write_argument(question: WriteArgument<&FunctionTypeValue, Piece, &Entry<Scope>>) -> Got<Written> {
    let argument = ask(Write { source: question.argument, expected: question.function_type.parameter, scope: question.scope })?;
    let value = ask(Value { term: argument.term, environment: context(question.scope)?.environment })?;
    Ok(Written { term: argument.term, type_: given(&question.function_type.result, value)? })
}

// ------------------------------------------------ numbers
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Number { pub value: u32 }
fn write_number(question: Write<&Number, Piece, &Scope>) -> Got<Written> {
    let mut term = make(Zero);
    for _ in 0..question.source.value {
        term = make(Successor { of: term });
    }
    fitting(Written { term, type_: make(NaturalTypeValue) }, question.expected, question.scope)
}

// ------------------------------------------------ tuples: any number of parts, written as pairs
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Tuple { pub parts: Vec<Piece> }
fn write_tuple(question: Write<&Tuple, &Entry<PairTypeValue>, &Entry<Scope>>) -> Got<Written> {
    let (parts, expected, scope) = (&question.source.parts, question.expected, question.scope);
    let [first, rest @ ..] = parts.as_slice() else { return Err(Stop::Wrong("a tuple with no part")) };
    let first = ask(Write { source: *first, expected: expected.first, scope })?;
    let value = ask(Value { term: first.term, environment: context(scope)?.environment })?;
    let rest = match rest {
        [] => return Err(Stop::Wrong("a tuple with one part")),
        [last] => *last,
        more => make(Tuple { parts: more.to_vec() }),
    };
    let second = ask(Write { source: rest, expected: given(&expected.second, value)?, scope })?;
    Ok(Written { term: make(Pair { first: first.term, second: second.term }), type_: expected.piece })
}

// ------------------------------------------------ what is left out
/// A `_`: the unknown it stands for.
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Blank { pub unknown: Piece }
fn write_blank(question: Write<&Blank, Known, Piece>) -> Written {
    Written { term: make(Hole { unknown: question.source.unknown }), type_: question.expected.0 }
}
fn unknown_unifies(question: Unify<&Unknown, Piece, Piece>) -> Got<Verdict> {
    if seen::<Unknown>(question.right).is_none_or(|other| other.0 != question.left.0) {
        solve(question.left, question.right)?;
    }
    Ok(Verdict::Same)
}
fn known_unifies_with_unknown(question: Unify<Known, &Unknown, Piece>) -> Got<Verdict> {
    solve(question.right, question.left.0)?;
    Ok(Verdict::Same)
}
fn pairs_unify(question: Unify<&PairValue, &PairValue, Piece>) -> Got<Verdict> {
    for (left, right) in [(question.left.first, question.right.first), (question.left.second, question.right.second)] {
        if ask(Unify { left, right, depth: question.depth })? == Verdict::Different {
            return Ok(Verdict::Different);
        }
    }
    Ok(Verdict::Same)
}
// two known values are the same where the law says so
fn known_unify(question: Unify<Known, Known, Piece>) -> Got<Verdict> {
    ask(Same { left: question.left, right: question.right, depth: question.depth })
}
fn resolved_hole(question: Resolved<&Hole, &Entry<Depth>>) -> Got<Piece> { ask(Quote { value: question.term.unknown, depth: question.depth }) }
fn resolved(question: Resolved<Known, &Entry<Depth>>) -> Got<Piece> {
    let term = question.term.0;
    let parts = ask(Parts { term })?;
    if parts.is_empty() {
        return Ok(term);
    }
    let mut items = Vec::new();
    for part in parts.iter() {
        let depth = if part.binds.is_some() { make(Depth(question.depth.0 + 1)) } else { question.depth.piece };
        items.push(ask(Resolved { term: part.term, depth })?);
    }
    ask(WithParts { term, parts: make(List { items }) })
}

// ------------------------------------------------ a term found by its type
#[derive(Clone, PartialEq, Eq, Hash)] pub struct DefaultValue;
fn write_default(question: Write<&DefaultValue, Known, Piece>) -> Got<Written> {
    Ok(Written { term: ask(Default { type_: question.expected })?, type_: question.expected.0 })
}
fn default_type(_: Default<&SortValue>) -> Piece { make(NaturalType) }
fn default_number(_: Default<&NaturalTypeValue>) -> Piece { make(Zero) }
fn default_pair(question: Default<&PairTypeValue>) -> Got<Piece> {
    let first = ask(Default { type_: question.type_.first })?;
    let value = ask(Value { term: first, environment: make(Nothing) })?;
    let second = ask(Default { type_: given(&question.type_.second, value)? })?;
    Ok(make(Pair { first, second }))
}

/// A wrong extension: a pair written with its parts in the other order.
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Backwards { pub first: Piece, pub second: Piece }
fn write_backwards(question: Write<&Backwards, &Entry<PairTypeValue>, &Entry<Scope>>) -> Got<Written> {
    let (source, expected, scope) = (question.source, question.expected, question.scope);
    let first = ask(Write { source: source.first, expected: expected.first, scope })?;
    let value = ask(Value { term: first.term, environment: context(scope)?.environment })?;
    let second = ask(Write { source: source.second, expected: given(&expected.second, value)?, scope })?;
    Ok(Written { term: make(Pair { first: second.term, second: first.term }), type_: expected.piece })
}

pub fn rules() -> Set {
    set((
        set((write_name, write_lambda, write_apply, write_argument, write_number, write_tuple)),
        set((write_blank, unknown_unifies, known_unifies_with_unknown, pairs_unify, known_unify, resolved_hole, resolved)),
        set((write_default, default_type, default_number, default_pair, write_backwards)),
    ))
}
