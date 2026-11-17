//! The kernel: what is valid.
//!
//! It answers three questions and no other. `Type` is asked of a finished
//! term, `Equal` of two values, `Step` of a use of what was made. It does
//! not search (`Found` is a type with no value), and nothing here fills
//! a cell but `admit`, which fills the cell of a block once the block was
//! typed.
//!
//! Each kind of term is one struct, the same for the term and its value,
//! with one function that says its parts.
//!
//! Every state is one of the engine's containers, listed in `Kernel`:
//! what a failed block wrote is taken back by the engine.
//!
//! Time: a rule is O(its parts).

use crate::engine::{
    Cell, Comparing, Context, Environment, Equal, Got, Law, Never, Parts, Phase, Reference, Rule, Scope, Shaped, Step, StepRule, Stop,
    Table, Term, Type, Value, Variable, evaluate, fill, fresh, make,
};

// ---------------------------------------------------------------- the kinds

/// The type of the types.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Sort;

/// The type of a function, one binder of it: the result may mention the
/// argument.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct FunctionType<P: Phase> {
    pub parameter: P,
    pub result: P::Under,
}

/// A function of one binder, whose type is the one expected of it.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Function<P: Phase> {
    pub body: P::Under,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Call<P: Phase> {
    pub function: P,
    pub argument: P,
}

/// The natural numbers.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Natural;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Zero;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Successor<P: Phase> {
    pub of: P,
}

/// A natural number taken apart into a result of a type: one branch for
/// zero, one for the successor of the variable it binds.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Match<P: Phase> {
    pub on: P,
    pub result: P,
    pub zero: P,
    pub successor: P::Under,
}

/// A type of two values.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Flag;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Off;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct On;

/// A flag taken apart into a result of a type.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Choose<P: Phase> {
    pub flag: P,
    pub result: P,
    pub off: P,
    pub on: P,
}

impl<P: Phase> Shaped<P> for Sort {
    const NAME: &'static str = "sort";
    type In<Q: Phase> = Sort;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Sort {
        self
    }
}

impl<P: Phase> Shaped<P> for FunctionType<P> {
    const NAME: &'static str = "function type";
    type In<Q: Phase> = FunctionType<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> FunctionType<Q> {
        FunctionType { parameter: parts.piece(self.parameter), result: parts.under(self.result) }
    }
}

impl<P: Phase> Shaped<P> for Function<P> {
    const NAME: &'static str = "function";
    type In<Q: Phase> = Function<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Function<Q> {
        Function { body: parts.under(self.body) }
    }
}

impl<P: Phase> Shaped<P> for Call<P> {
    const NAME: &'static str = "call";
    type In<Q: Phase> = Call<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Call<Q> {
        Call { function: parts.used(self.function), argument: parts.piece(self.argument) }
    }
}

impl<P: Phase> Shaped<P> for Natural {
    const NAME: &'static str = "natural";
    type In<Q: Phase> = Natural;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Natural {
        self
    }
}

impl<P: Phase> Shaped<P> for Zero {
    const NAME: &'static str = "zero";
    type In<Q: Phase> = Zero;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Zero {
        self
    }
}

impl<P: Phase> Shaped<P> for Successor<P> {
    const NAME: &'static str = "successor";
    type In<Q: Phase> = Successor<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Successor<Q> {
        Successor { of: parts.piece(self.of) }
    }
}

impl<P: Phase> Shaped<P> for Match<P> {
    const NAME: &'static str = "match";
    type In<Q: Phase> = Match<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Match<Q> {
        Match {
            on: parts.used(self.on),
            result: parts.piece(self.result),
            zero: parts.piece(self.zero),
            successor: parts.under(self.successor),
        }
    }
}

impl<P: Phase> Shaped<P> for Flag {
    const NAME: &'static str = "flag";
    type In<Q: Phase> = Flag;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Flag {
        self
    }
}

impl<P: Phase> Shaped<P> for Off {
    const NAME: &'static str = "off";
    type In<Q: Phase> = Off;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Off {
        self
    }
}

impl<P: Phase> Shaped<P> for On {
    const NAME: &'static str = "on";
    type In<Q: Phase> = On;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> On {
        self
    }
}

impl<P: Phase> Shaped<P> for Choose<P> {
    const NAME: &'static str = "choose";
    type In<Q: Phase> = Choose<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Choose<Q> {
        Choose { flag: parts.used(self.flag), result: parts.piece(self.result), off: parts.piece(self.off), on: parts.piece(self.on) }
    }
}

// --------------------------------------------------------------- computing

fn call_of_function(step: Step<Call<Value>, Function<Value>>) -> Value {
    step.made.body.given(step.use_of.argument)
}

fn match_of_zero(step: Step<Match<Value>, Zero>) -> Value {
    step.use_of.zero
}

fn match_of_successor(step: Step<Match<Value>, Successor<Value>>) -> Value {
    step.use_of.successor.given(step.made.of)
}

fn choose_of_off(step: Step<Choose<Value>, Off>) -> Value {
    step.use_of.off
}

fn choose_of_on(step: Step<Choose<Value>, On>) -> Value {
    step.use_of.on
}

/// How the language computes. The elaborator computes by the same rules:
/// an engine has one list of them.
pub fn steps() -> Vec<StepRule> {
    vec![
        Step::rule(call_of_function),
        Step::rule(match_of_zero),
        Step::rule(match_of_successor),
        Step::rule(choose_of_off),
        Step::rule(choose_of_on),
    ]
}

// --------------------------------------------------------------- comparing

/// Two function types are one binder for binder; one fits another by its
/// result.
fn equal_function_types<L: Law>(question: Equal<FunctionType<Value>, FunctionType<Value>>, context: &mut Comparing<L>) -> Got<()> {
    let (left, right) = (question.left, question.right);
    context.same(left.parameter, right.parameter)?;
    let variable = fresh(left.result, right.result)?;
    context.equal(left.result.given(variable), right.result.given(variable), question.relation)
}

/// Two functions are the same where they give the same for a variable.
fn equal_functions<L: Law>(question: Equal<Function<Value>, Function<Value>>, context: &mut Comparing<L>) -> Got<()> {
    let variable = fresh(question.left.body, question.right.body)?;
    context.same(question.left.body.given(variable), question.right.body.given(variable))
}

/// A function is the same as what gives the same when it is called.
fn equal_function_and_other<L: Law>(question: Equal<Function<Value>, Value>, context: &mut Comparing<L>) -> Got<()> {
    let variable = fresh(question.left.body, question.right)?;
    let called = make(Call { function: question.right, argument: variable });
    context.same(question.left.body.given(variable), called)
}

fn equal_other_and_function<L: Law>(question: Equal<Value, Function<Value>>, context: &mut Comparing<L>) -> Got<()> {
    let variable = fresh(question.left, question.right.body)?;
    let called = make(Call { function: question.left, argument: variable });
    context.same(called, question.right.body.given(variable))
}

/// How two values of the language are compared, where part by part is
/// not the answer. Written once for every law.
pub fn comparisons<L: Law>() -> Vec<Rule<L>> {
    vec![
        Equal::rule(equal_function_types),
        Equal::rule(equal_functions),
        Equal::rule(equal_function_and_other),
        Equal::rule(equal_other_and_function),
    ]
}

// ------------------------------------------------------------- the context

/// The law of the kernel.
pub struct Kernel;

/// What the kernel knows of an open variable.
pub struct Bound {
    pub type_: Value,
}

/// A block shown to the kernel: its declared type.
#[derive(Clone, Copy)]
pub struct Block {
    type_: Value,
}

pub type Blocks = Table<Cell, Block>;

impl Law for Kernel {
    type Subject = Term;
    type Typed = Value;
    type Found = Never;
    type Compared = ();
    type Typing = (Scope<Bound>, (Blocks, ()));
}

/// A block, as the kernel is shown it: what an elaborator hands on. With
/// no body it is declared: a type or a function the language is given.
pub struct Definition {
    pub cell: Cell,
    pub type_: Term,
    pub body: Option<Term>,
}

/// Types a block and, where it passes, fills its cell. Where it does not,
/// nothing of the block is left.
pub fn admit(context: &mut Context<Kernel>, definition: Definition) -> Got<()> {
    context.attempt(|context| admitted(context, definition))
}

fn admitted(context: &mut Context<Kernel>, definition: Definition) -> Got<()> {
    let Definition { cell, type_, body } = definition;
    if cell.content().is_some() || context.state::<Blocks, _>().contains(&cell) {
        return Err(Stop::Wrong("the cell of a block is its own"));
    }
    is_type(context, type_)?;
    let expected = evaluate(type_, Environment::EMPTY);
    context.state_mut::<Blocks, _>().add(cell, Block { type_: expected });
    if let Some(body) = body {
        context.type_of(body, Some(expected))?;
        fill(cell, evaluate(body, Environment::EMPTY))?;
    }
    Ok(())
}

/// That a term stands for a type.
fn is_type(context: &mut Context<Kernel>, type_: Term) -> Got<()> {
    match context.type_of(type_, None)?.is::<Sort>() {
        Some(_) => Ok(()),
        None => Err(Stop::Wrong("what stands for a type is not one")),
    }
}

fn value(context: &Context<Kernel>, term: Term) -> Value {
    evaluate(term, context.state::<Scope<Bound>, _>().environment())
}

// ------------------------------------------------------------------ typing

fn type_of_variable(question: Type<Variable>, context: &mut Context<Kernel>) -> Got<Value> {
    let Some(bound) = context.state::<Scope<Bound>, _>().entry(question.of.index) else {
        return Err(Stop::Wrong("a variable that nothing binds"));
    };
    Ok(bound.type_)
}

/// A mention of a block.
fn type_of_reference(question: Type<Reference>, context: &mut Context<Kernel>) -> Got<Value> {
    let block = context.state::<Blocks, _>().get(&question.of.cell).ok_or(Stop::Wrong("a cell that is of no block"))?;
    Ok(block.type_)
}

fn type_of_sort(_: Type<Sort>, _: &mut Context<Kernel>) -> Got<Value> {
    Ok(make(Sort))
}

fn type_of_function_type(question: Type<FunctionType<Term>>, context: &mut Context<Kernel>) -> Got<Value> {
    let function_type = question.of;
    is_type(context, function_type.parameter)?;
    let bound = Bound { type_: value(context, function_type.parameter) };
    context.bind(bound, |context, _| is_type(context, function_type.result.term()))?;
    Ok(make(Sort))
}

/// A function has the type expected of it.
fn type_of_function(question: Type<Function<Term>>, context: &mut Context<Kernel>) -> Got<Value> {
    let Some(whole) = question.expected else {
        return Err(Stop::Wrong("a function is typed against the type expected of it"));
    };
    let Some(expected) = whole.is::<FunctionType<Value>>() else {
        return Err(Stop::Wrong("a function stands where no function is expected"));
    };
    context.bind(Bound { type_: expected.parameter }, |context, variable| {
        context.type_of(question.of.body.term(), Some(expected.result.given(variable)))
    })?;
    Ok(whole)
}

fn type_of_call(question: Type<Call<Term>>, context: &mut Context<Kernel>) -> Got<Value> {
    let call = question.of;
    let function = context.type_of(call.function, None)?;
    let Some(function_type) = function.is::<FunctionType<Value>>() else {
        return Err(Stop::Wrong("what is called is not a function"));
    };
    context.type_of(call.argument, Some(function_type.parameter))?;
    Ok(function_type.result.given(value(context, call.argument)))
}

fn type_of_natural(_: Type<Natural>, _: &mut Context<Kernel>) -> Got<Value> {
    Ok(make(Sort))
}

fn type_of_zero(_: Type<Zero>, _: &mut Context<Kernel>) -> Got<Value> {
    Ok(make(Natural))
}

fn type_of_successor(question: Type<Successor<Term>>, context: &mut Context<Kernel>) -> Got<Value> {
    let natural = make(Natural);
    context.type_of(question.of.of, Some(natural))?;
    Ok(natural)
}

fn type_of_match(question: Type<Match<Term>>, context: &mut Context<Kernel>) -> Got<Value> {
    let matched = question.of;
    is_type(context, matched.result)?;
    let result = value(context, matched.result);
    let natural = make(Natural);
    context.type_of(matched.on, Some(natural))?;
    context.type_of(matched.zero, Some(result))?;
    context.bind(Bound { type_: natural }, |context, _| context.type_of(matched.successor.term(), Some(result)))?;
    Ok(result)
}

fn type_of_flag(_: Type<Flag>, _: &mut Context<Kernel>) -> Got<Value> {
    Ok(make(Sort))
}

fn type_of_off(_: Type<Off>, _: &mut Context<Kernel>) -> Got<Value> {
    Ok(make(Flag))
}

fn type_of_on(_: Type<On>, _: &mut Context<Kernel>) -> Got<Value> {
    Ok(make(Flag))
}

fn type_of_choose(question: Type<Choose<Term>>, context: &mut Context<Kernel>) -> Got<Value> {
    let chosen = question.of;
    is_type(context, chosen.result)?;
    let result = value(context, chosen.result);
    context.type_of(chosen.flag, Some(make(Flag)))?;
    context.type_of(chosen.off, Some(result))?;
    context.type_of(chosen.on, Some(result))?;
    Ok(result)
}

/// The kernel's rules.
pub fn rules() -> Vec<Rule<Kernel>> {
    let mut rules = vec![
        Type::rule(type_of_variable),
        Type::rule(type_of_reference),
        Type::rule(type_of_sort),
        Type::rule(type_of_function_type),
        Type::rule(type_of_function),
        Type::rule(type_of_call),
        Type::rule(type_of_natural),
        Type::rule(type_of_zero),
        Type::rule(type_of_successor),
        Type::rule(type_of_match),
        Type::rule(type_of_flag),
        Type::rule(type_of_off),
        Type::rule(type_of_on),
        Type::rule(type_of_choose),
    ];
    rules.extend(comparisons());
    rules
}
