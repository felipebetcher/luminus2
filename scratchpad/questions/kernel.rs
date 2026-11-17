//! The kernel: what is valid.
//!
//! It answers three questions and no other. `Type` is asked of a finished
//! term, `Equal` of two values, `Step` of a use of what was made. It does
//! not search (`Found` is a type with no value), and nothing here fills
//! a cell but `accept`, which fills the cell of a definition once the
//! definition was typed.
//!
//! Each kind of term is one struct, the same for the term and its value,
//! with one function that says its parts.
//!
//! How often a variable may be used is the kernel's own state, beside the
//! open variables (`Linear`): a binder marked `Once` must be used exactly
//! once. A use in a type does not count, a variable to use once cannot go
//! where it may be used many times, and the branches of a match must use
//! the same.
//!
//! Time: a use of a variable is O(1). A match is O(the uses in its
//! branches). A sort compared with a sort is one question of `levels`.

use crate::engine::{
    Cell, Comparing, Environment, Equal, Got, Law, Map, Never, Parts, Phase, Reference, Relation, Rule, Scope, Shaped, Step, StepRule,
    Stop, Taken, Term, Type, Undoes, Value, Variable, ask, attempt, bind, close, evaluate, fill, fresh, make,
};
use crate::levels::{Constraint, Declared, Level, Order, above, greatest, text, zero};

// ---------------------------------------------------------------- the kinds

/// How often what a binder binds may be used.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Mark {
    Many,
    Once,
}

/// The type of the types of a level.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Sort {
    pub level: Level,
}

/// The type of a function: the result may mention the argument.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct FunctionType<P: Phase> {
    pub mark: Mark,
    pub parameter: P,
    pub result: P::Under,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Function<P: Phase> {
    pub mark: Mark,
    pub parameter: P,
    pub body: P::Under,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Call<P: Phase> {
    pub function: P,
    pub argument: P,
}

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

impl<P: Phase> Shaped<P> for Sort {
    const NAME: &'static str = "sort";
    type In<Q: Phase> = Sort;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Sort {
        self
    }
    fn says(&self) -> String {
        format!("sort {}", text(self.level))
    }
}

impl<P: Phase> Shaped<P> for FunctionType<P> {
    const NAME: &'static str = "function type";
    type In<Q: Phase> = FunctionType<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> FunctionType<Q> {
        FunctionType { mark: self.mark, parameter: parts.piece(self.parameter), result: parts.under(self.result) }
    }
}

impl<P: Phase> Shaped<P> for Function<P> {
    const NAME: &'static str = "function";
    type In<Q: Phase> = Function<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Function<Q> {
        Function { mark: self.mark, parameter: parts.piece(self.parameter), body: parts.under(self.body) }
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

/// How the language computes. The elaborator computes by the same rules:
/// an engine has one list of them.
pub fn steps() -> Vec<StepRule> {
    vec![Step::rule(call_of_function), Step::rule(match_of_zero), Step::rule(match_of_successor)]
}

// --------------------------------------------------------------- comparing

fn equal_sorts<C: Order>(question: Equal<Sort, Sort>, context: &mut C) -> Got<()> {
    context.at_most(question.left.level, question.right.level)?;
    match question.relation {
        Relation::Fits => Ok(()),
        Relation::Same => context.at_most(question.right.level, question.left.level),
    }
}

fn equal_function_types<C: Comparing>(question: Equal<FunctionType<Value>, FunctionType<Value>>, context: &mut C) -> Got<()> {
    let (left, right) = (question.left, question.right);
    if left.mark != right.mark {
        return Err(Stop::Wrong("one function uses its argument once and the other many times"));
    }
    ask(Equal { left: left.parameter, right: right.parameter, relation: Relation::Same }, context)?;
    let variable = fresh(left.result, right.result)?;
    ask(Equal { left: left.result.given(variable), right: right.result.given(variable), relation: question.relation }, context)
}

/// Two functions are the same where they give the same for a variable.
fn equal_functions<C: Comparing>(question: Equal<Function<Value>, Function<Value>>, context: &mut C) -> Got<()> {
    let variable = fresh(question.left.body, question.right.body)?;
    ask(Equal { left: question.left.body.given(variable), right: question.right.body.given(variable), relation: Relation::Same }, context)
}

/// A function is the same as what gives the same when it is called.
fn equal_function_and_other<C: Comparing>(question: Equal<Function<Value>, Value>, context: &mut C) -> Got<()> {
    let variable = fresh(question.left.body, question.right)?;
    let called = make(Call { function: question.right, argument: variable });
    ask(Equal { left: question.left.body.given(variable), right: called, relation: Relation::Same }, context)
}

fn equal_other_and_function<C: Comparing>(question: Equal<Value, Function<Value>>, context: &mut C) -> Got<()> {
    let variable = fresh(question.left, question.right.body)?;
    let called = make(Call { function: question.left, argument: variable });
    ask(Equal { left: called, right: question.right.body.given(variable), relation: Relation::Same }, context)
}

/// How two values of the language are compared, where part by part is
/// not the answer. Written once for every law whose context orders
/// levels.
pub fn comparisons<L: Law>() -> Vec<Rule<L>>
where
    L::Comparing: Order,
{
    vec![
        Equal::rule(equal_sorts),
        Equal::rule(equal_function_types),
        Equal::rule(equal_functions),
        Equal::rule(equal_function_and_other),
        Equal::rule(equal_other_and_function),
    ]
}

// ------------------------------------------------------------- the context

/// What the kernel knows of an open variable.
pub struct Bound {
    pub type_: Value,
    pub mark: Mark,
    /// How often it was used where a use counts.
    pub uses: u32,
}

impl Bound {
    fn new(type_: Value, mark: Mark) -> Bound {
        Bound { type_, mark, uses: 0 }
    }
}

/// The open variables, and how they may be used here.
#[derive(Default)]
pub struct Linear {
    scope: Scope<Bound>,
    /// A use of a variable opened before this many does not count: a
    /// type is being typed.
    erased: u32,
    /// A variable to use once, opened before this many, cannot be used:
    /// what is being typed may be used many times.
    sealed: u32,
    /// The variables to use once that were used, in order.
    used: Vec<u32>,
}

impl AsMut<Scope<Bound>> for Linear {
    fn as_mut(&mut self) -> &mut Scope<Bound> {
        &mut self.scope
    }
}

/// The context of the kernel's rules.
#[derive(Default)]
pub struct Kernel {
    around: Linear,
    levels: Declared,
    /// The type of each definition, by its cell.
    definitions: Map<Cell, Value>,
    /// The definitions, in the order they were shown.
    shown: Vec<Cell>,
}

impl Law for Kernel {
    type Subject = Term;
    type Bound = Bound;
    type Around = Linear;
    type Comparing = Declared;
    type Typed = Value;
    type Found = Never;
    fn around(&mut self) -> &mut Linear {
        &mut self.around
    }
    fn comparing(&mut self) -> &mut Declared {
        &mut self.levels
    }
    fn type_of(typed: Value) -> Value {
        typed
    }
}

impl Comparing for Declared {
    type Law = Kernel;
}

impl Undoes for Kernel {
    type Mark = (usize, usize);
    fn mark(&self) -> Self::Mark {
        (self.levels.graph.mark(), self.shown.len())
    }
    fn undo(&mut self, (levels, shown): Self::Mark, taken: &Taken) {
        self.levels.graph.undo(levels, taken);
        for cell in self.shown.drain(shown..) {
            self.definitions.remove(&cell);
        }
    }
}

/// A definition, as the kernel is shown it: what an elaborator hands on.
pub struct Definition {
    pub cell: Cell,
    pub constraints: Vec<Constraint>,
    pub type_: Term,
    pub body: Term,
}

impl Kernel {
    /// Types a definition and, where it is valid, fills its cell. Where
    /// it is not, nothing of it is left: not what it declared, and not
    /// an answer kept under what it declared.
    pub fn accept(&mut self, definition: &Definition) -> Got<()> {
        attempt(self, |kernel| kernel.typed(definition))
    }

    fn typed(&mut self, definition: &Definition) -> Got<()> {
        for &constraint in &definition.constraints {
            self.levels.graph.add(constraint)?;
        }
        self.level_of(definition.type_)?;
        let type_ = evaluate(definition.type_, Environment::EMPTY);
        if self.definitions.insert(definition.cell, type_).is_some() {
            return Err(Stop::Wrong("the cell is of another definition"));
        }
        self.shown.push(definition.cell);
        ask(Type { of: definition.body, expected: Some(type_) }, self)?;
        fill(definition.cell, evaluate(definition.body, Environment::EMPTY))
    }

    /// The level of a type. A use of a variable inside a type does not
    /// count.
    fn level_of(&mut self, type_: Term) -> Got<Level> {
        let erased = std::mem::replace(&mut self.around.erased, self.around.scope.depth());
        let found = ask(Type { of: type_, expected: None }, self);
        self.around.erased = erased;
        match found?.is::<Sort>() {
            Some(sort) => Ok(sort.level),
            None => Err(Stop::Wrong("what stands for a type is not one")),
        }
    }

    fn value(&self, term: Term) -> Value {
        evaluate(term, self.around.scope.environment())
    }

    /// The variables to use once that were used since `mark`, among
    /// those open now, sorted.
    fn used_since(&self, mark: usize) -> Vec<u32> {
        let depth = self.around.scope.depth();
        let mut used: Vec<u32> = self.around.used[mark..].iter().copied().filter(|&level| level < depth).collect();
        used.sort();
        used
    }
}

// ------------------------------------------------------------------ typing

fn type_of_variable(question: Type<Variable>, context: &mut Kernel) -> Got<Value> {
    let around = &mut context.around;
    let depth = around.scope.depth();
    let Some(bound) = around.scope.entry(question.of.index) else {
        return Err(Stop::Wrong("a variable that nothing binds"));
    };
    let level = depth - 1 - question.of.index;
    if bound.mark == Mark::Once && level >= around.erased {
        if level < around.sealed {
            return Err(Stop::Wrong("a value to use once is given where it may be used many times"));
        }
        bound.uses += 1;
        around.used.push(level);
    }
    Ok(bound.type_)
}

fn type_of_reference(question: Type<Reference>, context: &mut Kernel) -> Got<Value> {
    context.definitions.get(&question.of.cell).copied().ok_or(Stop::Wrong("a cell that no definition filled"))
}

fn type_of_sort(question: Type<Sort>, _: &mut Kernel) -> Got<Value> {
    Ok(make(Sort { level: above(question.of.level) }))
}

fn type_of_function_type(question: Type<FunctionType<Term>>, context: &mut Kernel) -> Got<Value> {
    let function_type = question.of;
    let parameter_level = context.level_of(function_type.parameter)?;
    let parameter = context.value(function_type.parameter);
    let (result_level, _) = bind(context, Bound::new(parameter, Mark::Many), |context, _| context.level_of(function_type.result.term()))?;
    Ok(make(Sort { level: greatest(parameter_level, result_level) }))
}

fn type_of_function(question: Type<Function<Term>>, context: &mut Kernel) -> Got<Value> {
    let function = question.of;
    context.level_of(function.parameter)?;
    let parameter = context.value(function.parameter);
    let expected =
        question.expected.and_then(|expected| expected.is::<FunctionType<Value>>()).filter(|expected| expected.mark == function.mark);
    if let Some(expected) = expected {
        ask(Equal { left: expected.parameter, right: parameter, relation: Relation::Fits }, &mut context.levels)?;
    }
    let (result, bound) = bind(context, Bound::new(parameter, function.mark), |context, variable| {
        let expected = expected.map(|expected| expected.result.given(variable));
        ask(Type { of: function.body.term(), expected }, context)
    })?;
    if function.mark == Mark::Once && bound.uses != 1 {
        return Err(Stop::Wrong("a value to use once is not used exactly once"));
    }
    Ok(match (expected, question.expected) {
        (Some(_), Some(whole)) => whole,
        _ => make(FunctionType { mark: function.mark, parameter, result: close(result, &context.around.scope) }),
    })
}

fn type_of_call(question: Type<Call<Term>>, context: &mut Kernel) -> Got<Value> {
    let call = question.of;
    let function = ask(Type { of: call.function, expected: None }, context)?;
    let Some(function_type) = function.is::<FunctionType<Value>>() else {
        return Err(Stop::Wrong("what is called is not a function"));
    };
    let sealed = context.around.sealed;
    if function_type.mark == Mark::Many {
        context.around.sealed = context.around.scope.depth();
    }
    let argument = ask(Type { of: call.argument, expected: Some(function_type.parameter) }, context);
    context.around.sealed = sealed;
    argument?;
    Ok(function_type.result.given(context.value(call.argument)))
}

fn type_of_natural(_: Type<Natural>, _: &mut Kernel) -> Got<Value> {
    Ok(make(Sort { level: zero() }))
}

fn type_of_zero(_: Type<Zero>, _: &mut Kernel) -> Got<Value> {
    Ok(make(Natural))
}

fn type_of_successor(question: Type<Successor<Term>>, context: &mut Kernel) -> Got<Value> {
    let natural = make(Natural);
    ask(Type { of: question.of.of, expected: Some(natural) }, context)?;
    Ok(natural)
}

fn type_of_match(question: Type<Match<Term>>, context: &mut Kernel) -> Got<Value> {
    let matched = question.of;
    context.level_of(matched.result)?;
    let result = context.value(matched.result);
    let natural = make(Natural);
    ask(Type { of: matched.on, expected: Some(natural) }, context)?;
    let mark = context.around.used.len();
    ask(Type { of: matched.zero, expected: Some(result) }, context)?;
    let first = context.used_since(mark);
    for &level in &first {
        let index = context.around.scope.depth() - 1 - level;
        context.around.scope.entry(index).expect("a variable that is open").uses -= 1;
    }
    context.around.used.truncate(mark);
    bind(context, Bound::new(natural, Mark::Many), |context, _| {
        ask(Type { of: matched.successor.term(), expected: Some(result) }, context)
    })?;
    if first != context.used_since(mark) {
        return Err(Stop::Wrong("the branches of a match use a value to use once differently"));
    }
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
    ];
    rules.extend(comparisons());
    rules
}
