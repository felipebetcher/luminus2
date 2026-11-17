//! The elaborator: how to arrive at a term.
//!
//! It asks `Elaborate` of what was written and answers the finished term
//! with its type; every answer fits what is expected, as in the kernel.
//! It compares by the kernel's own comparisons, and adds the rules that
//! fill a cell not known yet. `Find` gives a term when only its type is
//! known. What it hands on is a block as the kernel is shown it; nothing
//! it does is trusted.
//!
//! What it keeps that changes, which a failed try takes back: the names
//! of the top level, the cells not known yet, the block in work and its
//! sites. A comparison that waits for a cell not known yet is required
//! of the block, and made when the block ends.
//!
//! Time: a name is found in O(the open variables). The rest follows the
//! kernel's.

use crate::engine::{
    Body, Cell, Closure, Context, Environment, Feature, Got, List, Question, Scope, Stop, Table, Term, Value, Waiting, Written, Wrote,
    cell, evaluate, fill, make, mentions, quote, rewrite, rule,
};
use crate::typing::{
    Block, BlockOf, Call, Choose, Declared, Defined, Fits, Flag, Function, FunctionType, Instance, Match, Natural, Read, Successor, Types,
    Zero, abstracted, comparisons, joined, sort_of_value,
};

// --------------------------------------------------------- what is written

/// A name: a variable around it, or a block.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Name {
    pub text: &'static str,
}

/// A function of one binder, whose type is the one expected of it.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Lambda {
    pub name: &'static str,
    pub body: Written,
}

/// A binder of a function type. `first` says the function begins here.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Arrow {
    pub name: &'static str,
    pub first: bool,
    pub parameter: Written,
    pub result: Written,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Apply {
    pub function: Written,
    pub argument: Written,
}

/// `Type`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Universe;

/// `_`: what the rest of the program decides.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Blank;

/// A natural number in digits.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Number {
    pub value: u32,
}

/// A natural number taken apart.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Cases {
    pub on: Written,
    pub zero: Written,
    pub name: &'static str,
    pub successor: Written,
}

/// A flag taken apart.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Pick {
    pub flag: Written,
    pub off: Written,
    pub on: Written,
}

/// A term to be found from its type alone.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Found;

/// The first that can be typed, of two.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Either {
    pub first: Written,
    pub second: Written,
}

/// A call elaborated wrongly on purpose, with the argument and the
/// function exchanged: what the kernel is there to refuse.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Backwards {
    pub function: Written,
    pub argument: Written,
}

impl Wrote for Name {
    const NAME: &'static str = "name";
}
impl Wrote for Lambda {
    const NAME: &'static str = "lambda";
}
impl Wrote for Arrow {
    const NAME: &'static str = "arrow";
}
impl Wrote for Apply {
    const NAME: &'static str = "apply";
}
impl Wrote for Universe {
    const NAME: &'static str = "universe";
}
impl Wrote for Blank {
    const NAME: &'static str = "blank";
}
impl Wrote for Number {
    const NAME: &'static str = "number";
}
impl Wrote for Cases {
    const NAME: &'static str = "cases";
}
impl Wrote for Pick {
    const NAME: &'static str = "pick";
}
impl Wrote for Found {
    const NAME: &'static str = "found";
}
impl Wrote for Either {
    const NAME: &'static str = "either";
}
impl Wrote for Backwards {
    const NAME: &'static str = "backwards";
}

// ------------------------------------------------------------ the questions

/// A finished term and its type.
#[derive(Clone, Copy)]
pub struct Elaborated {
    pub term: Term,
    pub type_: Value,
}

/// The term of what was written among open variables, by their names and
/// their types, and its type, which fits the type expected where one is.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Elaborate {
    pub of: Written,
    pub names: Scope<&'static str>,
    pub types: Types,
    pub expected: Option<Value>,
}

impl Elaborate {
    /// The same question about a part, against a type expected or none.
    pub fn of(self, of: Written, expected: Option<Value>) -> Elaborate {
        Elaborate { of, expected, ..self }
    }
    /// The same question about a part under one more variable.
    pub fn bind(self, name: &'static str, type_: Value) -> Got<(Elaborate, Value)> {
        let (names, _) = self.names.bind(name)?;
        let (types, variable) = self.types.bind(type_)?;
        Ok((Elaborate { names, types, ..self }, variable))
    }
    /// The value of a term among these variables.
    pub fn value(self, term: Term) -> Value {
        evaluate(term, self.types.environment())
    }
}

impl Question for Elaborate {
    type Subject = Written;
    type Answer = Elaborated;
    const VERB: &'static str = "elaborate";
    /// A rule may make a cell for what is not known yet: no answer is
    /// given again.
    const REMEMBERED: bool = false;
    fn subject(&self) -> Written {
        self.of
    }
    fn answered(&self, elaborated: &Elaborated, context: &mut Context) -> Got<()> {
        match self.expected {
            Some(expected) if elaborated.type_ != expected => {
                context.ask(Fits { subject: self.value(elaborated.term), found: elaborated.type_, expected, scope: self.types })
            }
            _ => Ok(()),
        }
    }
}

/// A term of a type, when nothing but the type is given.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Find {
    pub type_: Value,
    pub names: Scope<&'static str>,
    pub types: Types,
}

impl Question for Find {
    type Subject = Value;
    type Answer = Term;
    const VERB: &'static str = "find";
    const REMEMBERED: bool = false;
    fn subject(&self) -> Value {
        self.type_
    }
}

// --------------------------------------------------------------- the states

/// What a name of the top level stands for.
#[derive(Clone, Copy)]
pub enum Global {
    /// A term the kernel has a rule for.
    Built(Elaborated),
    /// A block: its cell, and its type as a function of the reading.
    Block { cell: Cell, type_: Closure },
}

/// That a cell is not known yet, and may be filled by comparing.
#[derive(Clone, Copy)]
pub struct Unknown;

/// A block the elaborator began, its own reading, and where its sites
/// begin. The last one begun is the block in work.
#[derive(Clone, Copy)]
pub struct Begun {
    cell: Cell,
    root: Cell,
    sites: usize,
}

/// A site of a block: a `Type`, or a mention of another block.
#[derive(Clone, Copy)]
pub struct Site;

/// That a subject whose type was found fits the type expected of it,
/// where the two could not be compared yet: required of the block, and
/// asked when it ends.
#[derive(Clone, Copy)]
pub struct Later(Fits);

pub type Globals = Table<&'static str, Global>;
pub type Unknowns = Table<Cell, Unknown>;
pub type Blocks = Table<Cell, Block>;

// ------------------------------------------------------------- the blocks

/// Elaborates a block into what the kernel is shown: a defined block, or
/// with no body a declared one. The name stands for the block from here
/// on, inside its own body too. Where there is no term to hand on,
/// nothing of the try is left.
pub fn define(context: &mut Context, name: &'static str, type_: Written, body: Option<Written>) -> Got<Term> {
    context.attempt(|context| defined(context, name, type_, body))
}

fn defined(context: &mut Context, name: &'static str, type_: Written, body: Option<Written>) -> Got<Term> {
    let made = context.state::<Unknowns>().place();
    let (block, root) = (cell(0), cell(0));
    let sites = context.state::<List<Site>>().place();
    context.state::<List<Begun>>().push(Begun { cell: block, root, sites });
    let top = Elaborate { of: type_, names: Scope::empty(), types: Scope::empty(), expected: None };
    let ((type_, body), later) = context.gather::<_, Later>(|context| {
        let (type_, _) = type_written(context, top)?;
        let expected = evaluate(type_, Environment::EMPTY);
        let declared = abstracted(type_, root).alone();
        if !context.state::<Globals>().add(name, Global::Block { cell: block, type_: declared }) {
            return Err(Stop::Wrong("a name stands for one thing"));
        }
        context.state::<Blocks>().add(block, Block { type_: declared, declared: body.is_none() });
        let body = match body {
            Some(body) => Some(context.ask(top.of(body, Some(expected)))?.term),
            None => None,
        };
        Ok((type_, body))
    })?;
    for Later(fits) in later {
        context.ask(fits)?;
    }
    let unknowns = context.state::<Unknowns>();
    if unknowns.since(made).iter().any(|cell| cell.content().is_none()) {
        return Err(Stop::Wrong("the program does not decide what was left blank"));
    }
    let solved = |cell: Cell, depth: u32| match unknowns.contains(&cell) {
        true => cell.content().map(|content| quote(content, depth)),
        false => None,
    };
    let type_ = rewrite(type_, 0, &solved);
    Ok(match body {
        Some(body) => make(Defined { cell: block, root, type_, body: rewrite(body, 0, &solved) }),
        None => make(Declared { cell: block, root, type_ }),
    })
}

/// A name that stands for a term the kernel has a rule for.
pub fn name(context: &mut Context, name: &'static str, term: Term, type_: Value) {
    context.state::<Globals>().add(name, Global::Built(Elaborated { term, type_ }));
}

/// The cell of a block, by its name.
#[allow(dead_code, reason = "offered to the features' cases")]
pub fn block(context: &mut Context, name: &'static str) -> Option<Cell> {
    match context.state::<Globals>().get(&name) {
        Some(Global::Block { cell, .. }) => Some(*cell),
        _ => None,
    }
}

/// The reading of the block in work, and a new site of it.
pub fn site(context: &mut Context) -> Got<(Term, u32)> {
    let begun = *context.state::<List<Begun>>().last().ok_or(Stop::Wrong("no block is in work"))?;
    let sites = context.state::<List<Site>>();
    sites.push(Site);
    Ok((Term::reference(begun.root), (sites.place() - begun.sites) as u32))
}

/// A cell for what is not known yet, here.
fn unknown(context: &mut Context, depth: u32) -> Cell {
    let cell = cell(depth);
    context.state::<Unknowns>().add(cell, Unknown);
    cell
}

/// The term of a type, and its sort.
pub fn type_written(context: &mut Context, question: Elaborate) -> Got<(Term, Value)> {
    let elaborated = context.ask(Elaborate { expected: None, ..question })?;
    Ok((elaborated.term, sort_of_value(context, elaborated.type_)?))
}

// ------------------------------------------------------------------ writing

fn write_name(question: Elaborate, name: Name, context: &mut Context) -> Got<Elaborated> {
    if let Some(index) = question.names.entries().iter().rev().position(|&entry| entry == name.text) {
        let type_ = question.types.entry(index as u32).ok_or(Stop::Wrong("a name with no type"))?;
        return Ok(Elaborated { term: Term::variable(index as u32), type_ });
    }
    match context.state::<Globals>().get(&name.text).copied() {
        None => Err(Stop::Wrong("a name that nothing binds")),
        Some(Global::Built(elaborated)) => Ok(elaborated),
        Some(Global::Block { cell, type_ }) => {
            let (root, site) = site(context)?;
            let itself = context.state::<List<Begun>>().last().is_some_and(|begun| begun.cell == cell);
            let instance = if itself { root } else { make(Instance { under: root, site }) };
            let term = make(Read { definition: Term::reference(cell), instance });
            Ok(Elaborated { term, type_: type_.given(question.value(instance)) })
        }
    }
}

fn write_arrow(question: Elaborate, arrow: Arrow, context: &mut Context) -> Got<Elaborated> {
    let (parameter, left) = type_written(context, question.of(arrow.parameter, None))?;
    let (inner, _) = question.bind(arrow.name, question.value(parameter))?;
    let (result, right) = type_written(context, inner.of(arrow.result, None))?;
    let term = make(FunctionType { first: arrow.first, parameter, result: Body::under(result) });
    Ok(Elaborated { term, type_: joined(context, left, right)? })
}

fn write_lambda(question: Elaborate, lambda: Lambda, context: &mut Context) -> Got<Elaborated> {
    let Some(whole) = question.expected else {
        return Err(Stop::Wrong("a function needs the type expected of it"));
    };
    let Some(expected) = whole.is::<FunctionType<Value>>() else {
        return Err(Stop::Wrong("a function is written where no function is expected"));
    };
    let (inner, variable) = question.bind(lambda.name, expected.parameter)?;
    let body = context.ask(inner.of(lambda.body, Some(expected.result.given(variable))))?;
    Ok(Elaborated { term: make(Function { body: Body::under(body.term) }), type_: whole })
}

/// The argument of a call against the parameter. Where the two cannot be
/// compared until a cell not known yet is filled, the argument is
/// elaborated alone and the comparison is required of the block.
fn argument(question: Elaborate, written: Written, parameter: Value, context: &mut Context) -> Got<Term> {
    let against = context.attempt(|context| context.ask(question.of(written, Some(parameter))));
    let waits = match against {
        Err(Stop::Waits(cell)) => context.state::<Unknowns>().contains(&cell),
        _ => false,
    };
    match against {
        Err(_) if waits => {
            let alone = context.ask(question.of(written, None))?;
            let fits = Fits { subject: question.value(alone.term), found: alone.type_, expected: parameter, scope: question.types };
            match context.ask(fits) {
                Err(Stop::Waits(_)) => context.require(Later(fits)),
                compared => compared?,
            }
            Ok(alone.term)
        }
        against => Ok(against?.term),
    }
}

fn write_apply(question: Elaborate, apply: Apply, context: &mut Context) -> Got<Elaborated> {
    let function = context.ask(question.of(apply.function, None))?;
    let Some(function_type) = function.type_.is::<FunctionType<Value>>() else {
        return Err(Stop::Wrong("what is called is not a function"));
    };
    let argument = argument(question, apply.argument, function_type.parameter, context)?;
    let type_ = function_type.result.given(question.value(argument));
    Ok(Elaborated { term: make(Call { function: function.term, argument }), type_ })
}

fn write_backwards(question: Elaborate, backwards: Backwards, context: &mut Context) -> Got<Elaborated> {
    let apply = crate::engine::write(Apply { function: backwards.function, argument: backwards.argument });
    let right = context.ask(question.of(apply, None))?;
    let Some(call) = right.term.is::<Call<Term>>() else { return Ok(right) };
    Ok(Elaborated { term: make(Call { function: call.argument, argument: call.function }), type_: right.type_ })
}

fn write_blank(question: Elaborate, _: Blank, context: &mut Context) -> Got<Elaborated> {
    let Some(expected) = question.expected else {
        return Err(Stop::Wrong("a blank needs the type expected of it"));
    };
    Ok(Elaborated { term: Term::reference(unknown(context, question.types.depth())), type_: expected })
}

fn write_number(_: Elaborate, number: Number, _: &mut Context) -> Got<Elaborated> {
    let term = (0..number.value).fold(make(Zero), |of, _| make(Successor { of }));
    Ok(Elaborated { term, type_: make(Natural) })
}

fn write_cases(question: Elaborate, cases: Cases, context: &mut Context) -> Got<Elaborated> {
    let Some(expected) = question.expected else {
        return Err(Stop::Wrong("cases need the type expected of them"));
    };
    let natural = make(Natural);
    let on = context.ask(question.of(cases.on, Some(natural)))?;
    let zero = context.ask(question.of(cases.zero, Some(expected)))?;
    let (inner, _) = question.bind(cases.name, natural)?;
    let successor = context.ask(inner.of(cases.successor, Some(expected)))?;
    let result = quote(expected, question.types.depth());
    let term = make(Match { on: on.term, result, zero: zero.term, successor: Body::under(successor.term) });
    Ok(Elaborated { term, type_: expected })
}

fn write_pick(question: Elaborate, pick: Pick, context: &mut Context) -> Got<Elaborated> {
    let Some(expected) = question.expected else {
        return Err(Stop::Wrong("a pick needs the type expected of it"));
    };
    let flag = context.ask(question.of(pick.flag, Some(make(Flag))))?;
    let off = context.ask(question.of(pick.off, Some(expected)))?;
    let on = context.ask(question.of(pick.on, Some(expected)))?;
    let result = quote(expected, question.types.depth());
    Ok(Elaborated { term: make(Choose { flag: flag.term, result, off: off.term, on: on.term }), type_: expected })
}

fn write_found(question: Elaborate, _: Found, context: &mut Context) -> Got<Elaborated> {
    let Some(expected) = question.expected else {
        return Err(Stop::Wrong("what is to be found needs the type expected of it"));
    };
    let term = context.ask(Find { type_: expected, names: question.names, types: question.types })?;
    Ok(Elaborated { term, type_: expected })
}

fn write_either(question: Elaborate, either: Either, context: &mut Context) -> Got<Elaborated> {
    let first = context.attempt(|context| context.ask(question.of(either.first, question.expected)));
    first.or_else(|_| context.ask(question.of(either.second, question.expected)))
}

fn block_of(_: BlockOf, waiting: Waiting, context: &mut Context) -> Got<Option<Block>> {
    Ok(context.state::<Blocks>().get(&waiting.cell).copied())
}

// --------------------------------------------------------------- comparing

/// Fills a cell that is not known yet with what it is compared to.
fn solve(cell: Cell, value: Value, context: &mut Context) -> Got<()> {
    if !context.state::<Unknowns>().contains(&cell) {
        return Err(Stop::Waits(cell));
    }
    if value.reach() > cell.depth() {
        return Err(Stop::Wrong("what would fill a blank mentions a variable the blank cannot"));
    }
    if mentions(value, cell) {
        return Err(Stop::Wrong("what would fill a blank mentions the blank"));
    }
    fill(cell, value)
}

fn equal_unknown_and_other(_: crate::typing::Equal, pair: (Waiting, Value), context: &mut Context) -> Got<()> {
    solve(pair.0.cell, pair.1, context)
}

fn equal_other_and_unknown(_: crate::typing::Equal, pair: (Value, Waiting), context: &mut Context) -> Got<()> {
    solve(pair.1.cell, pair.0, context)
}

fn equal_unknowns(_: crate::typing::Equal, pair: (Waiting, Waiting), context: &mut Context) -> Got<()> {
    let (left, right) = pair;
    solve(left.cell, right.value(), context).or_else(|_| solve(right.cell, left.value(), context))
}

fn equal_unknown_and_function(_: crate::typing::Equal, pair: (Waiting, Function<Value>), context: &mut Context) -> Got<()> {
    solve(pair.0.cell, make(pair.1), context)
}

fn equal_function_and_unknown(_: crate::typing::Equal, pair: (Function<Value>, Waiting), context: &mut Context) -> Got<()> {
    solve(pair.1.cell, make(pair.0), context)
}

// ----------------------------------------------------------------- finding

fn find_natural(_: Find, _: Natural, _: &mut Context) -> Got<Term> {
    Ok(make(Zero))
}

fn find_function(question: Find, function_type: FunctionType<Value>, context: &mut Context) -> Got<Term> {
    let (names, _) = question.names.bind("")?;
    let (types, variable) = question.types.bind(function_type.parameter)?;
    let body = context.ask(Find { type_: function_type.result.given(variable), names, types })?;
    Ok(make(Function { body: Body::under(body) }))
}

/// A value of any other type: the innermost open variable of the type.
fn find_among_variables(question: Find, wanted: Value, context: &mut Context) -> Got<Term> {
    let types: Vec<Value> = question.types.entries().iter().rev().copied().collect();
    for (index, type_) in types.into_iter().enumerate() {
        let subject = evaluate(Term::variable(index as u32), question.types.environment());
        let fits = Fits { subject, found: type_, expected: wanted, scope: question.types };
        if context.attempt(|context| context.ask(fits)).is_ok() {
            return Ok(Term::variable(index as u32));
        }
    }
    Err(Stop::Wrong("nothing of the type is at hand"))
}

/// The elaborator: its own rules, and the kernel's comparisons.
pub fn elaborator() -> Feature {
    let mut rules = vec![
        rule(write_name),
        rule(write_arrow),
        rule(write_lambda),
        rule(write_apply),
        rule(write_backwards),
        rule(write_blank),
        rule(write_number),
        rule(write_cases),
        rule(write_pick),
        rule(write_found),
        rule(write_either),
        rule(block_of),
        rule(equal_unknown_and_other),
        rule(equal_other_and_unknown),
        rule(equal_unknowns),
        rule(equal_unknown_and_function),
        rule(equal_function_and_unknown),
        rule(find_natural),
        rule(find_function),
        rule(find_among_variables),
    ];
    rules.extend(comparisons());
    Feature { rules, ..Feature::default() }
}
