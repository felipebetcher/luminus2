//! The elaborator: how to arrive at a term.
//!
//! It answers the kernel's three questions in its own way, and one more.
//! `Type` is asked of what was written and answers the finished term with
//! its type. `Equal` runs the kernel's own comparisons over the
//! elaborator's context, and adds the rules that fill a cell not known
//! yet. `Step` is the kernel's, unchanged. `Find` gives a term when only
//! its type is known.
//!
//! Of levels it writes the sites and keeps nothing: a `Type` gets a site
//! of the block, a mention of another block the reading one site longer,
//! and every fact it is asked holds. Of classes it finds the kind each
//! function type states, by the kernel's own `found_kind`, and counts no
//! use. The kernel keeps the facts and counts.
//!
//! What it hands on is a `kernel::Definition`: finished terms, and the
//! search for the ranks of their levels. Nothing it does is trusted.
//!
//! Every state is one of the engine's containers, listed in
//! `Elaborator`: a try that fails is taken back by the engine.
//!
//! Time: a name is found in O(the open variables). The rest follows the
//! kernel's.

use crate::engine::{
    Answer, Body, Cell, Closure, Comparing, Context, Equal, Find, Fit, Got, Law, List, Rule, Scope, Stop, Table, Term, Type, Value,
    Waiting, Written, Wrote, cell, evaluate, fill, make, mentions, quote, rewrite, write,
};
use crate::kernel::{
    Call, Choose, Classes, Definition, Flag, Function, FunctionType, Match, Natural, Read, Sort, Successor, Zero, class_of, comparisons,
    ending, found_kind, selected,
};
use crate::levels::{Above, Declarations, Declared, Facts, Highest, Instance, Least, Level, Lowest, abstracted, at_most};
use crate::usage::{Class, Kind, TypeClass};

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

/// A binder of a function type. `first` says the function begins here,
/// and `ghost` that it is written `ghost function`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Arrow {
    pub name: &'static str,
    pub mark: Option<Class>,
    pub first: bool,
    pub ghost: bool,
    pub parameter: Written,
    pub result: Written,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Apply {
    pub function: Written,
    pub argument: Written,
}

/// `Type`, with the mark written before it. Its level is never written.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Universe {
    pub class: Option<Class>,
    pub lowest: bool,
}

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

// ------------------------------------------------------------- the context

/// The law of the elaborator.
pub struct Elaborator;

/// What the elaborator knows of an open variable.
#[derive(Clone, Copy)]
pub struct Local {
    pub name: &'static str,
    pub type_: Value,
    /// What a type headed by the variable is classed as.
    pub selects: TypeClass,
}

/// A finished term and its type.
#[derive(Clone, Copy)]
pub struct Elaborated {
    pub term: Term,
    pub type_: Value,
}

impl Answer for Elaborated {
    fn type_(self) -> Value {
        self.type_
    }
}

/// What a name of the top level stands for.
#[derive(Clone, Copy)]
pub enum Global {
    /// A term the kernel has a rule for.
    Built(Elaborated),
    /// A block: its cell, and its type as a function of the reading.
    Block { cell: Cell, type_: Closure },
}

/// The mark of the sort the type of a block ends in, where it ends in one.
#[derive(Clone, Copy)]
pub struct Ends(Option<Option<Class>>);

/// That a cell is not known yet, and may be filled by comparing.
#[derive(Clone, Copy)]
pub struct Unknown;

/// What was found and what was expected of it, where the two could not
/// be compared yet: they are when the block ends.
#[derive(Clone, Copy)]
pub struct Later {
    found: Value,
    expected: Value,
}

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

pub type Globals = Table<&'static str, Global>;
pub type Unknowns = Table<Cell, Unknown>;

impl Law for Elaborator {
    type Subject = Written;
    type Typed = Elaborated;
    type Found = Term;
    type Compared = (Facts, (Declarations, (Unknowns, ())));
    type Typing = (Scope<Local>, (Globals, (Table<Cell, Ends>, (List<Later>, (List<Begun>, (List<Site>, ()))))));
}

impl Classes for Context<Elaborator> {
    fn selects(&self, level: u32) -> Option<TypeClass> {
        self.state::<Scope<Local>, _>().entries().get(level as usize).map(|local| local.selects)
    }
    fn ends(&self, block: Cell) -> Option<Option<Option<Class>>> {
        self.state::<Table<Cell, Ends>, _>().get(&block).map(|ends| ends.0)
    }
    fn depth(&self) -> u32 {
        self.state::<Scope<Local>, _>().depth()
    }
}

/// As the kernel has it: a type fits a sort by its level and its class,
/// and anything else by comparing.
fn fit_sort(question: Fit<Elaborator, Sort<Value>>, context: &mut Context<Elaborator>) -> Got<()> {
    let (typed, wanted) = (question.typed, question.expected);
    let Some(found) = typed.type_.is::<Sort<Value>>() else {
        return context.fits(typed.type_, make(wanted));
    };
    at_most(found.level, 0, wanted.level, context.comparing().state_mut::<Facts, _>())?;
    match class_of(value(context, typed.term), context, &[]) {
        Ok(class) if !class.belongs(wanted.class) => Err(Stop::Wrong("the class of a type is not one the sort holds")),
        _ => Ok(()),
    }
}

/// Elaborates a block into what the kernel is shown: a definition, or
/// with no body a declaration. The name stands for the block from here
/// on, inside its own body too. Where there is no term to hand on,
/// nothing of the try is left.
pub fn define(context: &mut Context<Elaborator>, name: &'static str, type_: Written, body: Option<Written>) -> Got<Definition> {
    context.attempt(|context| defined(context, name, type_, body))
}

fn defined(context: &mut Context<Elaborator>, name: &'static str, type_: Written, body: Option<Written>) -> Got<Definition> {
    let made = context.state::<Unknowns, _>().place();
    let later = context.state::<List<Later>, _>().place();
    let (block, root) = (cell(0), cell(0));
    let sites = context.state::<List<Site>, _>().place();
    context.state_mut::<List<Begun>, _>().push(Begun { cell: block, root, sites });
    let (type_, _) = type_written(context, type_)?;
    let expected = value(context, type_);
    if !context.state_mut::<Globals, _>().add(name, Global::Block { cell: block, type_: abstracted(type_, root).alone() }) {
        return Err(Stop::Wrong("a name stands for one thing"));
    }
    context.state_mut::<Table<Cell, Ends>, _>().add(block, Ends(ending(expected)?));
    let body = match body {
        Some(body) => Some(context.type_of(body, Some(expected))?.term),
        None => {
            context.comparing().state_mut::<Declarations, _>().add(block, Declared);
            None
        }
    };
    let mut waited = Vec::new();
    context.state::<List<Later>, _>().each_once(later, |later| waited.push(*later));
    for later in waited {
        context.fits(later.found, later.expected)?;
    }
    let unknowns = context.state::<Unknowns, _>();
    if unknowns.since(made).iter().any(|cell| cell.content().is_none()) {
        return Err(Stop::Wrong("the program does not decide what was left blank"));
    }
    let solved = |cell: Cell, depth: u32| match unknowns.contains(&cell) {
        true => cell.content().map(|content| quote(content, depth)),
        false => None,
    };
    Ok(Definition {
        cell: block,
        root,
        type_: rewrite(type_, 0, &solved),
        body: body.map(|body| rewrite(body, 0, &solved)),
        ranks: Box::new(Least::default()),
    })
}

/// A name that stands for a term the kernel has a rule for.
pub fn name(context: &mut Context<Elaborator>, name: &'static str, term: Term, type_: Value) {
    context.state_mut::<Globals, _>().add(name, Global::Built(Elaborated { term, type_ }));
}

/// The cell of a block, by its name.
pub fn block(context: &Context<Elaborator>, name: &str) -> Option<Cell> {
    match context.state::<Globals, _>().get(&name) {
        Some(Global::Block { cell, .. }) => Some(*cell),
        _ => None,
    }
}

/// A cell for what is not known yet, here.
fn unknown(context: &mut Context<Elaborator>) -> Cell {
    let cell = cell(context.state::<Scope<Local>, _>().depth());
    context.comparing().state_mut::<Unknowns, _>().add(cell, Unknown);
    cell
}

fn value(context: &Context<Elaborator>, term: Term) -> Value {
    evaluate(term, context.state::<Scope<Local>, _>().environment())
}

/// The block in work.
fn in_work(context: &Context<Elaborator>) -> Option<Begun> {
    context.state::<List<Begun>, _>().last().copied()
}

/// The reading of the block in work, and a new site of it.
fn site(context: &mut Context<Elaborator>) -> Got<(Term, u32)> {
    let begun = in_work(context).ok_or(Stop::Wrong("no block is in work"))?;
    let sites = context.state_mut::<List<Site>, _>();
    sites.push(Site);
    Ok((Term::reference(begun.root), (sites.place() - begun.sites) as u32))
}

/// The term of a type, and the level of the type.
fn type_written(context: &mut Context<Elaborator>, written: Written) -> Got<(Term, Value)> {
    let elaborated = context.type_of(written, None)?;
    match elaborated.type_.is::<Sort<Value>>() {
        Some(sort) => Ok((elaborated.term, sort.level)),
        None => Err(Stop::Wrong("what stands for a type is not one")),
    }
}

// ------------------------------------------------------------------ typing

fn write_name(question: Type<Name>, context: &mut Context<Elaborator>) -> Got<Elaborated> {
    let entries = context.state::<Scope<Local>, _>().entries();
    if let Some(index) = entries.iter().rev().position(|local| local.name == question.of.text) {
        return Ok(Elaborated { term: Term::variable(index as u32), type_: entries[entries.len() - 1 - index].type_ });
    }
    match context.state::<Globals, _>().get(&question.of.text).copied() {
        None => Err(Stop::Wrong("a name that nothing binds")),
        Some(Global::Built(elaborated)) => Ok(elaborated),
        Some(Global::Block { cell, type_ }) => {
            let (root, site) = site(context)?;
            let itself = in_work(context).is_some_and(|begun| begun.cell == cell);
            let instance = if itself { root } else { make(Instance { under: root, site }) };
            let term = make(Read { definition: Term::reference(cell), instance });
            Ok(Elaborated { term, type_: type_.given(value(context, instance)) })
        }
    }
}

/// A `Type` names a new site of its block: a level nobody writes.
fn write_universe(question: Type<Universe>, context: &mut Context<Elaborator>) -> Got<Elaborated> {
    let level: Term = match question.of.lowest {
        true => make(Lowest),
        false => {
            let (instance, site) = site(context)?;
            make(Level { instance, site })
        }
    };
    let above = make(Above { of: value(context, level) });
    Ok(Elaborated { term: make(Sort { class: question.of.class, level }), type_: make(Sort { class: None, level: above }) })
}

/// The binders of one function type with the kind stated on each.
fn restated(term: Term, kind: Kind, first: bool) -> Term {
    match term.is::<FunctionType<Term>>() {
        Some(binder) if first || !binder.first => {
            make(FunctionType { kind, result: Body::under(restated(binder.result.term(), kind, false)), ..binder })
        }
        _ => term,
    }
}

fn write_arrow(question: Type<Arrow>, context: &mut Context<Elaborator>) -> Got<Elaborated> {
    let arrow = question.of;
    let (parameter, parameter_level) = type_written(context, arrow.parameter)?;
    let type_ = value(context, parameter);
    let local = Local { name: arrow.name, type_, selects: selected(type_)? };
    let ((result, result_level), _) = context.bind(local, |context, _| type_written(context, arrow.result))?;
    let stated = if arrow.ghost { Kind::Ghost } else { Kind::Runs };
    let mut term: Term = make(FunctionType { kind: stated, first: arrow.first, mark: arrow.mark, parameter, result: Body::under(result) });
    if arrow.first {
        let whole = value(context, term).is::<FunctionType<Value>>().expect("a function type comes to one");
        let kind = if arrow.ghost { Kind::Ghost } else { found_kind(whole, context, false)? };
        term = restated(term, kind, true);
    }
    Ok(Elaborated { term, type_: make(Sort { class: None, level: make(Highest { left: parameter_level, right: result_level }) }) })
}

fn write_lambda(question: Type<Lambda>, context: &mut Context<Elaborator>) -> Got<Elaborated> {
    let Some(whole) = question.expected else {
        return Err(Stop::Wrong("a function needs the type expected of it"));
    };
    let Some(expected) = whole.is::<FunctionType<Value>>() else {
        return Err(Stop::Wrong("a function is written where no function is expected"));
    };
    let local = Local { name: question.of.name, type_: expected.parameter, selects: selected(expected.parameter)? };
    let (body, _) = context.bind(local, |context, variable| context.type_of(question.of.body, Some(expected.result.given(variable))))?;
    Ok(Elaborated { term: make(Function { body: Body::under(body.term) }), type_: whole })
}

/// The argument of a call against the parameter. Where the parameter's
/// type waits for a cell, the argument is elaborated without it; where
/// the two cannot be compared yet, they are when the block ends.
fn argument(written: Written, parameter: Value, context: &mut Context<Elaborator>) -> Got<Term> {
    if parameter.blocked().is_none_or(|cell| !context.state::<Unknowns, _>().contains(&cell)) {
        return Ok(context.type_of(written, Some(parameter))?.term);
    }
    let argument = context.type_of(written, None)?;
    match context.fits(argument.type_, parameter) {
        Err(Stop::Waits(_)) => context.state_mut::<List<Later>, _>().push(Later { found: argument.type_, expected: parameter }),
        compared => compared?,
    }
    Ok(argument.term)
}

fn write_apply(question: Type<Apply>, context: &mut Context<Elaborator>) -> Got<Elaborated> {
    let function = context.type_of(question.of.function, None)?;
    let Some(function_type) = function.type_.is::<FunctionType<Value>>() else {
        return Err(Stop::Wrong("what is called is not a function"));
    };
    let argument = argument(question.of.argument, function_type.parameter, context)?;
    Ok(Elaborated { term: make(Call { function: function.term, argument }), type_: function_type.result.given(value(context, argument)) })
}

fn write_backwards(question: Type<Backwards>, context: &mut Context<Elaborator>) -> Got<Elaborated> {
    let right = context.type_of(write(Apply { function: question.of.function, argument: question.of.argument }), None)?;
    let Some(call) = right.term.is::<Call<Term>>() else { return Ok(right) };
    Ok(Elaborated { term: make(Call { function: call.argument, argument: call.function }), type_: right.type_ })
}

fn write_blank(question: Type<Blank>, context: &mut Context<Elaborator>) -> Got<Elaborated> {
    let Some(expected) = question.expected else {
        return Err(Stop::Wrong("a blank needs the type expected of it"));
    };
    Ok(Elaborated { term: Term::reference(unknown(context)), type_: expected })
}

fn write_number(question: Type<Number>, _: &mut Context<Elaborator>) -> Got<Elaborated> {
    let term = (0..question.of.value).fold(make(Zero), |of, _| make(Successor { of }));
    Ok(Elaborated { term, type_: make(Natural) })
}

fn write_cases(question: Type<Cases>, context: &mut Context<Elaborator>) -> Got<Elaborated> {
    let (cases, Some(expected)) = (question.of, question.expected) else {
        return Err(Stop::Wrong("cases need the type expected of them"));
    };
    let natural = make(Natural);
    let on = context.type_of(cases.on, Some(natural))?;
    let zero = context.type_of(cases.zero, Some(expected))?;
    let local = Local { name: cases.name, type_: natural, selects: TypeClass::UNKNOWN };
    let (successor, _) = context.bind(local, |context, _| context.type_of(cases.successor, Some(expected)))?;
    let result = quote(expected, context.state::<Scope<Local>, _>().depth());
    Ok(Elaborated { term: make(Match { on: on.term, result, zero: zero.term, successor: Body::under(successor.term) }), type_: expected })
}

fn write_pick(question: Type<Pick>, context: &mut Context<Elaborator>) -> Got<Elaborated> {
    let (pick, Some(expected)) = (question.of, question.expected) else {
        return Err(Stop::Wrong("a pick needs the type expected of it"));
    };
    let flag = context.type_of(pick.flag, Some(make(Flag)))?;
    let off = context.type_of(pick.off, Some(expected))?;
    let on = context.type_of(pick.on, Some(expected))?;
    let result = quote(expected, context.state::<Scope<Local>, _>().depth());
    Ok(Elaborated { term: make(Choose { flag: flag.term, result, off: off.term, on: on.term }), type_: expected })
}

fn write_found(question: Type<Found>, context: &mut Context<Elaborator>) -> Got<Elaborated> {
    let Some(expected) = question.expected else {
        return Err(Stop::Wrong("what is to be found needs the type expected of it"));
    };
    Ok(Elaborated { term: context.find(expected)?, type_: expected })
}

fn write_either(question: Type<Either>, context: &mut Context<Elaborator>) -> Got<Elaborated> {
    let first = context.attempt(|context| context.type_of(question.of.first, question.expected));
    first.or_else(|_| context.type_of(question.of.second, question.expected))
}

// --------------------------------------------------------------- comparing

/// Fills a cell that is not known yet with what it is compared to.
fn solve(cell: Cell, value: Value, context: &mut Comparing<Elaborator>) -> Got<()> {
    if !context.state::<Unknowns, _>().contains(&cell) {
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

fn equal_unknown_and_other(question: Equal<Waiting, Value>, context: &mut Comparing<Elaborator>) -> Got<()> {
    solve(question.left.cell, question.right, context)
}

fn equal_other_and_unknown(question: Equal<Value, Waiting>, context: &mut Comparing<Elaborator>) -> Got<()> {
    solve(question.right.cell, question.left, context)
}

fn equal_unknowns(question: Equal<Waiting, Waiting>, context: &mut Comparing<Elaborator>) -> Got<()> {
    solve(question.left.cell, question.right.value(), context).or_else(|_| solve(question.right.cell, question.left.value(), context))
}

fn equal_unknown_and_function(question: Equal<Waiting, Function<Value>>, context: &mut Comparing<Elaborator>) -> Got<()> {
    solve(question.left.cell, make(question.right), context)
}

fn equal_function_and_unknown(question: Equal<Function<Value>, Waiting>, context: &mut Comparing<Elaborator>) -> Got<()> {
    solve(question.right.cell, make(question.left), context)
}

// ----------------------------------------------------------------- finding

fn find_natural(_: Find<Natural>, _: &mut Context<Elaborator>) -> Got<Term> {
    Ok(make(Zero))
}

fn find_function(question: Find<FunctionType<Value>>, context: &mut Context<Elaborator>) -> Got<Term> {
    let function_type = question.type_;
    let local = Local { name: "", type_: function_type.parameter, selects: selected(function_type.parameter)? };
    let (body, _) = context.bind(local, |context, variable| context.find(function_type.result.given(variable)))?;
    Ok(make(Function { body: Body::under(body) }))
}

/// A value of any other type: the innermost open variable of the type.
fn find_among_variables(question: Find<Value>, context: &mut Context<Elaborator>) -> Got<Term> {
    let types: Vec<Value> = context.state::<Scope<Local>, _>().entries().iter().rev().map(|local| local.type_).collect();
    for (index, type_) in types.into_iter().enumerate() {
        if context.attempt(|context| context.fits(type_, question.type_)).is_ok() {
            return Ok(Term::variable(index as u32));
        }
    }
    Err(Stop::Wrong("nothing of the type is at hand"))
}

/// The elaborator's rules: its own, and the kernel's comparisons over
/// its context.
pub fn rules() -> Vec<Rule<Elaborator>> {
    let mut rules = vec![
        Type::rule(write_name),
        Type::rule(write_universe),
        Type::rule(write_arrow),
        Type::rule(write_lambda),
        Type::rule(write_apply),
        Type::rule(write_backwards),
        Type::rule(write_blank),
        Type::rule(write_number),
        Type::rule(write_cases),
        Type::rule(write_pick),
        Type::rule(write_found),
        Type::rule(write_either),
        Equal::rule(equal_unknown_and_other),
        Equal::rule(equal_other_and_unknown),
        Equal::rule(equal_unknowns),
        Equal::rule(equal_unknown_and_function),
        Equal::rule(equal_function_and_unknown),
        Find::rule(find_natural),
        Find::rule(find_function),
        Find::rule(find_among_variables),
    ];
    rules.push(Fit::rule(fit_sort));
    rules.extend(comparisons());
    rules
}
