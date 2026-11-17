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
//! Time: a name is found in O(the open variables). The rest follows the
//! kernel's.

use crate::engine::{
    Body, Cell, Closure, Comparing, Equal, Find, Got, Law, Map, Relation, Rule, Scope, Stop, Taken, Term, Type, Undoes, Value, Waiting,
    Written, Wrote, abstracted, ask, attempt, bind, cell, evaluate, fill, make, mentions, quote, resolve, write,
};
use crate::kernel::{
    Call, Choose, Classes, Definition, Flag, Function, FunctionType, Match, Natural, Read, Sort, Successor, Zero, class_of, comparisons,
    ending, found_kind, selected,
};
use crate::levels::{Above, Highest, Instance, Least, Level, Levels, Lowest, Named, at_most};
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

/// What a name of the top level stands for.
#[derive(Clone, Copy)]
enum Global {
    /// A term the kernel has a rule for.
    Built(Elaborated),
    /// A block: its cell, and its type as a function of the reading.
    Block { cell: Cell, type_: Closure },
}

/// What comparing reads and changes: which cells are not known yet and
/// may be filled, and what it knows of the blocks.
#[derive(Default)]
pub struct Solving {
    unknown: Map<Cell, ()>,
    made: Vec<Cell>,
    /// For each block, the mark of the sort its type ends in.
    blocks: Map<Cell, Option<Option<Class>>>,
    /// The blocks declared with no body.
    external: Map<Cell, ()>,
    /// The blocks, in the order they were written.
    named: Vec<Cell>,
}

/// The context of the elaborator's rules.
#[derive(Default)]
pub struct Elaborator {
    around: Scope<Local>,
    solving: Solving,
    globals: Map<&'static str, Global>,
    /// What was found and what was expected of it, where the two could
    /// not be compared yet.
    later: Vec<(Value, Value)>,
    /// The block in work, and its own reading.
    work: Option<(Cell, Cell)>,
    /// How many sites the block in work has.
    sites: u32,
}

impl Law for Elaborator {
    type Subject = Written;
    type Bound = Local;
    type Around = Scope<Local>;
    type Comparing = Solving;
    type Typed = Elaborated;
    type Found = Term;
    type Trace = ();
    fn around(&mut self) -> &mut Scope<Local> {
        &mut self.around
    }
    fn comparing(&mut self) -> &mut Solving {
        &mut self.solving
    }
    fn type_of(typed: Elaborated) -> Value {
        typed.type_
    }
    fn traced<T>(&mut self, inside: impl FnOnce(&mut Self) -> T) -> (T, ()) {
        (inside(self), ())
    }
    fn again(&mut self, (): &()) {}
    /// As the kernel has it: a type fits a sort by its level and its
    /// class, and anything else by comparing.
    fn fits(&mut self, _: Written, typed: Elaborated, expected: Value) -> Got<()> {
        let (Some(found), Some(wanted)) = (typed.type_.is::<Sort<Value>>(), expected.is::<Sort<Value>>()) else {
            return ask(Equal { left: typed.type_, right: expected, relation: Relation::Fits }, &mut self.solving);
        };
        at_most(found.level, 0, wanted.level, &mut self.solving)?;
        match class_of(self.value(typed.term), self, &[]) {
            Ok(class) if !class.belongs(wanted.class) => Err(Stop::Wrong("the class of a type is not one the sort holds")),
            _ => Ok(()),
        }
    }
}

impl Comparing for Solving {
    type Law = Elaborator;
}

impl Levels for Solving {
    fn fact(&mut self, _: Option<Named>, _: u32, _: Option<Named>) -> Got<()> {
        Ok(())
    }
    fn external(&self, block: Cell) -> bool {
        self.external.contains_key(&block)
    }
}

impl Classes for Elaborator {
    fn selects(&self, level: u32) -> Option<TypeClass> {
        self.around.entries().get(level as usize).map(|local| local.selects)
    }
    fn ends(&self, block: Cell) -> Option<Option<Option<Class>>> {
        self.solving.blocks.get(&block).copied()
    }
    fn depth(&self) -> u32 {
        self.around.depth()
    }
}

impl Undoes for Elaborator {
    type Mark = (usize, usize, usize);
    fn mark(&self) -> Self::Mark {
        (self.solving.made.len(), self.solving.named.len(), self.later.len())
    }
    fn undo(&mut self, (made, named, later): Self::Mark, _: &Taken) {
        for cell in self.solving.made.drain(made..) {
            self.solving.unknown.remove(&cell);
        }
        for block in self.solving.named.drain(named..) {
            self.solving.blocks.remove(&block);
            self.solving.external.remove(&block);
        }
        self.later.truncate(later);
    }
}

impl Elaborator {
    /// Elaborates a block into what the kernel is shown: a definition, or
    /// with no body a declaration. The name stands for the block from
    /// here on, inside its own body too. Where there is no term to hand
    /// on, nothing of the try is left.
    pub fn define(&mut self, name: &'static str, type_: Written, body: Option<Written>) -> Got<Definition> {
        let defined = attempt(self, |context| context.defined(name, type_, body));
        self.work = None;
        if defined.is_err() {
            self.globals.remove(name);
        }
        defined
    }

    fn defined(&mut self, name: &'static str, type_: Written, body: Option<Written>) -> Got<Definition> {
        let made = self.solving.made.len();
        let (block, root) = (cell(0), cell(0));
        self.work = Some((block, root));
        self.sites = 0;
        let (type_, _) = self.type_written(type_)?;
        let expected = self.value(type_);
        self.globals.insert(name, Global::Block { cell: block, type_: abstracted(type_, root).alone() });
        self.solving.blocks.insert(block, ending(expected)?);
        self.solving.named.push(block);
        let body = match body {
            Some(body) => Some(ask(Type { of: body, expected: Some(expected) }, self)?.term),
            None => {
                self.solving.external.insert(block, ());
                None
            }
        };
        for (found, expected) in std::mem::take(&mut self.later) {
            ask(Equal { left: found, right: expected, relation: Relation::Fits }, &mut self.solving)?;
        }
        if self.solving.made[made..].iter().any(|cell| cell.content().is_none()) {
            return Err(Stop::Wrong("the program does not decide what was left blank"));
        }
        let solved = |cell: Cell| self.solving.unknown.contains_key(&cell);
        Ok(Definition {
            cell: block,
            root,
            type_: resolve(type_, 0, &solved),
            body: body.map(|body| resolve(body, 0, &solved)),
            ranks: Box::new(Least::default()),
        })
    }

    /// A name that stands for a term the kernel has a rule for.
    pub fn name(&mut self, name: &'static str, term: Term, type_: Value) {
        self.globals.insert(name, Global::Built(Elaborated { term, type_ }));
    }

    /// Forgets a name: the kernel refused the block it stood for.
    pub fn forget(&mut self, name: &str) {
        self.globals.remove(name);
    }

    /// The cell of a block, by its name.
    pub fn block(&self, name: &str) -> Option<Cell> {
        match self.globals.get(name) {
            Some(Global::Block { cell, .. }) => Some(*cell),
            _ => None,
        }
    }

    /// A cell for what is not known yet, here.
    fn unknown(&mut self) -> Cell {
        let cell = cell(self.around.depth());
        self.solving.unknown.insert(cell, ());
        self.solving.made.push(cell);
        cell
    }

    fn value(&self, term: Term) -> Value {
        evaluate(term, self.around.environment())
    }

    /// The reading of the block in work, and a new site of it.
    fn site(&mut self) -> Got<(Term, u32)> {
        let (_, root) = self.work.ok_or(Stop::Wrong("no block is in work"))?;
        self.sites += 1;
        Ok((Term::reference(root), self.sites))
    }

    /// The term of a type, and the level of the type.
    fn type_written(&mut self, written: Written) -> Got<(Term, Value)> {
        let elaborated = ask(Type { of: written, expected: None }, self)?;
        match elaborated.type_.is::<Sort<Value>>() {
            Some(sort) => Ok((elaborated.term, sort.level)),
            None => Err(Stop::Wrong("what stands for a type is not one")),
        }
    }
}

// ------------------------------------------------------------------ typing

fn write_name(question: Type<Name>, context: &mut Elaborator) -> Got<Elaborated> {
    let entries = context.around.entries();
    if let Some(index) = entries.iter().rev().position(|local| local.name == question.of.text) {
        return Ok(Elaborated { term: Term::variable(index as u32), type_: entries[entries.len() - 1 - index].type_ });
    }
    match context.globals.get(question.of.text).copied() {
        None => Err(Stop::Wrong("a name that nothing binds")),
        Some(Global::Built(elaborated)) => Ok(elaborated),
        Some(Global::Block { cell, type_ }) => {
            let (root, site) = context.site()?;
            let itself = context.work.is_some_and(|(block, _)| block == cell);
            let instance = if itself { root } else { make(Instance { under: root, site }) };
            let term = make(Read { definition: Term::reference(cell), instance });
            Ok(Elaborated { term, type_: type_.given(context.value(instance)) })
        }
    }
}

/// A `Type` names a new site of its block: a level nobody writes.
fn write_universe(question: Type<Universe>, context: &mut Elaborator) -> Got<Elaborated> {
    let level: Term = match question.of.lowest {
        true => make(Lowest),
        false => {
            let (instance, site) = context.site()?;
            make(Level { instance, site })
        }
    };
    let above = make(Above { of: context.value(level) });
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

fn write_arrow(question: Type<Arrow>, context: &mut Elaborator) -> Got<Elaborated> {
    let arrow = question.of;
    let (parameter, parameter_level) = context.type_written(arrow.parameter)?;
    let type_ = context.value(parameter);
    let local = Local { name: arrow.name, type_, selects: selected(type_)? };
    let ((result, result_level), _) = bind(context, local, |context, _| context.type_written(arrow.result))?;
    let stated = if arrow.ghost { Kind::Ghost } else { Kind::Runs };
    let mut term: Term = make(FunctionType { kind: stated, first: arrow.first, mark: arrow.mark, parameter, result: Body::under(result) });
    if arrow.first {
        let whole = context.value(term).is::<FunctionType<Value>>().expect("a function type comes to one");
        let kind = if arrow.ghost { Kind::Ghost } else { found_kind(whole, context, false)? };
        term = restated(term, kind, true);
    }
    Ok(Elaborated { term, type_: make(Sort { class: None, level: make(Highest { left: parameter_level, right: result_level }) }) })
}

fn write_lambda(question: Type<Lambda>, context: &mut Elaborator) -> Got<Elaborated> {
    let Some(whole) = question.expected else {
        return Err(Stop::Wrong("a function needs the type expected of it"));
    };
    let Some(expected) = whole.is::<FunctionType<Value>>() else {
        return Err(Stop::Wrong("a function is written where no function is expected"));
    };
    let local = Local { name: question.of.name, type_: expected.parameter, selects: selected(expected.parameter)? };
    let (body, _) = bind(context, local, |context, variable| {
        ask(Type { of: question.of.body, expected: Some(expected.result.given(variable)) }, context)
    })?;
    Ok(Elaborated { term: make(Function { body: Body::under(body.term) }), type_: whole })
}

/// The argument of a call against the parameter. Where the parameter's
/// type waits for a cell, the argument is elaborated without it; where
/// the two cannot be compared yet, they are when the block ends.
fn argument(written: Written, parameter: Value, context: &mut Elaborator) -> Got<Term> {
    if parameter.blocked().is_none_or(|cell| !context.solving.unknown.contains_key(&cell)) {
        return Ok(ask(Type { of: written, expected: Some(parameter) }, context)?.term);
    }
    let argument = ask(Type { of: written, expected: None }, context)?;
    match ask(Equal { left: argument.type_, right: parameter, relation: Relation::Fits }, &mut context.solving) {
        Err(Stop::Waits(_)) => context.later.push((argument.type_, parameter)),
        compared => compared?,
    }
    Ok(argument.term)
}

fn write_apply(question: Type<Apply>, context: &mut Elaborator) -> Got<Elaborated> {
    let function = ask(Type { of: question.of.function, expected: None }, context)?;
    let Some(function_type) = function.type_.is::<FunctionType<Value>>() else {
        return Err(Stop::Wrong("what is called is not a function"));
    };
    let argument = argument(question.of.argument, function_type.parameter, context)?;
    Ok(Elaborated { term: make(Call { function: function.term, argument }), type_: function_type.result.given(context.value(argument)) })
}

fn write_backwards(question: Type<Backwards>, context: &mut Elaborator) -> Got<Elaborated> {
    let right = ask(Type { of: write(Apply { function: question.of.function, argument: question.of.argument }), expected: None }, context)?;
    let Some(call) = right.term.is::<Call<Term>>() else { return Ok(right) };
    Ok(Elaborated { term: make(Call { function: call.argument, argument: call.function }), type_: right.type_ })
}

fn write_blank(question: Type<Blank>, context: &mut Elaborator) -> Got<Elaborated> {
    let Some(expected) = question.expected else {
        return Err(Stop::Wrong("a blank needs the type expected of it"));
    };
    Ok(Elaborated { term: Term::reference(context.unknown()), type_: expected })
}

fn write_number(question: Type<Number>, _: &mut Elaborator) -> Got<Elaborated> {
    let term = (0..question.of.value).fold(make(Zero), |of, _| make(Successor { of }));
    Ok(Elaborated { term, type_: make(Natural) })
}

fn write_cases(question: Type<Cases>, context: &mut Elaborator) -> Got<Elaborated> {
    let (cases, Some(expected)) = (question.of, question.expected) else {
        return Err(Stop::Wrong("cases need the type expected of them"));
    };
    let natural = make(Natural);
    let on = ask(Type { of: cases.on, expected: Some(natural) }, context)?;
    let zero = ask(Type { of: cases.zero, expected: Some(expected) }, context)?;
    let local = Local { name: cases.name, type_: natural, selects: TypeClass::UNKNOWN };
    let (successor, _) = bind(context, local, |context, _| ask(Type { of: cases.successor, expected: Some(expected) }, context))?;
    let result = quote(expected, context.around.depth());
    Ok(Elaborated { term: make(Match { on: on.term, result, zero: zero.term, successor: Body::under(successor.term) }), type_: expected })
}

fn write_pick(question: Type<Pick>, context: &mut Elaborator) -> Got<Elaborated> {
    let (pick, Some(expected)) = (question.of, question.expected) else {
        return Err(Stop::Wrong("a pick needs the type expected of it"));
    };
    let flag = ask(Type { of: pick.flag, expected: Some(make(Flag)) }, context)?;
    let off = ask(Type { of: pick.off, expected: Some(expected) }, context)?;
    let on = ask(Type { of: pick.on, expected: Some(expected) }, context)?;
    let result = quote(expected, context.around.depth());
    Ok(Elaborated { term: make(Choose { flag: flag.term, result, off: off.term, on: on.term }), type_: expected })
}

fn write_found(question: Type<Found>, context: &mut Elaborator) -> Got<Elaborated> {
    let Some(expected) = question.expected else {
        return Err(Stop::Wrong("what is to be found needs the type expected of it"));
    };
    Ok(Elaborated { term: ask(Find { type_: expected }, context)?, type_: expected })
}

fn write_either(question: Type<Either>, context: &mut Elaborator) -> Got<Elaborated> {
    let first = attempt(context, |context| ask(Type { of: question.of.first, expected: question.expected }, context));
    first.or_else(|_| ask(Type { of: question.of.second, expected: question.expected }, context))
}

// --------------------------------------------------------------- comparing

/// Fills a cell that is not known yet with what it is compared to.
fn solve(cell: Cell, value: Value, context: &mut Solving) -> Got<()> {
    if !context.unknown.contains_key(&cell) {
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

fn equal_unknown_and_other(question: Equal<Waiting, Value>, context: &mut Solving) -> Got<()> {
    solve(question.left.cell, question.right, context)
}

fn equal_other_and_unknown(question: Equal<Value, Waiting>, context: &mut Solving) -> Got<()> {
    solve(question.right.cell, question.left, context)
}

fn equal_unknowns(question: Equal<Waiting, Waiting>, context: &mut Solving) -> Got<()> {
    solve(question.left.cell, question.right.value(), context).or_else(|_| solve(question.right.cell, question.left.value(), context))
}

fn equal_unknown_and_function(question: Equal<Waiting, Function<Value>>, context: &mut Solving) -> Got<()> {
    solve(question.left.cell, make(question.right), context)
}

fn equal_function_and_unknown(question: Equal<Function<Value>, Waiting>, context: &mut Solving) -> Got<()> {
    solve(question.right.cell, make(question.left), context)
}

// ----------------------------------------------------------------- finding

fn find_natural(_: Find<Natural>, _: &mut Elaborator) -> Got<Term> {
    Ok(make(Zero))
}

fn find_function(question: Find<FunctionType<Value>>, context: &mut Elaborator) -> Got<Term> {
    let function_type = question.type_;
    let local = Local { name: "", type_: function_type.parameter, selects: selected(function_type.parameter)? };
    let (body, _) = bind(context, local, |context, variable| ask(Find { type_: function_type.result.given(variable) }, context))?;
    Ok(make(Function { body: Body::under(body) }))
}

/// A value of any other type: the innermost open variable of the type.
fn find_among_variables(question: Find<Value>, context: &mut Elaborator) -> Got<Term> {
    let types: Vec<Value> = context.around.entries().iter().rev().map(|local| local.type_).collect();
    for (index, type_) in types.into_iter().enumerate() {
        let same = Equal { left: type_, right: question.type_, relation: Relation::Fits };
        if attempt(context, |context| ask(same, &mut context.solving)).is_ok() {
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
    rules.extend(comparisons());
    rules
}
