//! The elaborator: how to arrive at a term.
//!
//! It asks `Elaborate` of what was written and answers the finished term
//! with its type; every answer fits what is expected, as in the kernel.
//! It compares by the kernel's own comparisons, and adds the rules that
//! fill a cell not known yet. `Find` gives a term when only its type is
//! known. What it hands on is a block as the kernel is shown it; nothing
//! it does is trusted.
//!
//! What it knows that changes is told in its own store: the names of the
//! top level (`GlobalOf`), the cells not known yet (`Unknown`) and what
//! fills them, the blocks begun. The block in work is a field of the
//! question. Where an argument cannot be elaborated against its parameter
//! until something not told yet is, a cell stands for it, and that the
//! argument elaborated fills the cell is told (`Postponed`): the engine
//! runs it again, from the start, when what it waits for is told. What a
//! run that waited did is taken back, so running again does nothing
//! twice; it costs the work of the argument alone.
//!
//! Time: a name is found in O(the open variables). The rest follows the
//! kernel's.

use crate::engine::{
    App, Body, Cell, Closure, Cx, Filled, Got, Kind, Language, Map, Parts, Phase, Question, Rules, refuse, Scope, Stop, Term, Value, Waiting,
    cell, make, mentions, quote, rewrite,
};
use crate::typing::{
    Block, BlockOf, Call, Choose, Declared, Defined, Equal, Fits, Flag, Function, FunctionType, Instance, Lowest, Match, Natural, Raised,
    Off, On, Read, Sort, Successor, Within, Zero, abstracted, branch, comparisons, in_work, joined, sort_of_value, taken,
};

// --------------------------------------------------------- what is written

/// A name: a variable around it, or a block.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Name {
    pub text: &'static str,
}

/// A function of one binder, whose type is the one expected of it.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Lambda<P> {
    pub name: &'static str,
    pub body: P,
}

/// A binder of a function type. `first` says the function begins here.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Arrow<P> {
    pub name: &'static str,
    pub first: bool,
    pub parameter: P,
    pub result: P,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Apply<P> {
    pub function: P,
    pub argument: P,
}

/// `Type`. Its level is never written.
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
pub struct Cases<P> {
    pub on: P,
    pub zero: P,
    pub name: &'static str,
    pub successor: P,
}

/// A flag taken apart.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Pick<P> {
    pub flag: P,
    pub off: P,
    pub on: P,
}

/// A term to be found from its type alone.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Found;

/// The first that can be typed, of two.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Either<P> {
    pub first: P,
    pub second: P,
}

/// A call elaborated wrongly on purpose, with the argument and the
/// function exchanged: what the kernel is there to refuse.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Backwards<P> {
    pub function: P,
    pub argument: P,
}

impl<P: Phase> Kind<P> for Name {
    const NAME: &'static str = "name";
    type In<Q: Phase> = Name;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Name {
        self
    }
}

impl<P: Phase> Kind<P> for Lambda<P> {
    const NAME: &'static str = "lambda";
    type In<Q: Phase> = Lambda<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Lambda<Q> {
        Lambda { name: self.name, body: parts.piece(self.body) }
    }
}

impl<P: Phase> Kind<P> for Arrow<P> {
    const NAME: &'static str = "arrow";
    type In<Q: Phase> = Arrow<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Arrow<Q> {
        Arrow { name: self.name, first: self.first, parameter: parts.piece(self.parameter), result: parts.piece(self.result) }
    }
}

impl<P: Phase> Kind<P> for Apply<P> {
    const NAME: &'static str = "apply";
    type In<Q: Phase> = Apply<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Apply<Q> {
        Apply { function: parts.piece(self.function), argument: parts.piece(self.argument) }
    }
}

impl<P: Phase> Kind<P> for Universe {
    const NAME: &'static str = "universe";
    type In<Q: Phase> = Universe;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Universe {
        self
    }
}

impl<P: Phase> Kind<P> for Blank {
    const NAME: &'static str = "blank";
    type In<Q: Phase> = Blank;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Blank {
        self
    }
}

impl<P: Phase> Kind<P> for Number {
    const NAME: &'static str = "number";
    type In<Q: Phase> = Number;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Number {
        self
    }
}

impl<P: Phase> Kind<P> for Cases<P> {
    const NAME: &'static str = "cases";
    type In<Q: Phase> = Cases<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Cases<Q> {
        Cases { on: parts.piece(self.on), zero: parts.piece(self.zero), name: self.name, successor: parts.piece(self.successor) }
    }
}

impl<P: Phase> Kind<P> for Pick<P> {
    const NAME: &'static str = "pick";
    type In<Q: Phase> = Pick<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Pick<Q> {
        Pick { flag: parts.piece(self.flag), off: parts.piece(self.off), on: parts.piece(self.on) }
    }
}

impl<P: Phase> Kind<P> for Found {
    const NAME: &'static str = "found";
    type In<Q: Phase> = Found;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Found {
        self
    }
}

impl<P: Phase> Kind<P> for Either<P> {
    const NAME: &'static str = "either";
    type In<Q: Phase> = Either<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Either<Q> {
        Either { first: parts.piece(self.first), second: parts.piece(self.second) }
    }
}

impl<P: Phase> Kind<P> for Backwards<P> {
    const NAME: &'static str = "backwards";
    type In<Q: Phase> = Backwards<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Backwards<Q> {
        Backwards { function: parts.piece(self.function), argument: parts.piece(self.argument) }
    }
}

// ------------------------------------------------------------ the questions

/// A finished term and its type.
#[derive(Clone, Copy, PartialEq)]
pub struct Elaborated {
    pub term: Term,
    pub type_: Value,
}

/// The term of what was written among the open variables, by their names,
/// and its type, which fits the type expected where one is.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Elaborate {
    pub of: Term,
    pub names: Scope<&'static str>,
    pub expected: Option<Value>,
}

impl Elaborate {
    /// The same question about a part, against a type expected or none.
    pub fn of(self, of: Term, expected: Option<Value>) -> Elaborate {
        Elaborate { of, expected, ..self }
    }
    /// The same question with one more name, for a variable the caller
    /// opens (`Scoped::bind`).
    pub fn named(self, name: &'static str) -> Got<Elaborate> {
        let (names, _) = self.names.bind(name)?;
        Ok(Elaborate { names, ..self })
    }
}

impl Question for Elaborate {
    type Answer = Elaborated;
    type Subject = Term;
    const NAME: &'static str = "elaborate";
    fn subject(&self) -> Term {
        self.of
    }
    fn answered<L: Language>(&self, elaborated: &Elaborated, cx: &mut Cx<L>) -> Got<()> {
        match self.expected {
            Some(expected) if elaborated.type_ != expected => {
                let subject = cx.value(elaborated.term);
                cx.ask(Fits { subject, found: elaborated.type_, expected })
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
}

impl Question for Find {
    type Answer = Term;
    type Subject = Value;
    const NAME: &'static str = "find";
    fn subject(&self) -> Value {
        self.type_
    }
}

/// The level of a `Type` written in the block in work: with no levels,
/// the one level.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct LevelOf {
    pub of: Term,
}

impl Question for LevelOf {
    type Answer = Term;
    type Subject = Term;
    const NAME: &'static str = "level of";
    const VERB: &'static str = "give the level of";
    fn subject(&self) -> Term {
        self.of
    }
    fn otherwise<L: Language>(self, _: &mut Cx<L>) -> Got<Term> {
        Ok(make(Lowest))
    }
}

/// What a name of the top level stands for.
#[derive(Clone, Copy, PartialEq)]
pub enum Global {
    /// A term the kernel has a rule for.
    Built(Elaborated),
    /// A block: its cell, and its type as a function of the reading.
    Block { cell: Cell, type_: Closure },
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct GlobalOf {
    pub name: &'static str,
}

impl Question for GlobalOf {
    type Answer = Global;
    type Subject = ();
    const NAME: &'static str = "global";
    fn subject(&self) {}
    fn join(_: Global, _: Global) -> Got<Global> {
        Err(refuse("a name stands for one thing"))
    }
}

/// That what was written, elaborated against the type expected, fills a
/// cell that stands for it where it is used.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Postponed {
    pub elaborate: Elaborate,
    pub cell: Cell,
}

impl Question for Postponed {
    type Answer = ();
    type Subject = Term;
    const NAME: &'static str = "postponed";
    fn subject(&self) -> Term {
        self.elaborate.of
    }
    /// Whatever was written: elaborated, its value fills the cell.
    fn otherwise<L: Language>(self, cx: &mut Cx<L>) -> Got<()> {
        let elaborated = cx.ask(self.elaborate)?;
        let value = cx.value(elaborated.term);
        cx.tell(Filled { cell: self.cell }, value)
    }
}

/// That the elaborator searches: in force beneath a search, where
/// comparing decides no blank, so a search does not decide one by its
/// first try. A context that flows down, not a field of each question.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Searching;

/// That a cell is not known yet, and may be filled by comparing.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Unknown {
    pub cell: Cell,
}

impl Question for Unknown {
    type Answer = ();
    type Subject = ();
    const NAME: &'static str = "unknown";
    fn subject(&self) {}
}

// ------------------------------------------------------------- the blocks

/// Elaborates a block into what the kernel is shown: a defined block, or
/// with no body a declared one. The name stands for the block from here
/// on, inside its own body too. Where there is no term to hand on,
/// nothing of the try is left.
pub fn define<L: Language>(cx: &mut Cx<L>, name: &'static str, type_: Term, body: Option<Term>) -> Got<Term> {
    cx.attempt(|cx| defined(cx, name, type_, body))
}

fn defined<L: Language>(cx: &mut Cx<L>, name: &'static str, type_: Term, body: Option<Term>) -> Got<Term> {
    let (block, root) = (cell(0), cell(0));
    cx.within(Some(Within { block, root }), |cx| elaborated(cx, name, block, root, type_, body))
}

/// The block elaborated, with the block in work in force.
fn elaborated<L: Language>(cx: &mut Cx<L>, name: &'static str, block: Cell, root: Cell, type_: Term, body: Option<Term>) -> Got<Term> {
    let top = Elaborate { of: type_, names: Scope::empty(), expected: None };
    let (type_, _) = type_written(cx, top)?;
    let expected = cx.value(type_);
    let declared = abstracted(type_, root).alone();
    cx.tell(GlobalOf { name }, Global::Block { cell: block, type_: declared })?;
    cx.tell(BlockOf { cell: block }, Block { type_: declared, declared: body.is_none() })?;
    let mut asked = vec![top];
    let body = match body {
        Some(body) => {
            let question = top.of(body, Some(expected));
            asked.push(question);
            Some(cx.ask(question)?.term)
        }
        None => None,
    };
    let mut decided: Map<Cell, Value> = Map::default();
    for question in asked {
        for (unknown, ()) in cx.told::<Unknown, _>(question)? {
            match cx.ask(Filled { cell: unknown.cell }) {
                Ok(value) => decided.insert(unknown.cell, value),
                Err(Stop::Waits(_)) => return Err(refuse("the program does not decide what was left blank")),
                Err(stop) => return Err(stop),
            };
        }
    }
    let solved = |cell: Cell, depth: u32| decided.get(&cell).map(|&value| quote(value, depth));
    let type_ = rewrite(type_, 0, &solved);
    Ok(match body {
        Some(body) => make(Defined { cell: block, root, type_, body: rewrite(body, 0, &solved) }),
        None => make(Declared { cell: block, root, type_ }),
    })
}

/// A name that stands for a term the kernel has a rule for.
pub fn name<L: Language>(cx: &mut Cx<L>, name: &'static str, term: Term, type_: Value) -> Got<()> {
    cx.tell(GlobalOf { name }, Global::Built(Elaborated { term, type_ }))
}

/// The cell of a block, by its name.
pub fn block<L: Language>(cx: &mut Cx<L>, name: &'static str) -> Option<Cell> {
    match cx.ask(GlobalOf { name }) {
        Ok(Global::Block { cell, .. }) => Some(cell),
        _ => None,
    }
}

/// The reading of the block in work, and a new site of it: a cell nobody
/// fills.
pub fn site<L: Language>(cx: &mut Cx<L>) -> Got<(Term, Cell)> {
    Ok((Term::reference(in_work(cx)?.root), cell(0)))
}

/// The term of a type, and its sort.
pub fn type_written<L: Language>(cx: &mut Cx<L>, question: Elaborate) -> Got<(Term, Value)> {
    let elaborated = cx.ask(Elaborate { expected: None, ..question })?;
    Ok((elaborated.term, sort_of_value(cx, elaborated.type_)?))
}

// ------------------------------------------------------------------ writing

/// A `Type` is the sort of a level, which is the sort one level above.
fn write_universe<L: Language>(question: Elaborate, _: Universe, cx: &mut Cx<L>) -> Got<Elaborated> {
    let level = cx.ask(LevelOf { of: question.of })?;
    let level_value = cx.value(level);
    let above = cx.ask(Raised { level: level_value })?;
    Ok(Elaborated { term: make(Sort { level }), type_: make(Sort { level: above }) })
}

fn write_name<L: Language>(question: Elaborate, name: Name, cx: &mut Cx<L>) -> Got<Elaborated> {
    if let Some(index) = question.names.entries().iter().rev().position(|&entry| entry == name.text) {
        let depth = cx.depth();
        let type_ = cx.entry(depth - 1 - index as u32).ok_or(refuse("a name with no type"))?;
        return Ok(Elaborated { term: Term::variable(index as u32), type_ });
    }
    match cx.ask(GlobalOf { name: name.text }) {
        Err(Stop::Waits(_)) => Err(refuse("a name that nothing binds")),
        Err(stop) => Err(stop),
        Ok(Global::Built(elaborated)) => Ok(elaborated),
        Ok(Global::Block { cell, type_ }) => {
            let (root, site) = site(cx)?;
            let instance = if in_work(cx)?.block == cell { root } else { make(Instance { under: root, site }) };
            let term = make(Read { definition: Term::reference(cell), instance });
            let reading = cx.value(instance);
            Ok(Elaborated { term, type_: type_.given(reading) })
        }
    }
}

fn write_arrow<L: Language>(question: Elaborate, arrow: Arrow<Term>, cx: &mut Cx<L>) -> Got<Elaborated> {
    let (parameter, left) = type_written(cx, question.of(arrow.parameter, None))?;
    let parameter_value = cx.value(parameter);
    let inner = question.named(arrow.name)?;
    let (result, right) = cx.scope(|cx| {
        cx.bind(parameter_value)?;
        type_written(cx, inner.of(arrow.result, None))
    })?;
    let term = make(FunctionType { first: arrow.first, parameter, result: Body::under(result) });
    Ok(Elaborated { term, type_: joined(cx, left, right)? })
}

fn write_lambda<L: Language>(question: Elaborate, lambda: Lambda<Term>, cx: &mut Cx<L>) -> Got<Elaborated> {
    let Some(whole) = question.expected else {
        return Err(refuse("a function needs the type expected of it"));
    };
    let whole_head = cx.head(whole)?;
    if let Some(waiting) = whole_head.is::<Waiting>() {
        cx.ask(Filled { cell: waiting.cell })?;
    }
    let Some(expected) = whole_head.is::<FunctionType<Value>>() else {
        return Err(refuse("a function is written where no function is expected"));
    };
    let inner = question.named(lambda.name)?;
    let body = cx.scope(|cx| {
        let variable = cx.bind(expected.parameter)?;
        cx.ask(inner.of(lambda.body, Some(expected.result.given(variable))))
    })?;
    Ok(Elaborated { term: make(Function { body: Body::under(body.term) }), type_: whole })
}

/// The argument of a call against the parameter. Where it cannot be
/// elaborated until something not told yet is, a cell not known yet
/// stands for it, and that the argument fills the cell is told.
fn argument<L: Language>(question: Elaborate, written: Term, parameter: Value, cx: &mut Cx<L>) -> Got<Term> {
    let against = question.of(written, Some(parameter));
    match cx.ask(against) {
        Ok(elaborated) => Ok(elaborated.term),
        Err(Stop::Waits(_)) => {
            let stands = cell(cx.depth());
            cx.tell(Unknown { cell: stands }, ())?;
            cx.tell(Postponed { elaborate: against, cell: stands }, ())?;
            Ok(Term::reference(stands))
        }
        Err(stop) => Err(stop),
    }
}

fn write_apply<L: Language>(question: Elaborate, apply: Apply<Term>, cx: &mut Cx<L>) -> Got<Elaborated> {
    let function = cx.ask(question.of(apply.function, None))?;
    let Some(function_type) = cx.head(function.type_)?.is::<FunctionType<Value>>() else {
        return Err(refuse("what is called is not a function"));
    };
    let argument = argument(question, apply.argument, function_type.parameter, cx)?;
    let type_ = function_type.result.given(cx.value(argument));
    Ok(Elaborated { term: make(Call { function: function.term, argument }), type_ })
}

fn write_backwards<L: Language>(question: Elaborate, backwards: Backwards<Term>, cx: &mut Cx<L>) -> Got<Elaborated> {
    let apply = make(Apply { function: backwards.function, argument: backwards.argument });
    let right = cx.ask(question.of(apply, None))?;
    let Some(call) = right.term.is::<Call<Term>>() else { return Ok(right) };
    Ok(Elaborated { term: make(Call { function: call.argument, argument: call.function }), type_: right.type_ })
}

fn write_blank<L: Language>(question: Elaborate, _: Blank, cx: &mut Cx<L>) -> Got<Elaborated> {
    let Some(expected) = question.expected else {
        return Err(refuse("a blank needs the type expected of it"));
    };
    let unknown = cell(cx.depth());
    cx.tell(Unknown { cell: unknown }, ())?;
    Ok(Elaborated { term: Term::reference(unknown), type_: expected })
}

fn write_number<L: Language>(_: Elaborate, number: Number, _: &mut Cx<L>) -> Got<Elaborated> {
    let term = (0..number.value).fold(make(Zero), |of, _| make(Successor { of }));
    Ok(Elaborated { term, type_: make(Natural) })
}

fn write_cases<L: Language>(question: Elaborate, cases: Cases<Term>, cx: &mut Cx<L>) -> Got<Elaborated> {
    let Some(expected) = question.expected else {
        return Err(refuse("cases need the type expected of them"));
    };
    let natural = make(Natural);
    let on = cx.ask(question.of(cases.on, Some(natural)))?;
    let taken = taken(cx, on.term);
    let zero = branch(cx, taken, make(Zero), |cx| cx.ask(question.of(cases.zero, Some(expected))))?;
    let inner = question.named(cases.name)?;
    let successor = cx.scope(|cx| {
        let variable = cx.bind(natural)?;
        branch(cx, taken, make(Successor { of: variable }), |cx| cx.ask(inner.of(cases.successor, Some(expected))))
    })?;
    let result = quote(expected, cx.depth());
    let term = make(Match { on: on.term, result, zero: zero.term, successor: Body::under(successor.term) });
    Ok(Elaborated { term, type_: expected })
}

fn write_pick<L: Language>(question: Elaborate, pick: Pick<Term>, cx: &mut Cx<L>) -> Got<Elaborated> {
    let Some(expected) = question.expected else {
        return Err(refuse("a pick needs the type expected of it"));
    };
    let flag = cx.ask(question.of(pick.flag, Some(make(Flag))))?;
    let taken = taken(cx, flag.term);
    let off = branch(cx, taken, make(Off), |cx| cx.ask(question.of(pick.off, Some(expected))))?;
    let on = branch(cx, taken, make(On), |cx| cx.ask(question.of(pick.on, Some(expected))))?;
    let result = quote(expected, cx.depth());
    Ok(Elaborated { term: make(Choose { flag: flag.term, result, off: off.term, on: on.term }), type_: expected })
}

fn write_found<L: Language>(question: Elaborate, _: Found, cx: &mut Cx<L>) -> Got<Elaborated> {
    let Some(expected) = question.expected else {
        return Err(refuse("what is to be found needs the type expected of it"));
    };
    let type_ = cx.head(expected)?;
    let term = cx.ask(Find { type_, names: question.names })?;
    Ok(Elaborated { term, type_: expected })
}

fn write_either<L: Language>(question: Elaborate, either: Either<Term>, cx: &mut Cx<L>) -> Got<Elaborated> {
    cx.ask(question.of(either.first, question.expected)).or_else(|_| cx.ask(question.of(either.second, question.expected)))
}

// --------------------------------------------------------------- comparing

/// Fills a cell that is not known yet with what it is compared to.
fn solve<L: Language>(cell: Cell, value: Value, cx: &mut Cx<L>) -> Got<()> {
    cx.ask(Unknown { cell })?;
    if cx.context::<Searching>().is_some() {
        cx.ask(Filled { cell })?;
    }
    if value.reach() > cell.depth() {
        return Err(refuse("what would fill a blank mentions a variable the blank cannot"));
    }
    if mentions(value, cell) {
        return Err(refuse("what would fill a blank mentions the blank"));
    }
    cx.tell(Filled { cell }, value)
}

fn equal_unknown_and_other<L: Language>(_: Equal, pair: (Waiting, Value), cx: &mut Cx<L>) -> Got<()> {
    solve(pair.0.cell, pair.1, cx)
}

fn equal_other_and_unknown<L: Language>(_: Equal, pair: (Value, Waiting), cx: &mut Cx<L>) -> Got<()> {
    solve(pair.1.cell, pair.0, cx)
}

fn equal_unknowns<L: Language>(_: Equal, pair: (Waiting, Waiting), cx: &mut Cx<L>) -> Got<()> {
    let (left, right) = pair;
    cx.attempt(|cx| solve(left.cell, right.value(), cx)).or_else(|_| solve(right.cell, left.value(), cx))
}

fn equal_unknown_and_function<L: Language>(_: Equal, pair: (Waiting, Function<Value>), cx: &mut Cx<L>) -> Got<()> {
    solve(pair.0.cell, make(pair.1), cx)
}

fn equal_function_and_unknown<L: Language>(_: Equal, pair: (Function<Value>, Waiting), cx: &mut Cx<L>) -> Got<()> {
    solve(pair.1.cell, make(pair.0), cx)
}

// ----------------------------------------------------------------- finding

fn find_natural<L: Language>(_: Find, _: Natural, _: &mut Cx<L>) -> Got<Term> {
    Ok(make(Zero))
}

fn find_function<L: Language>(question: Find, function_type: FunctionType<Value>, cx: &mut Cx<L>) -> Got<Term> {
    let (names, _) = question.names.bind("")?;
    let body = cx.scope(|cx| {
        let variable = cx.bind(function_type.parameter)?;
        cx.ask(Find { type_: function_type.result.given(variable), names })
    })?;
    Ok(make(Function { body: Body::under(body) }))
}

/// A value of any other type: the innermost open variable of the type.
fn find_among_variables<L: Language>(_: Find, wanted: Value, cx: &mut Cx<L>) -> Got<Term> {
    let depth = cx.depth();
    for index in 0..depth {
        let found = cx.entry(depth - 1 - index).ok_or(refuse("a variable with no type"))?;
        let subject = cx.value(Term::variable(index));
        if cx.within(Some(Searching), |cx| cx.ask(Fits { subject, found, expected: wanted })).is_ok() {
            return Ok(Term::variable(index));
        }
    }
    Err(refuse("nothing of the type is at hand"))
}

/// The elaborator: its own rules, and the kernel's comparisons.
pub fn elaborator<L: Language>(app: App<L, impl Rules<L>>) -> App<L, impl Rules<L>> {
    app.add_plugin(comparisons)
        .answer(write_name)
        .answer(write_universe)
        .answer(write_arrow)
        .answer(write_lambda)
        .answer(write_apply)
        .answer(write_backwards)
        .answer(write_blank)
        .answer(write_number)
        .answer(write_cases)
        .answer(write_pick)
        .answer(write_found)
        .answer(write_either)
        .answer(equal_unknown_and_other)
        .answer(equal_other_and_unknown)
        .answer(equal_unknowns)
        .answer(equal_unknown_and_function)
        .answer(equal_function_and_unknown)
        .answer(find_natural)
        .answer(find_function)
        .answer(find_among_variables)
}
