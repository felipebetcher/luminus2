//! The kernel: what is valid.
//!
//! It answers three questions and no other. `Type` is asked of a finished
//! term, `Equal` of two values, `Step` of a use of what was made. It does
//! not search (`Found` is a type with no value), and nothing here fills
//! a cell but `admit`, which fills the cell of a block once the block was
//! typed, counted and its levels checked.
//!
//! Each kind of term is one struct, the same for the term and its value,
//! with one function that says its parts.
//!
//! **Levels** (`levels.rs`). A block is typed with its own reading an
//! empty cell, its root. The rules write a fact of each two sorts they
//! compare; when the block is typed the kernel hands the facts to the
//! search its proposer gave, writes what the block states and checks it
//! by lookups. Then it makes the block a function of its root, so each
//! mention reads it at levels of its own.
//!
//! **Classes and the count** (`usage.rs`). The class of a type is read
//! from the type as a value (`class_of`). No rule here counts: each
//! writes events to a log, and `admit` replays the log of a block when
//! the block is whole.
//!
//! A function type states its kind on each binder, and the first binder
//! says where the function begins: the kind is checked there against
//! what the binders and the result give (`found_kind`).
//!
//! Every state is one of the engine's containers, listed in `Kernel`:
//! what a failed block wrote is taken back, and what a kept answer wrote
//! is written again, by the engine.
//!
//! Time: a rule is O(its parts) and one event for each. The class of a
//! type is O(the calls at its head). What a block states is checked in
//! one lookup for each edge.

use std::rc::Rc;

use crate::engine::{
    Cell, Closure, Comparing, Context, Entry, Environment, Equal, Fit, Free, Got, Has, Law, List, Map, Never, Parts, Phase, Reaches,
    Reference, Relation, Rule, Scope, Shaped, Step, StepRule, Stop, Table, Term, Type, Value, Variable, Waiting, evaluate, fill, fresh,
    make,
};
use crate::levels::{
    Above, Declarations, Declared, Facts, Highest, Lowest, Mention, Ranks, Statements, abstracted, at_most, parts, sites, state,
};
use crate::usage::{Class, Event, Kind, Log, TypeClass, replay};

// ---------------------------------------------------------------- the kinds

/// The type of the types of a level, or of those of a class among them.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Sort<P: Phase> {
    pub class: Option<Class>,
    pub level: P,
}

/// The type of a function, one binder of it: the result may mention the
/// argument. `first` says a function begins at this binder.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct FunctionType<P: Phase> {
    pub kind: Kind,
    pub first: bool,
    pub mark: Option<Class>,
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

/// A mention of a block, read under an instance.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Read<P: Phase> {
    pub definition: P,
    pub instance: P,
}

/// What an admitted block is: its body as a function of its reading.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Leveled<P: Phase> {
    pub body: P::Under,
}

/// The natural numbers: no value of them is in the program.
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

/// A type of two values that are in the program and copied.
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

impl<P: Phase> Shaped<P> for Sort<P> {
    const NAME: &'static str = "sort";
    type In<Q: Phase> = Sort<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Sort<Q> {
        Sort { class: self.class, level: parts.piece(self.level) }
    }
}

impl<P: Phase> Shaped<P> for FunctionType<P> {
    const NAME: &'static str = "function type";
    type In<Q: Phase> = FunctionType<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> FunctionType<Q> {
        FunctionType {
            kind: self.kind,
            first: self.first,
            mark: self.mark,
            parameter: parts.piece(self.parameter),
            result: parts.under(self.result),
        }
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

impl<P: Phase> Shaped<P> for Read<P> {
    const NAME: &'static str = "read";
    type In<Q: Phase> = Read<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Read<Q> {
        Read { definition: parts.used(self.definition), instance: parts.piece(self.instance) }
    }
}

impl<P: Phase> Shaped<P> for Leveled<P> {
    const NAME: &'static str = "block";
    type In<Q: Phase> = Leveled<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Leveled<Q> {
        Leveled { body: parts.under(self.body) }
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

fn read_of_block(step: Step<Read<Value>, Leveled<Value>>) -> Value {
    step.made.body.given(step.use_of.instance)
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
        Step::rule(read_of_block),
        Step::rule(match_of_zero),
        Step::rule(match_of_successor),
        Step::rule(choose_of_off),
        Step::rule(choose_of_on),
    ]
}

// --------------------------------------------------------------- comparing

/// Two sorts are one where their classes are and their levels are; one
/// fits another where its level is at most the other's.
fn equal_sorts<L: Law, F>(question: Equal<Sort<Value>, Sort<Value>>, context: &mut Comparing<L>) -> Got<()>
where
    L::Compared: Has<Facts, F>,
{
    let (left, right) = (question.left, question.right);
    if left.class != right.class {
        return Err(Stop::Wrong("the two sorts select different classes"));
    }
    let facts = context.state_mut::<Facts, _>();
    at_most(left.level, 0, right.level, facts)?;
    match question.relation {
        Relation::Fits => Ok(()),
        Relation::Same => at_most(right.level, 0, left.level, facts),
    }
}

/// Two function types are one binder for binder, mark for mark, of one
/// kind; one fits another by its result.
fn equal_function_types<L: Law>(question: Equal<FunctionType<Value>, FunctionType<Value>>, context: &mut Comparing<L>) -> Got<()> {
    let (left, right) = (question.left, question.right);
    if left.kind.erased() != right.kind.erased() || left.mark != right.mark || left.first != right.first {
        return Err(Stop::Wrong("the two function types differ in a mark or in their kind"));
    }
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

/// Two mentions that do not unfold are one where they are of one block
/// and read it at one instance, or the block has no body: its levels are
/// irrelevant.
fn equal_reads<L: Law, D>(question: Equal<Read<Value>, Read<Value>>, context: &mut Comparing<L>) -> Got<()>
where
    L::Compared: Has<Declarations, D>,
{
    let (left, right) = (question.left, question.right);
    context.same(left.definition, right.definition)?;
    let declared = |cell: Cell| context.state::<Declarations, _>().contains(&cell);
    if left.definition.is::<Waiting>().is_some_and(|waiting| declared(waiting.cell)) {
        return Ok(());
    }
    context.same(left.instance, right.instance)
}

/// How two values of the language are compared, where part by part is
/// not the answer. Written once for every law whose comparing keeps facts
/// of levels and knows the blocks declared.
pub fn comparisons<L: Law, F, D>() -> Vec<Rule<L>>
where
    L::Compared: Has<Facts, F> + Has<Declarations, D>,
{
    vec![
        Equal::rule(equal_sorts),
        Equal::rule(equal_function_types),
        Equal::rule(equal_functions),
        Equal::rule(equal_function_and_other),
        Equal::rule(equal_other_and_function),
        Equal::rule(equal_reads),
    ]
}

// --------------------------------------------------------------- the class

/// What a context knows that the class of a type reads.
pub trait Classes {
    /// The class of a type headed by the variable at a level: what the
    /// sort its type ends in selects.
    fn selects(&self, level: u32) -> Option<TypeClass>;
    /// The mark of the sort the declared type of a block ends in, where
    /// it ends in one. None where the cell is of no block.
    fn ends(&self, block: Cell) -> Option<Option<Option<Class>>>;
    /// How many variables are open.
    fn depth(&self) -> u32;
}

/// The mark of the sort a type ends in, past its binders, where it ends
/// in one: what a variable or a block of this type selects.
pub fn ending(mut type_: Value) -> Got<Option<Option<Class>>> {
    loop {
        if let Some(sort) = type_.is::<Sort<Value>>() {
            return Ok(Some(sort.class));
        }
        let Some(function) = type_.is::<FunctionType<Value>>() else { return Ok(None) };
        type_ = function.result.given(fresh(function.result, function.result)?);
    }
}

/// The class of a type, read from the type as a value. `opened` are
/// variables opened past those of the context, each with what it
/// selects. What is not known counts as used once and in the program.
pub fn class_of(type_: Value, context: &impl Classes, opened: &[(u32, TypeClass)]) -> Got<TypeClass> {
    if type_.is::<Sort<Value>>().is_some() || type_.is::<Natural>().is_some() {
        return Ok(TypeClass::GHOST);
    }
    if let Some(function) = type_.is::<FunctionType<Value>>() {
        return Ok(if function.kind.erased() { TypeClass::GHOST } else { TypeClass::FREE });
    }
    if type_.is::<Flag>().is_some() {
        return Ok(TypeClass::FREE);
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
        let opened = opened.iter().find(|(level, _)| *level == variable.level).map(|(_, selects)| *selects);
        return Ok(opened.or_else(|| context.selects(variable.level)).unwrap_or(TypeClass::UNKNOWN));
    }
    if let Some(waiting) = head.is::<Waiting>() {
        return match context.ends(waiting.cell) {
            Some(Some(Some(class))) => Ok(TypeClass::stated(class)),
            Some(_) => Ok(TypeClass::UNKNOWN),
            None => Err(Stop::Waits(waiting.cell)),
        };
    }
    Ok(TypeClass::UNKNOWN)
}

/// What a variable of a type selects, where the type ends in a sort.
pub fn selected(type_: Value) -> Got<TypeClass> {
    Ok(ending(type_)?.map_or(TypeClass::UNKNOWN, TypeClass::selected))
}

/// The kind the binders and the result of a function give, read at the
/// first binder: erased where the result is a type, or where the result
/// is of class `ghost` and no binder is of a type known to be used once.
/// `checked` says each later binder must state the kind the first does.
pub fn found_kind(first: FunctionType<Value>, context: &impl Classes, checked: bool) -> Got<Kind> {
    let mut opened = Vec::new();
    let (mut binder, mut once) = (first, false);
    let mut depth = context.depth();
    let result = loop {
        let class = class_of(binder.parameter, context, &opened)?;
        once |= binder.mark == Some(Class::Tracked) || class.marked(binder.mark).known_used_once();
        let variable = fresh(Open(depth), binder.result)?;
        let level = variable.is::<Free>().expect("a variable just opened").level;
        opened.push((level, selected(binder.parameter)?));
        depth = level + 1;
        let result = binder.result.given(variable);
        match result.is::<FunctionType<Value>>() {
            Some(next) if !next.first => {
                if checked && next.kind != first.kind {
                    return Err(Stop::Wrong("the binders of one function state different kinds"));
                }
                binder = next;
            }
            _ => break result,
        }
    };
    if result.is::<Sort<Value>>().is_some() {
        return Ok(Kind::Erased);
    }
    Ok(if class_of(result, context, &opened)? != TypeClass::GHOST || once { Kind::Runs } else { Kind::Erased })
}

/// As many variables as are open: a variable opened past them is new.
struct Open(u32);

impl Reaches for Open {
    fn reach(&self) -> u32 {
        self.0
    }
}

// ------------------------------------------------------------- the context

/// The law of the kernel.
pub struct Kernel;

/// What the kernel knows of an open variable.
pub struct Bound {
    pub type_: Value,
    /// What a type headed by the variable is classed as.
    pub selects: TypeClass,
}

/// A block shown to the kernel.
#[derive(Clone, Copy)]
pub struct Block {
    /// The declared type, as a function of the reading.
    type_: Closure,
    /// The mark of the sort the declared type ends in, where it does.
    ends: Option<Option<Class>>,
}

/// A block the kernel began to admit, and its own reading. The last one
/// begun is the block in work.
#[derive(Clone, Copy)]
pub struct Begun {
    cell: Cell,
    root: Cell,
}

pub type Blocks = Table<Cell, Block>;

impl Law for Kernel {
    type Subject = Term;
    type Typed = Value;
    type Found = Never;
    type Compared = (Facts, (Declarations, ()));
    type Typing = (Scope<Bound>, (Blocks, (Statements, (Log, (List<Begun>, (List<Mention>, ()))))));
}

impl Classes for Context<Kernel> {
    fn selects(&self, level: u32) -> Option<TypeClass> {
        self.state::<Scope<Bound>, _>().entries().get(level as usize).map(|bound| bound.selects)
    }
    fn ends(&self, block: Cell) -> Option<Option<Option<Class>>> {
        self.state::<Blocks, _>().get(&block).map(|block| block.ends)
    }
    fn depth(&self) -> u32 {
        self.state::<Scope<Bound>, _>().depth()
    }
}

/// How many events a log holds, each kept part once.
fn written(entries: &[Entry<Event>], seen: &mut Map<*const Entry<Event>, ()>) -> usize {
    let kept = |entry: &Entry<Event>| match entry {
        Entry::Kept(kept) if seen.insert(kept.as_ptr(), ()).is_none() => written(kept, seen),
        _ => 0,
    };
    entries.len() + entries.iter().map(kept).sum::<usize>()
}

/// A block, as the kernel is shown it: what an elaborator hands on. With
/// no body it is declared: a type or a function the language is given.
pub struct Definition {
    pub cell: Cell,
    /// The reading of the block itself, which its terms mention.
    pub root: Cell,
    pub type_: Term,
    pub body: Option<Term>,
    /// The search for the ranks of its levels.
    pub ranks: Box<dyn Ranks>,
}

/// What admitting a block came to.
pub struct Admitted {
    /// How many edges between levels the block states.
    pub edges: usize,
    /// How many levels it raised above what the blocks it reads give.
    pub raised: usize,
    /// How many events its rules wrote.
    pub events: usize,
}

/// Types a block, checks its levels, counts its uses and, where all
/// pass, fills its cell. Where one does not, nothing of the block is
/// left.
pub fn admit(context: &mut Context<Kernel>, definition: Definition) -> Got<Admitted> {
    context.attempt(|context| admitted(context, definition))
}

fn admitted(context: &mut Context<Kernel>, definition: Definition) -> Got<Admitted> {
    let Definition { cell, root, type_, body, ranks } = definition;
    let blocks = context.state::<Blocks, _>();
    if root.content().is_some() || cell.content().is_some() || blocks.contains(&cell) || blocks.contains(&root) {
        return Err(Stop::Wrong("the cells of a block are its own"));
    }
    let facts = context.state::<Facts, _>().place();
    let log = context.state::<Log, _>().place();
    let mentions = context.state::<List<Mention>, _>().place();
    context.state_mut::<List<Begun>, _>().push(Begun { cell, root });
    level_of(context, type_)?;
    let expected = evaluate(type_, Environment::EMPTY);
    context.state_mut::<Blocks, _>().add(cell, Block { type_: abstracted(type_, root).alone(), ends: ending(expected)? });
    if let Some(body) = body {
        context.type_of(body, Some(expected))?;
    }
    let stated = {
        let (mut found, mut read) = (Vec::new(), Vec::new());
        context.state::<Facts, _>().each_once(facts, |fact| found.push(fact));
        context.state::<List<Mention>, _>().each_once(mentions, |mention| read.push(mention));
        state(root, found, read, ranks, context.state::<Statements, _>())?
    };
    if body.is_some() {
        replay(context.state::<Log, _>().since(log)).map_err(|fault| Stop::Wrong(fault.says()))?;
    } else {
        context.state_mut::<Declarations, _>().add(cell, Declared);
    }
    let events = written(context.state::<Log, _>().since(log), &mut Map::default());
    let admitted = Admitted { edges: stated.edges(), raised: stated.raised(), events };
    context.state_mut::<Statements, _>().add(cell, Rc::new(stated));
    if let Some(body) = body {
        fill(cell, make(Leveled { body: abstracted(body, root).alone() }))?;
    }
    Ok(admitted)
}

fn log(context: &mut Context<Kernel>) -> &mut Log {
    context.state_mut::<Log, _>()
}

/// The level of a type. Nothing inside a type is counted.
fn level_of(context: &mut Context<Kernel>, type_: Term) -> Got<Value> {
    log(context).push(Event::EnterErased);
    let found = context.type_of(type_, None)?;
    log(context).push(Event::Leave);
    match found.is::<Sort<Value>>() {
        Some(sort) => Ok(sort.level),
        None => Err(Stop::Wrong("what stands for a type is not one")),
    }
}

fn value(context: &Context<Kernel>, term: Term) -> Value {
    evaluate(term, context.state::<Scope<Bound>, _>().environment())
}

fn bound(type_: Value) -> Got<Bound> {
    Ok(Bound { type_, selects: selected(type_)? })
}

/// The block in work.
fn in_work(context: &Context<Kernel>) -> Got<Begun> {
    context.state::<List<Begun>, _>().last().copied().ok_or(Stop::Wrong("no block is in work"))
}

/// A type fits a sort where its level is at most the sort's and its class
/// is one the sort holds. Anything else fits by comparing.
fn fit_sort(question: Fit<Kernel, Sort<Value>>, context: &mut Context<Kernel>) -> Got<()> {
    let wanted = question.expected;
    let Some(found) = question.typed.is::<Sort<Value>>() else {
        return context.fits(question.typed, make(wanted));
    };
    at_most(found.level, 0, wanted.level, context.comparing().state_mut::<Facts, _>())?;
    if wanted.class.is_some() && !class_of(value(context, question.of), context, &[])?.belongs(wanted.class) {
        return Err(Stop::Wrong("the class of a type is not one the sort holds"));
    }
    Ok(())
}

// ------------------------------------------------------------------ typing

fn type_of_variable(question: Type<Variable>, context: &mut Context<Kernel>) -> Got<Value> {
    let Some(bound) = context.state::<Scope<Bound>, _>().entry(question.of.index) else {
        return Err(Stop::Wrong("a variable that nothing binds"));
    };
    let type_ = bound.type_;
    log(context).push(Event::Use { index: question.of.index });
    Ok(type_)
}

/// A mention of a block: of the block in work at its own reading, or of
/// an admitted block at the reading one site longer.
fn type_of_read(question: Type<Read<Term>>, context: &mut Context<Kernel>) -> Got<Value> {
    let Some(reference) = question.of.definition.is::<Reference>() else {
        return Err(Stop::Wrong("what is read under an instance is no block"));
    };
    let instance = value(context, question.of.instance);
    let named = sites(instance)?;
    let work = in_work(context)?;
    if named.root != work.root {
        return Err(Stop::Wrong("a block is read under a reading of another block"));
    }
    match named.path.as_slice() {
        [] if work.cell == reference.cell => {}
        [site] if work.cell != reference.cell => {
            context.state_mut::<List<Mention>, _>().push(Mention { root: work.root, site: *site, block: reference.cell })
        }
        _ => return Err(Stop::Wrong("a mention reads a block one site under the block in work")),
    }
    let block = context.state::<Blocks, _>().get(&reference.cell).ok_or(Stop::Wrong("a cell that is of no block"))?;
    Ok(block.type_.given(instance))
}

fn type_of_sort(question: Type<Sort<Term>>, context: &mut Context<Kernel>) -> Got<Value> {
    let level = value(context, question.of.level);
    let work = in_work(context)?;
    for (named, _) in parts(level)? {
        if named.is_some_and(|named| named.root != work.root) {
            return Err(Stop::Wrong("a sort names a level of another block"));
        }
    }
    Ok(make(Sort { class: None, level: make(Above { of: level }) }))
}

fn type_of_function_type(question: Type<FunctionType<Term>>, context: &mut Context<Kernel>) -> Got<Value> {
    let function_type = question.of;
    let parameter_level = level_of(context, function_type.parameter)?;
    let bound = bound(value(context, function_type.parameter))?;
    let (result_level, _) = context.bind(bound, |context, _| level_of(context, function_type.result.term()))?;
    if function_type.first {
        let whole = value(context, make(function_type)).is::<FunctionType<Value>>().expect("a function type comes to one");
        let found = found_kind(whole, context, true)?;
        if function_type.kind != Kind::Ghost && function_type.kind != found {
            return Err(Stop::Wrong("a function type states a kind its binders and its result do not give"));
        }
    }
    Ok(make(Sort { class: None, level: make(Highest { left: parameter_level, right: result_level }) }))
}

/// A function has the type expected of it: the kind, the mark and the
/// type of its binder are that type's.
fn type_of_function(question: Type<Function<Term>>, context: &mut Context<Kernel>) -> Got<Value> {
    let Some(whole) = question.expected else {
        return Err(Stop::Wrong("a function is typed against the type expected of it"));
    };
    let Some(expected) = whole.is::<FunctionType<Value>>() else {
        return Err(Stop::Wrong("a function stands where no function is expected"));
    };
    log(context).push(Event::Function { kind: expected.kind });
    let class = class_of(expected.parameter, context, &[])?;
    let bound = bound(expected.parameter)?;
    context.bind(bound, |context, variable| {
        log(context).push(Event::Bind { class, mark: expected.mark });
        let result = expected.result.given(variable);
        let class = class_of(result, context, &[])?;
        log(context).push(Event::EnterResult { class });
        context.type_of(question.of.body.term(), Some(result))?;
        log(context).push(Event::Leave);
        Ok(())
    })?;
    log(context).push(Event::EndFunction);
    Ok(whole)
}

/// A call: each argument stands where the binder it is given to holds
/// it, and the class is that of the binder's type at this call.
fn type_of_call(question: Type<Call<Term>>, context: &mut Context<Kernel>) -> Got<Value> {
    let call = question.of;
    log(context).push(Event::EnterCallee);
    let function = context.type_of(call.function, None)?;
    log(context).push(Event::Leave);
    let Some(function_type) = function.is::<FunctionType<Value>>() else {
        return Err(Stop::Wrong("what is called is not a function"));
    };
    let entered = match function_type.kind.erased() {
        true => Event::EnterErased,
        false => Event::EnterHeld { class: class_of(function_type.parameter, context, &[])?, mark: function_type.mark },
    };
    log(context).push(entered);
    context.type_of(call.argument, Some(function_type.parameter))?;
    log(context).push(Event::Leave);
    Ok(function_type.result.given(value(context, call.argument)))
}

fn type_of_natural(_: Type<Natural>, _: &mut Context<Kernel>) -> Got<Value> {
    Ok(make(Sort { class: None, level: make(Lowest) }))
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
    level_of(context, matched.result)?;
    let result = value(context, matched.result);
    let natural = make(Natural);
    log(context).push(Event::EnterTaken { class: TypeClass::GHOST, constructors: 2 });
    context.type_of(matched.on, Some(natural))?;
    log(context).extend([Event::Leave, Event::Branches, Event::Branch]);
    context.type_of(matched.zero, Some(result))?;
    log(context).extend([Event::EndBranch { bound: 0 }, Event::Branch]);
    let bound = bound(natural)?;
    context.bind(bound, |context, _| {
        log(context).push(Event::Bind { class: TypeClass::GHOST, mark: None });
        context.type_of(matched.successor.term(), Some(result))
    })?;
    log(context).extend([Event::EndBranch { bound: 1 }, Event::EndBranches]);
    Ok(result)
}

fn type_of_flag(_: Type<Flag>, _: &mut Context<Kernel>) -> Got<Value> {
    Ok(make(Sort { class: Some(Class::Free), level: make(Lowest) }))
}

fn type_of_off(_: Type<Off>, _: &mut Context<Kernel>) -> Got<Value> {
    Ok(make(Flag))
}

fn type_of_on(_: Type<On>, _: &mut Context<Kernel>) -> Got<Value> {
    Ok(make(Flag))
}

fn type_of_choose(question: Type<Choose<Term>>, context: &mut Context<Kernel>) -> Got<Value> {
    let chosen = question.of;
    level_of(context, chosen.result)?;
    let result = value(context, chosen.result);
    log(context).push(Event::EnterTaken { class: TypeClass::FREE, constructors: 2 });
    context.type_of(chosen.flag, Some(make(Flag)))?;
    log(context).extend([Event::Leave, Event::Branches, Event::Branch]);
    context.type_of(chosen.off, Some(result))?;
    log(context).extend([Event::EndBranch { bound: 0 }, Event::Branch]);
    context.type_of(chosen.on, Some(result))?;
    log(context).extend([Event::EndBranch { bound: 0 }, Event::EndBranches]);
    Ok(result)
}

/// The kernel's rules.
pub fn rules() -> Vec<Rule<Kernel>> {
    let mut rules = vec![
        Type::rule(type_of_variable),
        Type::rule(type_of_read),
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
    rules.push(Fit::rule(fit_sort));
    rules.extend(comparisons());
    rules
}
