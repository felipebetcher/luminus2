//! Typing: the base language, and what is valid of it.
//!
//! The pieces of the language are each a plain struct, the same for the
//! term and its value, with one function that says its parts. The
//! question `Type` asks the type of a term among open variables, against
//! the type expected where one is; every answer of it fits what is
//! expected (`Type::answered`), whichever rule gave it. `Equal` compares
//! two values, `Fits` says whether a subject whose type was found fits
//! the type expected. Typing never names a sort: it asks `BaseSort`,
//! `Joined` and `IsSort`, and its own universe answers them.
//!
//! **The universe of the base** has one level, `Lowest`: a sort's sort is
//! the sort one level above (`Raised`), a function type is of the sort of
//! the highest of two levels (`Highest`), and a sort fits another where
//! its level is at most the other's (`AtMost`). With one level each of
//! these is trivial, and says so where no rule answers; a feature of
//! levels answers them with levels of its own.
//!
//! A block is read under a reading: the block in work at an empty cell,
//! its root, and an admitted block at the reading one site longer. When a
//! block is admitted it is made a function of its root, so each mention
//! reads it at a reading of its own.
//!
//! A block is a node (`Defined`, `Declared`), and `admit` is typing's
//! check of it: it types the block, keeps its type among the blocks
//! admitted and fills its cell.
//!
//! Time: a rule is O(its parts).

use crate::engine::{
    App, Asked, Body, Cell, Closure, Context, Environment, Got, Handle, Language, Numbered, Parts, Phase, Question, Reference, Rules,
    Scope, Shaped, Step, StepRule, Stop, Table, Term, Value, Variable, Waiting, alike, evaluate, fill, fresh, make, no_rule, rewrite,
};

/// The first number of the kinds of this file.
const KINDS: u16 = crate::engine::FIRST_KIND;

// ---------------------------------------------------------------- the kinds

/// The type of a function, one binder of it: the result may mention the
/// argument. `first` says a function begins at this binder.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct FunctionType<P: Phase> {
    pub first: bool,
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

/// A mention of a block, read under a reading.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Read<P: Phase> {
    pub definition: P,
    pub instance: P,
}

/// A reading of a block: the mention at a site of the block read under
/// `under`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Instance<P: Phase> {
    pub under: P,
    pub site: u32,
}

/// What an admitted block is: its body as a function of its reading.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Reading<P: Phase> {
    pub body: P::Under,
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

/// A block with a body, as it is shown: its cell, its own reading, its
/// type and its body.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Defined<P: Phase> {
    pub cell: Cell,
    pub root: Cell,
    pub type_: P,
    pub body: P,
}

/// A block with no body: a type or a function the language is given.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Declared<P: Phase> {
    pub cell: Cell,
    pub root: Cell,
    pub type_: P,
}

impl<P: Phase> Numbered for FunctionType<P> {
    const KIND: u16 = KINDS + 3 * 0 + P::PHASE;
}

impl<P: Phase> Shaped<P> for FunctionType<P> {
    const NAME: &'static str = "function type";
    type In<Q: Phase> = FunctionType<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> FunctionType<Q> {
        FunctionType { first: self.first, parameter: parts.piece(self.parameter), result: parts.under(self.result) }
    }
}

impl<P: Phase> Numbered for Function<P> {
    const KIND: u16 = KINDS + 3 * 1 + P::PHASE;
}

impl<P: Phase> Shaped<P> for Function<P> {
    const NAME: &'static str = "function";
    type In<Q: Phase> = Function<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Function<Q> {
        Function { body: parts.under(self.body) }
    }
}

impl<P: Phase> Numbered for Call<P> {
    const KIND: u16 = KINDS + 3 * 2 + P::PHASE;
}

impl<P: Phase> Shaped<P> for Call<P> {
    const NAME: &'static str = "call";
    type In<Q: Phase> = Call<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Call<Q> {
        Call { function: parts.used(self.function), argument: parts.piece(self.argument) }
    }
}

impl<P: Phase> Numbered for Read<P> {
    const KIND: u16 = KINDS + 3 * 3 + P::PHASE;
}

impl<P: Phase> Shaped<P> for Read<P> {
    const NAME: &'static str = "read";
    type In<Q: Phase> = Read<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Read<Q> {
        Read { definition: parts.used(self.definition), instance: parts.piece(self.instance) }
    }
}

impl<P: Phase> Numbered for Instance<P> {
    const KIND: u16 = KINDS + 3 * 4 + P::PHASE;
}

impl<P: Phase> Shaped<P> for Instance<P> {
    const NAME: &'static str = "instance";
    type In<Q: Phase> = Instance<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Instance<Q> {
        Instance { under: parts.piece(self.under), site: self.site }
    }
}

impl<P: Phase> Numbered for Reading<P> {
    const KIND: u16 = KINDS + 3 * 5 + P::PHASE;
}

impl<P: Phase> Shaped<P> for Reading<P> {
    const NAME: &'static str = "block";
    type In<Q: Phase> = Reading<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Reading<Q> {
        Reading { body: parts.under(self.body) }
    }
}

impl Numbered for Natural {
    const KIND: u16 = KINDS + 3 * 6;
}

impl<P: Phase> Shaped<P> for Natural {
    const NAME: &'static str = "natural";
    type In<Q: Phase> = Natural;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Natural {
        self
    }
}

impl Numbered for Zero {
    const KIND: u16 = KINDS + 3 * 7;
}

impl<P: Phase> Shaped<P> for Zero {
    const NAME: &'static str = "zero";
    type In<Q: Phase> = Zero;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Zero {
        self
    }
}

impl<P: Phase> Numbered for Successor<P> {
    const KIND: u16 = KINDS + 3 * 8 + P::PHASE;
}

impl<P: Phase> Shaped<P> for Successor<P> {
    const NAME: &'static str = "successor";
    type In<Q: Phase> = Successor<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Successor<Q> {
        Successor { of: parts.piece(self.of) }
    }
}

impl<P: Phase> Numbered for Match<P> {
    const KIND: u16 = KINDS + 3 * 9 + P::PHASE;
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

impl Numbered for Flag {
    const KIND: u16 = KINDS + 3 * 10;
}

impl<P: Phase> Shaped<P> for Flag {
    const NAME: &'static str = "flag";
    type In<Q: Phase> = Flag;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Flag {
        self
    }
}

impl Numbered for Off {
    const KIND: u16 = KINDS + 3 * 11;
}

impl<P: Phase> Shaped<P> for Off {
    const NAME: &'static str = "off";
    type In<Q: Phase> = Off;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Off {
        self
    }
}

impl Numbered for On {
    const KIND: u16 = KINDS + 3 * 12;
}

impl<P: Phase> Shaped<P> for On {
    const NAME: &'static str = "on";
    type In<Q: Phase> = On;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> On {
        self
    }
}

impl<P: Phase> Numbered for Choose<P> {
    const KIND: u16 = KINDS + 3 * 13 + P::PHASE;
}

impl<P: Phase> Shaped<P> for Choose<P> {
    const NAME: &'static str = "choose";
    type In<Q: Phase> = Choose<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Choose<Q> {
        Choose { flag: parts.used(self.flag), result: parts.piece(self.result), off: parts.piece(self.off), on: parts.piece(self.on) }
    }
}

impl<P: Phase> Numbered for Defined<P> {
    const KIND: u16 = KINDS + 3 * 14 + P::PHASE;
}

impl<P: Phase> Shaped<P> for Defined<P> {
    const NAME: &'static str = "defined block";
    type In<Q: Phase> = Defined<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Defined<Q> {
        Defined { cell: self.cell, root: self.root, type_: parts.piece(self.type_), body: parts.piece(self.body) }
    }
}

impl<P: Phase> Numbered for Declared<P> {
    const KIND: u16 = KINDS + 3 * 15 + P::PHASE;
}

impl<P: Phase> Shaped<P> for Declared<P> {
    const NAME: &'static str = "declared block";
    type In<Q: Phase> = Declared<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Declared<Q> {
        Declared { cell: self.cell, root: self.root, type_: parts.piece(self.type_) }
    }
}

/// The type of the types of a level.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Sort<P: Phase> {
    pub level: P,
}

/// The lowest level: in the language with no levels, the one level.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Lowest;

impl<P: Phase> Numbered for Sort<P> {
    const KIND: u16 = KINDS + 3 * 16 + P::PHASE;
}

impl<P: Phase> Shaped<P> for Sort<P> {
    const NAME: &'static str = "sort";
    type In<Q: Phase> = Sort<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Sort<Q> {
        Sort { level: parts.piece(self.level) }
    }
}

impl Numbered for Lowest {
    const KIND: u16 = KINDS + 3 * 17;
}

impl<P: Phase> Shaped<P> for Lowest {
    const NAME: &'static str = "lowest";
    type In<Q: Phase> = Lowest;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Lowest {
        self
    }
}

// --------------------------------------------------------------- computing

fn call_of_function(step: Step<Call<Value>, Function<Value>>) -> Value {
    step.made.body.given(step.use_of.argument)
}

fn read_of_block(step: Step<Read<Value>, Reading<Value>>) -> Value {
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

// ------------------------------------------------------------ the questions

/// The types of the open variables.
pub type Types = Scope<Value>;

/// The block in work, and its own reading.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Within {
    pub block: Cell,
    pub root: Cell,
}

/// The type of a term among open variables, which fits the type expected
/// where one is.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Type {
    pub of: Term,
    pub scope: Types,
    pub expected: Option<Value>,
    pub within: Within,
}

impl Type {
    /// The same question about a part, against a type expected or none.
    pub fn of(self, of: Term, expected: Option<Value>) -> Type {
        Type { of, expected, ..self }
    }
    /// The same question about a part under one more variable.
    pub fn under(self, of: Term, scope: Types, expected: Option<Value>) -> Type {
        Type { of, scope, expected, within: self.within }
    }
    /// The value of a term among these variables.
    pub fn value(self, term: Term) -> Value {
        evaluate(term, self.scope.environment())
    }
}

impl Question for Type {
    type Subject = Term;
    type Answer = Value;
    const VERB: &'static str = "type";
    fn subject(&self) -> Term {
        self.of
    }
    /// Only the type of what mentions no variable is remembered: shared
    /// parts are found again by their shape.
    fn kept(&self) -> bool {
        self.scope == Scope::empty()
    }
    /// A term that mentions no variable, against a type that mentions
    /// none, is typed with no variable open.
    fn alone(self) -> Type {
        match self.of.closed() && self.expected.is_none_or(|expected| expected.reach() == 0) {
            true => Type { scope: Scope::empty(), ..self },
            false => self,
        }
    }
}

impl<L: Language> Asked<L> for Type {
    fn answered(&self, found: &Value, context: &mut Context<L>) -> Got<()> {
        if found.reach() > self.scope.depth() {
            return Err(Stop::Wrong("a rule answered with a type that mentions a variable that is not open"));
        }
        match self.expected {
            Some(expected) if *found != expected => {
                context.ask(Fits { subject: self.value(self.of), found: *found, expected, scope: self.scope })
            }
            _ => Ok(()),
        }
    }
    fn otherwise(self, _: &mut Context<L>) -> Got<Self::Answer> {
        Err(no_rule(&self))
    }
}

/// What holds between two values that are compared.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Relation {
    /// The two are the same.
    Same,
    /// The left is a type whose values are values of the right.
    Fits,
}

/// Whether two values are the same, or the left fits the right.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Equal {
    pub left: Value,
    pub right: Value,
    pub relation: Relation,
}

impl Question for Equal {
    type Subject = (Value, Value);
    type Answer = ();
    const VERB: &'static str = "compare";
    fn subject(&self) -> (Value, Value) {
        (self.left, self.right)
    }
}

impl<L: Language> Asked<L> for Equal {
    /// Two values no rule compares: the same kind of piece with the same
    /// data, whose parts are the same.
    fn otherwise(self, context: &mut Context<L>) -> Got<()> {
        alike(self.left, self.right, |left, right| same(context, left, right))
    }
}

/// Whether two values are the same.
pub fn same<L: Language>(context: &mut Context<L>, left: Value, right: Value) -> Got<()> {
    compare(context, left, right, Relation::Same)
}

/// Whether two values are the same, or the left fits the right.
pub fn compare<L: Language>(context: &mut Context<L>, left: Value, right: Value, relation: Relation) -> Got<()> {
    if left == right { Ok(()) } else { context.ask(Equal { left, right, relation }) }
}

/// That a subject whose type was found fits the type expected of it.
/// Where no rule names the two kinds, the two types are compared.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Fits {
    pub subject: Value,
    pub found: Value,
    pub expected: Value,
    pub scope: Types,
}

impl Question for Fits {
    type Subject = (Value, Value);
    type Answer = ();
    const VERB: &'static str = "fit";
    fn subject(&self) -> (Value, Value) {
        (self.found, self.expected)
    }
}

impl<L: Language> Asked<L> for Fits {
    /// The two types bare, compared.
    fn otherwise(self, context: &mut Context<L>) -> Got<()> {
        let (found, expected) = (bare(context, self.found)?, bare(context, self.expected)?);
        compare(context, found, expected, Relation::Fits)
    }
}

/// A type as typing sees it, with nothing a feature put on it: a mark of
/// the binder that holds it, of the class its values have.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Bare {
    pub of: Value,
}

impl Question for Bare {
    type Subject = Value;
    type Answer = Value;
    const VERB: &'static str = "bare";
    fn subject(&self) -> Value {
        self.of
    }
}

impl<L: Language> Asked<L> for Bare {
    fn otherwise(self, _: &mut Context<L>) -> Got<Value> {
        Ok(self.of)
    }
}

/// A type with nothing a feature put on it.
pub fn bare<L: Language>(context: &mut Context<L>, type_: Value) -> Got<Value> {
    context.ask(Bare { of: type_ })
}

/// The sort of a function type, from the sorts of its binder and its
/// result.
pub fn joined<L: Language>(context: &mut Context<L>, left: Value, right: Value) -> Got<Value> {
    let (left, right) = (bare(context, left)?, bare(context, right)?);
    context.ask(Joined { left, right })
}

/// The sort of a type the base language gives: of `Natural`, of `Flag`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct BaseSort {
    pub of: Value,
}

impl Question for BaseSort {
    type Subject = Value;
    type Answer = Value;
    const VERB: &'static str = "give the sort of";
    fn subject(&self) -> Value {
        self.of
    }
}

impl<L: Language> Asked<L> for BaseSort {
    fn otherwise(self, _: &mut Context<L>) -> Got<Self::Answer> {
        Err(no_rule(&self))
    }
}

/// The sort of a function type, from the sorts of its binder and its
/// result.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Joined {
    pub left: Value,
    pub right: Value,
}

impl Question for Joined {
    type Subject = (Value, Value);
    type Answer = Value;
    const VERB: &'static str = "join";
    fn subject(&self) -> (Value, Value) {
        (self.left, self.right)
    }
}

impl<L: Language> Asked<L> for Joined {
    fn otherwise(self, _: &mut Context<L>) -> Got<Self::Answer> {
        Err(no_rule(&self))
    }
}

/// Whether a value is a sort: the type of types.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct IsSort {
    pub of: Value,
}

impl Question for IsSort {
    type Subject = Value;
    type Answer = bool;
    const VERB: &'static str = "tell a sort from";
    fn subject(&self) -> Value {
        self.of
    }
}

impl<L: Language> Asked<L> for IsSort {
    fn otherwise(self, _: &mut Context<L>) -> Got<bool> {
        Ok(false)
    }
}

/// The block a cell holds, as it was shown: of an admitted block, or of
/// the block in work.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct BlockOf {
    pub cell: Value,
}

impl Question for BlockOf {
    type Subject = Value;
    type Answer = Option<Block>;
    const VERB: &'static str = "find the block of";
    fn kept(&self) -> bool {
        false
    }
    fn subject(&self) -> Value {
        self.cell
    }
}

impl<L: Language> Asked<L> for BlockOf {
    fn otherwise(self, _: &mut Context<L>) -> Got<Option<Block>> {
        Ok(None)
    }
}

/// The level one above a level, of a sort's sort, in the block in work.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Raised {
    pub level: Value,
    pub within: Within,
}

impl Question for Raised {
    type Subject = Value;
    type Answer = Value;
    const VERB: &'static str = "raise";
    fn subject(&self) -> Value {
        self.level
    }
}

/// With one level, the level above is the level.
impl<L: Language> Asked<L> for Raised {
    fn otherwise(self, _: &mut Context<L>) -> Got<Value> {
        Ok(self.level)
    }
}

/// The least level that is at least two others.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Highest {
    pub left: Value,
    pub right: Value,
}

impl Question for Highest {
    type Subject = (Value, Value);
    type Answer = Value;
    const VERB: &'static str = "join the levels";
    fn subject(&self) -> (Value, Value) {
        (self.left, self.right)
    }
}

/// With one level, the highest of two is either.
impl<L: Language> Asked<L> for Highest {
    fn otherwise(self, _: &mut Context<L>) -> Got<Value> {
        Ok(self.left)
    }
}

/// That one level is at most another.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct AtMost {
    pub lower: Value,
    pub upper: Value,
}

impl Question for AtMost {
    type Subject = (Value, Value);
    type Answer = ();
    const VERB: &'static str = "order the levels";
    fn subject(&self) -> (Value, Value) {
        (self.lower, self.upper)
    }
}

/// With one level, every level is at most every other.
impl<L: Language> Asked<L> for AtMost {
    fn otherwise(self, _: &mut Context<L>) -> Got<()> {
        Ok(())
    }
}

// ------------------------------------------------------------- the blocks

/// A block shown to the kernel.
#[derive(Clone, Copy)]
pub struct Block {
    /// The type, as a function of the reading.
    pub type_: Closure,
    /// Whether it was declared with no body.
    pub declared: bool,
}

/// The blocks admitted, and the block in work.
pub type Blocks = Table<Cell, Block>;

/// That the mention at a site of the block in work reads another block:
/// required of whoever is given the type of the mention.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Mentioned {
    pub root: Cell,
    pub site: u32,
    pub block: Cell,
}

/// The root a reading starts at, and its sites, the outermost first.
pub fn sites(instance: Value) -> Got<(Cell, Vec<u32>)> {
    if let Some(root) = instance.is::<Waiting>() {
        return Ok((root.cell, Vec::new()));
    }
    let Some(reading) = instance.is::<Instance<Value>>() else {
        return Err(Stop::Wrong("what stands for a reading of a block is not one"));
    };
    let (root, mut path) = sites(reading.under)?;
    path.push(reading.site);
    Ok((root, path))
}

/// A term that mentions no variable, as a body under a variable that
/// stands where the term reads a cell: the term made a function of what
/// the cell would hold.
pub fn abstracted(term: Term, cell: Cell) -> Body {
    Body::under(rewrite(term, 0, &|read, depth| (read == cell).then(|| Term::variable(depth))))
}

/// Admits a block: types it, keeps its type and fills its cell.
fn admit<L: Language>(node: Term, context: &mut Context<L>) -> Got<Option<String>> {
    let (cell, root, type_, body) = match (node.is::<Defined<Term>>(), node.is::<Declared<Term>>()) {
        (Some(block), _) => (block.cell, block.root, block.type_, Some(block.body)),
        (_, Some(block)) => (block.cell, block.root, block.type_, None),
        _ => return Err(Stop::Wrong("what is shown is no block")),
    };
    let blocks = context.state::<Blocks>();
    if root.content().is_some() || cell.content().is_some() || blocks.contains(&cell) || blocks.contains(&root) {
        return Err(Stop::Wrong("the cells of a block are its own"));
    }
    let question = Type { of: type_, scope: Scope::empty(), expected: None, within: Within { block: cell, root } };
    sort_of(context, question)?;
    let expected = evaluate(type_, Environment::EMPTY);
    context.state::<Blocks>().add(cell, Block { type_: abstracted(type_, root).alone(), declared: body.is_none() });
    if let Some(body) = body {
        context.ask(question.of(body, Some(expected)))?;
        fill(cell, make(Reading { body: abstracted(body, root).alone() }))?;
    }
    Ok(None)
}

/// The sort of a type: that what stands for a type is one.
pub fn sort_of<L: Language>(context: &mut Context<L>, question: Type) -> Got<Value> {
    let found = context.ask(Type { expected: None, ..question })?;
    sort_of_value(context, found)
}

/// That the type found of what stands for a type is a sort.
pub fn sort_of_value<L: Language>(context: &mut Context<L>, found: Value) -> Got<Value> {
    let of = bare(context, found)?;
    match context.ask(IsSort { of })? {
        true => Ok(found),
        false => Err(Stop::Wrong("what stands for a type is not one")),
    }
}

// ------------------------------------------------------------------ typing

fn type_of_variable<L: Language>(question: Type, variable: Variable, _: &mut Context<L>) -> Got<Value> {
    question.scope.entry(variable.index).ok_or(Stop::Wrong("a variable that nothing binds"))
}

/// A mention of a block: of the block in work at its own reading, or of
/// an admitted block at the reading one site longer.
fn type_of_read<L: Language>(question: Type, read: Read<Term>, context: &mut Context<L>) -> Got<Value> {
    let Some(reference) = read.definition.is::<Reference>() else {
        return Err(Stop::Wrong("what is read under an instance is no block"));
    };
    let instance = question.value(read.instance);
    let (root, path) = sites(instance)?;
    let within = question.within;
    if root != within.root {
        return Err(Stop::Wrong("a block is read under a reading of another block"));
    }
    match path.as_slice() {
        [] if within.block == reference.cell => {}
        [site] if within.block != reference.cell => context.require(Mentioned { root, site: *site, block: reference.cell }),
        _ => return Err(Stop::Wrong("a mention reads a block one site under the block in work")),
    }
    let block = context.state::<Blocks>().get(&reference.cell).ok_or(Stop::Wrong("a cell that is of no block"))?;
    Ok(block.type_.given(instance))
}

fn block_of<L: Language>(_: BlockOf, waiting: Waiting, context: &mut Context<L>) -> Got<Option<Block>> {
    Ok(context.state::<Blocks>().get(&waiting.cell).copied())
}

fn type_of_function_type<L: Language>(question: Type, function_type: FunctionType<Term>, context: &mut Context<L>) -> Got<Value> {
    let parameter = sort_of(context, question.of(function_type.parameter, None))?;
    let (scope, _) = question.scope.bind(question.value(function_type.parameter))?;
    let result = sort_of(context, question.under(function_type.result.term(), scope, None))?;
    joined(context, parameter, result)
}

/// A function has the type expected of it.
fn type_of_function<L: Language>(question: Type, function: Function<Term>, context: &mut Context<L>) -> Got<Value> {
    let Some(whole) = question.expected else {
        return Err(Stop::Wrong("a function is typed against the type expected of it"));
    };
    let Some(expected) = whole.is::<FunctionType<Value>>() else {
        return Err(Stop::Wrong("a function stands where no function is expected"));
    };
    let (scope, variable) = question.scope.bind(expected.parameter)?;
    context.ask(question.under(function.body.term(), scope, Some(expected.result.given(variable))))?;
    Ok(whole)
}

fn type_of_call<L: Language>(question: Type, call: Call<Term>, context: &mut Context<L>) -> Got<Value> {
    let function = context.ask(question.of(call.function, None))?;
    let Some(function_type) = function.is::<FunctionType<Value>>() else {
        return Err(Stop::Wrong("what is called is not a function"));
    };
    context.ask(question.of(call.argument, Some(function_type.parameter)))?;
    Ok(function_type.result.given(question.value(call.argument)))
}

fn type_of_natural<L: Language>(_: Type, _: Natural, context: &mut Context<L>) -> Got<Value> {
    context.ask(BaseSort { of: make(Natural) })
}

fn type_of_zero<L: Language>(_: Type, _: Zero, _: &mut Context<L>) -> Got<Value> {
    Ok(make(Natural))
}

fn type_of_successor<L: Language>(question: Type, successor: Successor<Term>, context: &mut Context<L>) -> Got<Value> {
    let natural = make(Natural);
    context.ask(question.of(successor.of, Some(natural)))?;
    Ok(natural)
}

fn type_of_match<L: Language>(question: Type, matched: Match<Term>, context: &mut Context<L>) -> Got<Value> {
    sort_of(context, question.of(matched.result, None))?;
    let result = question.value(matched.result);
    let natural = make(Natural);
    context.ask(question.of(matched.on, Some(natural)))?;
    context.ask(question.of(matched.zero, Some(result)))?;
    let (scope, _) = question.scope.bind(natural)?;
    context.ask(question.under(matched.successor.term(), scope, Some(result)))?;
    Ok(result)
}

fn type_of_flag<L: Language>(_: Type, _: Flag, context: &mut Context<L>) -> Got<Value> {
    context.ask(BaseSort { of: make(Flag) })
}

fn type_of_off<L: Language>(_: Type, _: Off, _: &mut Context<L>) -> Got<Value> {
    Ok(make(Flag))
}

fn type_of_on<L: Language>(_: Type, _: On, _: &mut Context<L>) -> Got<Value> {
    Ok(make(Flag))
}

fn type_of_choose<L: Language>(question: Type, chosen: Choose<Term>, context: &mut Context<L>) -> Got<Value> {
    sort_of(context, question.of(chosen.result, None))?;
    let result = question.value(chosen.result);
    context.ask(question.of(chosen.flag, Some(make(Flag))))?;
    context.ask(question.of(chosen.off, Some(result)))?;
    context.ask(question.of(chosen.on, Some(result)))?;
    Ok(result)
}

/// The sort of a sort is the sort one level above.
fn type_of_sort<L: Language>(question: Type, sort: Sort<Term>, context: &mut Context<L>) -> Got<Value> {
    let level = context.ask(Raised { level: question.value(sort.level), within: question.within })?;
    Ok(make(Sort { level }))
}

fn type_of_lowest<L: Language>(_: Type, _: Lowest, _: &mut Context<L>) -> Got<Value> {
    Err(Stop::Wrong("a level is no term with a type"))
}

fn is_sort<L: Language>(_: IsSort, _: Sort<Value>, _: &mut Context<L>) -> Got<bool> {
    Ok(true)
}

/// A type the language gives is of the lowest sort.
fn base_sort<L: Language>(_: BaseSort, _: Value, _: &mut Context<L>) -> Got<Value> {
    Ok(make(Sort { level: make(Lowest) }))
}

/// A function type is of the sort of the highest of its binder's level and
/// its result's.
fn joined_sorts<L: Language>(_: Joined, sorts: (Sort<Value>, Sort<Value>), context: &mut Context<L>) -> Got<Value> {
    let level = context.ask(Highest { left: sorts.0.level, right: sorts.1.level })?;
    Ok(make(Sort { level }))
}

/// Two sorts are one where their levels are; one fits another where its
/// level is at most the other's.
fn equal_sorts<L: Language>(question: Equal, sorts: (Sort<Value>, Sort<Value>), context: &mut Context<L>) -> Got<()> {
    let (left, right) = sorts;
    context.ask(AtMost { lower: left.level, upper: right.level })?;
    match question.relation {
        Relation::Fits => Ok(()),
        Relation::Same => context.ask(AtMost { lower: right.level, upper: left.level }),
    }
}

// --------------------------------------------------------------- comparing

/// Two function types are one binder for binder; one fits another by its
/// result.
fn equal_function_types<L: Language>(
    question: Equal,
    types: (FunctionType<Value>, FunctionType<Value>),
    context: &mut Context<L>,
) -> Got<()> {
    let (left, right) = types;
    if left.first != right.first {
        return Err(Stop::Wrong("the two function types differ in where a function begins"));
    }
    same(context, left.parameter, right.parameter)?;
    let variable = fresh(left.result, right.result)?;
    compare(context, left.result.given(variable), right.result.given(variable), question.relation)
}

/// Two functions are the same where they give the same for a variable.
fn equal_functions<L: Language>(_: Equal, functions: (Function<Value>, Function<Value>), context: &mut Context<L>) -> Got<()> {
    let (left, right) = functions;
    let variable = fresh(left.body, right.body)?;
    same(context, left.body.given(variable), right.body.given(variable))
}

/// A function is the same as what gives the same when it is called.
fn equal_function_and_other<L: Language>(_: Equal, pair: (Function<Value>, Value), context: &mut Context<L>) -> Got<()> {
    let (function, other) = pair;
    let variable = fresh(function.body, other)?;
    same(context, function.body.given(variable), make(Call { function: other, argument: variable }))
}

fn equal_other_and_function<L: Language>(_: Equal, pair: (Value, Function<Value>), context: &mut Context<L>) -> Got<()> {
    let (other, function) = pair;
    let variable = fresh(other, function.body)?;
    same(context, make(Call { function: other, argument: variable }), function.body.given(variable))
}

/// Two mentions that do not unfold are one where they are of one block
/// and read it at one reading, or the block has no body: nothing of it
/// depends on the reading.
fn equal_reads<L: Language>(_: Equal, reads: (Read<Value>, Read<Value>), context: &mut Context<L>) -> Got<()> {
    let (left, right) = reads;
    same(context, left.definition, right.definition)?;
    if context.ask(BlockOf { cell: left.definition })?.is_some_and(|block| block.declared) {
        return Ok(());
    }
    same(context, left.instance, right.instance)
}

/// How two values of the language are compared, where part by part is
/// not the answer: the same in every language.
pub fn comparisons<L: Language>(app: App<L, impl Rules<L>>) -> App<L, impl Rules<L>> {
    app.answer(equal_function_types)
        .answer(equal_functions)
        .answer(equal_function_and_other)
        .answer(equal_other_and_function)
        .answer(equal_reads)
        .answer(equal_sorts)
        .answer(is_sort)
        .answer(base_sort)
        .answer(joined_sorts)
}

/// How the language computes.
fn steps() -> Vec<StepRule> {
    vec![
        Step::rule(call_of_function),
        Step::rule(read_of_block),
        Step::rule(match_of_zero),
        Step::rule(match_of_successor),
        Step::rule(choose_of_off),
        Step::rule(choose_of_on),
    ]
}

/// Typing in the kernel: what is valid.
pub fn kernel<L: Language<Host = Type>>(app: App<L, impl Rules<L>>) -> App<L, impl Rules<L>> {
    app.add_plugin(comparisons)
        .answer(type_of_variable)
        .answer(type_of_read)
        .answer(block_of)
        .answer(type_of_function_type)
        .answer(type_of_function)
        .answer(type_of_call)
        .answer(type_of_natural)
        .answer(type_of_zero)
        .answer(type_of_successor)
        .answer(type_of_match)
        .answer(type_of_flag)
        .answer(type_of_off)
        .answer(type_of_on)
        .answer(type_of_choose)
        .answer(type_of_sort)
        .answer(type_of_lowest)
        .steps(steps)
        .check(admit)
}
