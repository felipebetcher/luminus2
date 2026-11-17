//! Typing: the base language, and what is valid of it.
//!
//! The pieces of the language are each a plain struct, the same for the
//! term and its value, with one function that says its parts. The
//! question `Type` asks the type of a term among the open variables,
//! against the type expected where one is; every answer of it fits what
//! is expected (`Type::answered`), whichever rule gave it. A rule of
//! typing hands back its piece with what asking about each part gave, so a
//! part it forgot does not compile, and what rides on typing reads what it
//! asked of each part by place (`Cx::parts`). A rule of typing is written
//! once, over `Typing`: the kernel runs it to confirm the piece that is
//! there, the elaborator to write it. `Equal`
//! compares two values, `Fits` says whether a subject whose type was found
//! fits the type expected. Typing never names a sort: it asks `BaseSort`,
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
//! its root, and an admitted block at the reading one site longer, a site
//! being a cell nobody fills. When a block is admitted it is made a
//! function of its root, so each mention reads it at a reading of its own.
//!
//! A block is a node (`Defined`, `Declared`), and `Admit` admits it: it
//! types the block, tells its type (`BlockOf`), asks whether every feature
//! finds it valid (`Valid`), and fills its cell.
//!
//! Time: a rule is O(its parts).

use crate::engine::{
    App, Asked, Asks, Body, Cell, Closure, Cx, Filled, Got, Kind, Language, Law, Parts, Phase, Question, Reference, Rules, refuse, Unfold,
    Stop, Term, Value, Variable, Waiting, alike, fresh, make, rewrite,
};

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
    pub site: Cell,
}

/// What an admitted block is: its body as a function of its reading.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Reading<P: Phase> {
    pub block: Cell,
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

/// A sequence of statements: each the value of a variable the statements
/// after it read, that is that value; the sequence is its last statement.
/// Its statements are a list, walked by a loop.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Statements<P: Phase> {
    pub items: P::List,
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

/// The type of the types of a level.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Sort<P: Phase> {
    pub level: P,
}

/// The lowest level: in the language with no levels, the one level.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Lowest;

impl<P: Phase> Kind<P> for FunctionType<P> {
    const NAME: &'static str = "function type";
    type In<Q: Phase> = FunctionType<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> FunctionType<Q> {
        FunctionType { first: self.first, parameter: parts.piece(self.parameter), result: parts.under(self.result) }
    }
}

impl<P: Phase> Kind<P> for Function<P> {
    const NAME: &'static str = "function";
    type In<Q: Phase> = Function<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Function<Q> {
        Function { body: parts.under(self.body) }
    }
}

impl<P: Phase> Kind<P> for Call<P> {
    const NAME: &'static str = "call";
    type In<Q: Phase> = Call<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Call<Q> {
        Call { function: parts.used(self.function), argument: parts.piece(self.argument) }
    }
}

impl<P: Phase> Kind<P> for Read<P> {
    const NAME: &'static str = "read";
    type In<Q: Phase> = Read<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Read<Q> {
        Read { definition: parts.used(self.definition), instance: parts.piece(self.instance) }
    }
}

impl<P: Phase> Kind<P> for Instance<P> {
    const NAME: &'static str = "instance";
    type In<Q: Phase> = Instance<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Instance<Q> {
        Instance { under: parts.piece(self.under), site: self.site }
    }
}

impl<P: Phase> Kind<P> for Reading<P> {
    const NAME: &'static str = "block";
    type In<Q: Phase> = Reading<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Reading<Q> {
        Reading { block: self.block, body: parts.under(self.body) }
    }
}

impl<P: Phase> Kind<P> for Natural {
    const NAME: &'static str = "natural";
    type In<Q: Phase> = Natural;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Natural {
        self
    }
}

impl<P: Phase> Kind<P> for Zero {
    const NAME: &'static str = "zero";
    type In<Q: Phase> = Zero;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Zero {
        self
    }
}

impl<P: Phase> Kind<P> for Successor<P> {
    const NAME: &'static str = "successor";
    type In<Q: Phase> = Successor<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Successor<Q> {
        Successor { of: parts.piece(self.of) }
    }
}

impl<P: Phase> Kind<P> for Match<P> {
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

impl<P: Phase> Kind<P> for Flag {
    const NAME: &'static str = "flag";
    type In<Q: Phase> = Flag;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Flag {
        self
    }
}

impl<P: Phase> Kind<P> for Off {
    const NAME: &'static str = "off";
    type In<Q: Phase> = Off;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Off {
        self
    }
}

impl<P: Phase> Kind<P> for On {
    const NAME: &'static str = "on";
    type In<Q: Phase> = On;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> On {
        self
    }
}

impl<P: Phase> Kind<P> for Choose<P> {
    const NAME: &'static str = "choose";
    type In<Q: Phase> = Choose<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Choose<Q> {
        Choose { flag: parts.used(self.flag), result: parts.piece(self.result), off: parts.piece(self.off), on: parts.piece(self.on) }
    }
}

impl<P: Phase> Kind<P> for Statements<P> {
    const NAME: &'static str = "statements";
    type In<Q: Phase> = Statements<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Statements<Q> {
        Statements { items: parts.list(self.items) }
    }
}

impl<P: Phase> Kind<P> for Defined<P> {
    const NAME: &'static str = "defined block";
    type In<Q: Phase> = Defined<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Defined<Q> {
        Defined { cell: self.cell, root: self.root, type_: parts.piece(self.type_), body: parts.piece(self.body) }
    }
}

impl<P: Phase> Kind<P> for Declared<P> {
    const NAME: &'static str = "declared block";
    type In<Q: Phase> = Declared<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Declared<Q> {
        Declared { cell: self.cell, root: self.root, type_: parts.piece(self.type_) }
    }
}

impl<P: Phase> Kind<P> for Sort<P> {
    const NAME: &'static str = "sort";
    type In<Q: Phase> = Sort<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Sort<Q> {
        Sort { level: parts.piece(self.level) }
    }
}

impl<P: Phase> Kind<P> for Lowest {
    const NAME: &'static str = "lowest";
    type In<Q: Phase> = Lowest;
    fn map<Q: Phase>(self, _: &mut impl Parts<P, Q>) -> Lowest {
        self
    }
}

// --------------------------------------------------------------- computing

fn call_of_function<L: Language>(_: Unfold, (call, function): (Call<Value>, Function<Value>), _: &mut Cx<L>) -> Got<Option<Value>> {
    Ok(Some(function.body.given(call.argument)))
}

fn match_of_zero<L: Language>(_: Unfold, (match_, _): (Match<Value>, Zero), _: &mut Cx<L>) -> Got<Option<Value>> {
    Ok(Some(match_.zero))
}

fn match_of_successor<L: Language>(_: Unfold, (match_, successor): (Match<Value>, Successor<Value>), _: &mut Cx<L>) -> Got<Option<Value>> {
    Ok(Some(match_.successor.given(successor.of)))
}

fn choose_of_off<L: Language>(_: Unfold, (choose, _): (Choose<Value>, Off), _: &mut Cx<L>) -> Got<Option<Value>> {
    Ok(Some(choose.off))
}

fn choose_of_on<L: Language>(_: Unfold, (choose, _): (Choose<Value>, On), _: &mut Cx<L>) -> Got<Option<Value>> {
    Ok(Some(choose.on))
}

// ------------------------------------------------------------ the questions

/// The block in work, and its own reading: a context that flows down to
/// every question asked while the block is admitted or elaborated.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Within {
    pub block: Cell,
    pub root: Cell,
}

/// The block in work.
pub fn in_work<L: Language>(cx: &mut Cx<L>) -> Got<Within> {
    cx.context::<Within>().ok_or(refuse("no block is in work"))
}

/// The type of a term among the open variables, which fits the type
/// expected where one is.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Type {
    pub of: Term,
    pub expected: Option<Value>,
}

/// What a rule of typing hands back: its piece, each part asked, and the
/// type.
pub type Typed<N> = Got<(N, Value)>;

/// A question that types a term: the kernel's `Type`, which confirms the
/// piece that is there, and the elaborator's `Elaborate`, which writes it.
/// A rule of typing is written once, over this, and each runs it. It
/// hands back its piece with what each part gave (`Part`) and the type:
/// the kernel's answer is the type, and the elaborator's the piece made of
/// the terms written of its parts, with the type.
pub trait Typing: Question<Subject = Term> + Copy {
    /// What a rule hands back of a part: in the kernel the part asked, in
    /// the elaborator the term written of it.
    type Part: Phase;
    /// The same question about another term, against a type expected or
    /// none.
    fn of(self, of: Term, expected: Option<Value>) -> Self;
    fn expected(self) -> Option<Value>;
    /// The term a part stands for, given what was handed back of it.
    fn term(part: Term, handed: Self::Part) -> Term;
    /// Asks of a part: what is handed back of it, and its type.
    fn part<L: Language>(self, cx: &mut Cx<L>) -> Got<(Self::Part, Value)>;
    /// Asks of a part given to a function, against its parameter.
    fn argument<L: Language>(self, cx: &mut Cx<L>) -> Got<Self::Part>;
    /// Asks of a part under one more variable, which the caller opened.
    fn under<L: Language>(self, cx: &mut Cx<L>, part: Term, expected: Option<Value>) -> Got<(<Self::Part as Phase>::Under, Value)>;
    /// The same question once the caller opened one more variable, which
    /// has no name: of the items of a list after the item that opened it.
    fn opened(self) -> Got<Self>;
    /// The parts handed back of the items of a list.
    fn list(parts: Vec<Self::Part>) -> <Self::Part as Phase>::List;
    /// The level of a sort, from the part that says it: what is handed
    /// back of the part, and its value. A level is evaluated, not typed.
    fn level<L: Language>(self, cx: &mut Cx<L>, part: Term) -> Got<(Self::Part, Value)>;
    /// The type a piece that takes a value apart gives each branch, from
    /// the part that says it: what is handed back of the part, and the
    /// type.
    fn result<L: Language>(self, cx: &mut Cx<L>, part: Term) -> Got<(Self::Part, Value)>;
}

impl Typing for Type {
    type Part = Asked<Type>;
    fn of(self, of: Term, expected: Option<Value>) -> Type {
        Type { of, expected }
    }
    fn expected(self) -> Option<Value> {
        self.expected
    }
    fn term(part: Term, _: Asked<Type>) -> Term {
        part
    }
    fn part<L: Language>(self, cx: &mut Cx<L>) -> Got<(Asked<Type>, Value)> {
        let asked = cx.part(self)?;
        Ok((asked, asked.answer()?))
    }
    fn argument<L: Language>(self, cx: &mut Cx<L>) -> Got<Asked<Type>> {
        cx.part(self)
    }
    fn under<L: Language>(self, cx: &mut Cx<L>, part: Term, expected: Option<Value>) -> Got<(Asked<Type>, Value)> {
        self.of(part, expected).part(cx)
    }
    fn opened(self) -> Got<Type> {
        Ok(self)
    }
    fn list(parts: Vec<Asked<Type>>) -> Asks<Type> {
        Asks::of(parts)
    }
    fn level<L: Language>(self, cx: &mut Cx<L>, part: Term) -> Got<(Asked<Type>, Value)> {
        Ok((Asked::unasked(part), cx.value(part)))
    }
    /// The part is a type, and the type is its value.
    fn result<L: Language>(self, cx: &mut Cx<L>, part: Term) -> Got<(Asked<Type>, Value)> {
        let (asked, _) = sort_of(cx, self.of(part, None))?;
        Ok((asked, cx.value(part)))
    }
}

impl Question for Type {
    type Answer = Value;
    type Subject = Term;
    const NAME: &'static str = "type";
    const BY_PARTS: bool = true;
    fn subject(&self) -> Term {
        self.of
    }
    fn answered<L: Language>(&self, found: &Value, cx: &mut Cx<L>) -> Got<()> {
        if found.reach() > 0 && found.reach() > cx.depth() {
            return Err(refuse("a rule answered with a type that mentions a variable that is not open"));
        }
        match self.expected {
            Some(expected) if *found != expected => {
                let subject = cx.value(self.of);
                cx.ask(Fits { subject, found: *found, expected })
            }
            _ => Ok(()),
        }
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
    type Answer = ();
    type Subject = (Value, Value);
    const NAME: &'static str = "compare";
    fn subject(&self) -> (Value, Value) {
        (self.left, self.right)
    }
    /// Two values no rule compares: the same kind of piece with the same
    /// data, whose parts are the same.
    fn otherwise<L: Language>(self, cx: &mut Cx<L>) -> Got<()> {
        let as_written = alike(self.left, self.right, |left, right| same(cx, left, right));
        as_written.or_else(|stop| unfolded(cx, self, stop))
    }
}

/// Two values that differ as written, compared again once the higher of
/// the two has taken a step: the one whose definition was admitted after
/// the other's, or else either that takes one. Where neither steps, they
/// differ as `stop` says.
fn unfolded<L: Language>(cx: &mut Cx<L>, question: Equal, stop: Stop) -> Got<()> {
    let (mut left, mut right) = (question.left, question.right);
    let mut stop = Some(stop);
    loop {
        let (higher, lower) = (height(cx, left)?, height(cx, right)?);
        let order = if higher >= lower { [true, false] } else { [false, true] };
        let mut stepped = false;
        for unfold_left in order {
            let side = if unfold_left { left } else { right };
            if let Some(next) = cx.ask(Unfold { of: side })? {
                if unfold_left { left = next } else { right = next }
                stepped = true;
                break;
            }
        }
        if !stepped {
            // Where neither steps, the two differ as they stand now: or
            // wait for what they wait for.
            return match stop.take() {
                Some(stop) => Err(stop),
                None => alike(left, right, |left, right| compare(cx, left, right, question.relation)),
            };
        }
        stop = None;
        // Steps are taken in this loop until the two are of one kind, then
        // compared as written: as many steps as they take nest nothing.
        if left == right {
            return Ok(());
        }
        if left.name() == right.name() {
            return compare(cx, left, right, question.relation);
        }
    }
}

/// The height of a value: of the block whose mention it is, the one past
/// the highest it mentions; nothing else has one.
fn height<L: Language>(cx: &mut Cx<L>, value: Value) -> Got<u32> {
    let Some(read) = value.is::<Read<Value>>() else { return Ok(0) };
    let Some(reading) = read.definition.is::<Reading<Value>>() else { return Ok(0) };
    match cx.ask(Height { block: reading.block }) {
        Err(Stop::Waits(_)) => Ok(0),
        height => height,
    }
}

/// Whether two values are the same.
pub fn same<L: Language>(cx: &mut Cx<L>, left: Value, right: Value) -> Got<()> {
    compare(cx, left, right, Relation::Same)
}

/// Whether two values are the same, or the left fits the right.
pub fn compare<L: Language>(cx: &mut Cx<L>, left: Value, right: Value, relation: Relation) -> Got<()> {
    if left == right { Ok(()) } else { cx.ask(Equal { left, right, relation }) }
}

/// That a subject whose type was found fits the type expected of it.
/// Where no rule names the two kinds, the two types are compared.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Fits {
    pub subject: Value,
    pub found: Value,
    pub expected: Value,
}

impl Question for Fits {
    type Answer = ();
    type Subject = (Value, Value);
    const NAME: &'static str = "fit";
    fn subject(&self) -> (Value, Value) {
        (self.found, self.expected)
    }
    /// The two types bare, compared.
    fn otherwise<L: Language>(self, cx: &mut Cx<L>) -> Got<()> {
        let (found, expected) = (bare(cx, self.found)?, bare(cx, self.expected)?);
        compare(cx, found, expected, Relation::Fits)
    }
}

/// A type as typing sees it, with nothing a feature put on it: a mark of
/// the binder that holds it, of the class its values have.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Bare {
    pub of: Value,
}

impl Question for Bare {
    type Answer = Value;
    type Subject = Value;
    const NAME: &'static str = "bare";
    fn subject(&self) -> Value {
        self.of
    }
    fn otherwise<L: Language>(self, _: &mut Cx<L>) -> Got<Value> {
        Ok(self.of)
    }
}

/// A type with nothing a feature put on it.
pub fn bare<L: Language>(cx: &mut Cx<L>, type_: Value) -> Got<Value> {
    cx.ask(Bare { of: type_ })
}

/// The sort of a function type, from the sorts of its binder and its
/// result.
pub fn joined<L: Language>(cx: &mut Cx<L>, left: Value, right: Value) -> Got<Value> {
    let (left, right) = (bare(cx, left)?, bare(cx, right)?);
    let (left, right) = (cx.head(left)?, cx.head(right)?);
    cx.ask(Joined { left, right })
}

/// The sort of a type the base language gives: of `Natural`, of `Flag`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct BaseSort {
    pub of: Value,
}

impl Question for BaseSort {
    type Answer = Value;
    type Subject = Value;
    const NAME: &'static str = "base sort";
    fn subject(&self) -> Value {
        self.of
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
    type Answer = Value;
    type Subject = (Value, Value);
    const NAME: &'static str = "join";
    fn subject(&self) -> (Value, Value) {
        (self.left, self.right)
    }
}

/// Whether a value is a sort: the type of types.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct IsSort {
    pub of: Value,
}

impl Question for IsSort {
    type Answer = bool;
    type Subject = Value;
    const NAME: &'static str = "is sort";
    fn subject(&self) -> Value {
        self.of
    }
    fn otherwise<L: Language>(self, _: &mut Cx<L>) -> Got<bool> {
        Ok(false)
    }
}

/// The level one above a level, of a sort's sort, in the block in work.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Raised {
    pub level: Value,
}

impl Question for Raised {
    type Answer = Value;
    type Subject = Value;
    const NAME: &'static str = "raise";
    fn subject(&self) -> Value {
        self.level
    }
    /// With one level, the level above is the level.
    fn otherwise<L: Language>(self, _: &mut Cx<L>) -> Got<Value> {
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
    type Answer = Value;
    type Subject = (Value, Value);
    const NAME: &'static str = "highest";
    fn subject(&self) -> (Value, Value) {
        (self.left, self.right)
    }
    /// With one level, the highest of two is either.
    fn otherwise<L: Language>(self, _: &mut Cx<L>) -> Got<Value> {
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
    type Answer = ();
    type Subject = (Value, Value);
    const NAME: &'static str = "at most";
    fn subject(&self) -> (Value, Value) {
        (self.lower, self.upper)
    }
    /// With one level, every level is at most every other.
    fn otherwise<L: Language>(self, _: &mut Cx<L>) -> Got<()> {
        Ok(())
    }
}

// ------------------------------------------------------------- the blocks

/// A block admitted, or the block in work.
#[derive(Clone, Copy, PartialEq)]
pub struct Block {
    /// The type, as a function of the reading.
    pub type_: Closure,
    /// Whether it was declared with no body.
    pub declared: bool,
}

/// The block a cell holds: told when the block's type is known.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct BlockOf {
    pub cell: Cell,
}

impl Question for BlockOf {
    type Answer = Block;
    type Subject = ();
    const NAME: &'static str = "block of";
    fn subject(&self) {}
}

/// The block the mention at a site of the block in work reads: told by
/// whoever types the mention.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Mentioned {
    pub root: Cell,
    pub site: Cell,
}

impl Question for Mentioned {
    type Answer = Cell;
    type Subject = ();
    const NAME: &'static str = "mentioned";
    fn subject(&self) {}
    fn join(first: Cell, second: Cell) -> Got<Cell> {
        if first == second { Ok(first) } else { Err(refuse("one site mentions two blocks")) }
    }
}

/// Whether a mention of an admitted block may unfold: every feature must
/// permit it, and where none says, it may.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Unfolds {
    pub read: Value,
}

impl Question for Unfolds {
    type Answer = bool;
    type Subject = Value;
    const NAME: &'static str = "unfolds";
    const LAW: Law = Law::Every;
    fn subject(&self) -> Value {
        self.read
    }
    fn otherwise<L: Language>(self, _: &mut Cx<L>) -> Got<bool> {
        Ok(true)
    }
    fn join(first: bool, second: bool) -> Got<bool> {
        Ok(first && second)
    }
}

/// The height of an admitted block: one past the highest it mentions,
/// told when it is admitted. Of two mentions that differ, the higher
/// unfolds first.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Height {
    pub block: Cell,
}

impl Question for Height {
    type Answer = u32;
    type Subject = ();
    const NAME: &'static str = "height";
    fn subject(&self) {}
}

/// That a block is admitted: what each feature found of it.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Admit {
    pub block: Term,
}

impl Question for Admit {
    type Answer = Vec<String>;
    type Subject = Term;
    const NAME: &'static str = "admit";
    fn subject(&self) -> Term {
        self.block
    }
}

/// That a block typing admits is valid by every feature: asked once its
/// type is told and before its cell is filled. Each feature says what it
/// found.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Valid {
    pub block: Term,
}

impl Question for Valid {
    type Answer = Vec<String>;
    type Subject = Term;
    const NAME: &'static str = "valid";
    const LAW: Law = Law::Every;
    fn subject(&self) -> Term {
        self.block
    }
    fn otherwise<L: Language>(self, _: &mut Cx<L>) -> Got<Vec<String>> {
        Ok(Vec::new())
    }
    /// What every feature found, in an order of its own.
    fn join(mut first: Vec<String>, second: Vec<String>) -> Got<Vec<String>> {
        first.extend(second);
        first.sort();
        Ok(first)
    }
}

/// Whether a fact is told.
pub fn is_told<L: Language, Q: Question>(cx: &mut Cx<L>, question: Q) -> Got<bool> {
    match cx.ask(question) {
        Ok(_) => Ok(true),
        Err(Stop::Waits(_)) => Ok(false),
        Err(stop) => Err(stop),
    }
}

/// The root a reading starts at, and its sites, the outermost first.
pub fn sites(instance: Value) -> Got<(Cell, Vec<Cell>)> {
    if let Some(root) = instance.is::<Waiting>() {
        return Ok((root.cell, Vec::new()));
    }
    let Some(reading) = instance.is::<Instance<Value>>() else {
        return Err(refuse("what stands for a reading of a block is not one"));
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

fn admit_defined<L: Language>(question: Admit, block: Defined<Term>, cx: &mut Cx<L>) -> Got<Vec<String>> {
    admit(cx, question.block, block.cell, block.root, block.type_, Some(block.body))
}

fn admit_declared<L: Language>(question: Admit, block: Declared<Term>, cx: &mut Cx<L>) -> Got<Vec<String>> {
    admit(cx, question.block, block.cell, block.root, block.type_, None)
}

/// Admits a block: types it, tells its type, asks every feature, and
/// fills its cell.
fn admit<L: Language>(cx: &mut Cx<L>, node: Term, cell: Cell, root: Cell, type_: Term, body: Option<Term>) -> Got<Vec<String>> {
    for own in [cell, root] {
        if is_told(cx, Filled { cell: own })? || is_told(cx, BlockOf { cell: own })? {
            return Err(refuse("the cells of a block are its own"));
        }
    }
    cx.within(Some(Within { block: cell, root }), |cx| {
        let question = Type { of: type_, expected: None };
        sort_of(cx, question)?;
        let expected = cx.value(type_);
        cx.tell(BlockOf { cell }, Block { type_: abstracted(type_, root).alone(), declared: body.is_none() })?;
        if let Some(body) = body {
            cx.ask(question.of(body, Some(expected)))?;
        }
        let found = cx.ask(Valid { block: node })?;
        let mut height = 0;
        for question in [Some(question), body.map(|body| question.of(body, Some(expected)))].into_iter().flatten() {
            for (_, mentioned) in cx.told::<Mentioned, _>(question)? {
                height = height.max(cx.ask(Height { block: mentioned })?);
            }
        }
        cx.tell(Height { block: cell }, height + 1)?;
        if let Some(body) = body {
            cx.tell(Filled { cell }, make(Reading { block: cell, body: abstracted(body, root).alone() }))?;
        }
        Ok(found)
    })
}

/// The level of the variable a term is, where it is one: what a branch
/// that takes the term apart knows the value of.
pub fn taken<L: Language>(cx: &mut Cx<L>, term: Term) -> Got<Option<u32>> {
    let Some(variable) = term.is::<Variable>() else { return Ok(None) };
    // A variable a branch around knows already is no variable here.
    let value = cx.value(term);
    if cx.head(value)? != value {
        return Ok(None);
    }
    Ok(Some(cx.depth() - 1 - variable.index))
}

/// Runs `inside` in a branch: what was taken apart, where it is a
/// variable, is known as what the branch says for the branch's extent.
pub fn branch<L: Language, T>(cx: &mut Cx<L>, taken: Option<u32>, value: Value, inside: impl FnOnce(&mut Cx<L>) -> Got<T>) -> Got<T> {
    cx.scope(|cx| {
        if let Some(level) = taken {
            cx.refine(level, value)?;
        }
        inside(cx)
    })
}

/// A part that stands for a type, asked: what is handed back of it, and
/// its type, which is a sort.
pub fn sort_of<L: Language, Q: Typing>(cx: &mut Cx<L>, question: Q) -> Got<(Q::Part, Value)> {
    let (part, found) = question.part(cx)?;
    Ok((part, sort_of_value(cx, found)?))
}

/// That the type found of what stands for a type is a sort.
pub fn sort_of_value<L: Language>(cx: &mut Cx<L>, found: Value) -> Got<Value> {
    let of = bare(cx, found)?;
    let of = cx.head(of)?;
    match cx.ask(IsSort { of })? {
        true => Ok(found),
        false => Err(refuse("what stands for a type is not one")),
    }
}

// ------------------------------------------------------------------ typing

fn type_of_variable<L: Language>(_: Type, variable: Variable, cx: &mut Cx<L>) -> Typed<Variable> {
    let depth = cx.depth();
    let level = depth.checked_sub(1 + variable.index).ok_or(refuse("a variable that nothing binds"))?;
    Ok((variable, cx.entry(level).ok_or(refuse("a variable that nothing binds"))?))
}

/// A mention of a block: of the block in work at its own reading, or of
/// an admitted block at the reading one site longer. The reading is
/// evaluated, not typed.
fn type_of_read<L: Language>(_: Type, (read, reference): (Read<Term>, Reference), cx: &mut Cx<L>) -> Typed<Read<Asked<Type>>> {
    let instance = cx.value(read.instance);
    let (root, path) = sites(instance)?;
    let within = in_work(cx)?;
    if root != within.root {
        return Err(refuse("a block is read under a reading of another block"));
    }
    match path.as_slice() {
        [] if within.block == reference.cell => {}
        [site] if within.block != reference.cell => cx.tell(Mentioned { root, site: *site }, reference.cell)?,
        _ => return Err(refuse("a mention reads a block one site under the block in work")),
    }
    let block = cx.ask(BlockOf { cell: reference.cell })?;
    let piece = Read { definition: Asked::unasked(read.definition), instance: Asked::unasked(read.instance) };
    Ok((piece, block.type_.given(instance)))
}

pub fn type_of_function_type<L: Language, Q: Typing>(
    question: Q,
    function_type: FunctionType<Term>,
    cx: &mut Cx<L>,
) -> Typed<FunctionType<Q::Part>> {
    let (parameter, left) = sort_of(cx, question.of(function_type.parameter, None))?;
    let parameter_value = cx.value(Q::term(function_type.parameter, parameter));
    let (result, right) = cx.scope(|cx| {
        cx.bind(parameter_value)?;
        let (result, found) = question.under(cx, function_type.result.term(), None)?;
        Ok((result, sort_of_value(cx, found)?))
    })?;
    Ok((FunctionType { first: function_type.first, parameter, result }, joined(cx, left, right)?))
}

/// A function has the type expected of it. Where that is a cell not
/// filled yet, it waits for it. Like the match, the choice and the sort,
/// it is kept out of line: inlined into the dispatch, it slows the rules
/// that run most.
#[inline(never)]
pub fn type_of_function<L: Language, Q: Typing>(question: Q, function: Function<Term>, cx: &mut Cx<L>) -> Typed<Function<Q::Part>> {
    let Some(whole) = question.expected() else {
        return Err(refuse("a function is typed against the type expected of it"));
    };
    let head = cx.head(whole)?;
    if let Some(waiting) = head.is::<Waiting>() {
        cx.ask(Filled { cell: waiting.cell })?;
    }
    let Some(expected) = head.is::<FunctionType<Value>>() else {
        return Err(refuse("a function stands where no function is expected"));
    };
    let (body, _) = cx.scope(|cx| {
        let variable = cx.bind(expected.parameter)?;
        question.under(cx, function.body.term(), Some(expected.result.given(variable)))
    })?;
    Ok((Function { body }, whole))
}

pub fn type_of_call<L: Language, Q: Typing>(question: Q, call: Call<Term>, cx: &mut Cx<L>) -> Typed<Call<Q::Part>> {
    let (function, function_type) = question.of(call.function, None).part(cx)?;
    let Some(function_type) = cx.head(function_type)?.is::<FunctionType<Value>>() else {
        return Err(refuse("what is called is not a function"));
    };
    let argument = question.of(call.argument, Some(function_type.parameter)).argument(cx)?;
    let argument_value = cx.value(Q::term(call.argument, argument));
    Ok((Call { function, argument }, function_type.result.given(argument_value)))
}

fn type_of_natural<L: Language>(_: Type, natural: Natural, cx: &mut Cx<L>) -> Typed<Natural> {
    Ok((natural, cx.ask(BaseSort { of: make(Natural) })?))
}

fn type_of_zero<L: Language>(_: Type, zero: Zero, _: &mut Cx<L>) -> Typed<Zero> {
    Ok((zero, make(Natural)))
}

fn type_of_successor<L: Language>(question: Type, successor: Successor<Term>, cx: &mut Cx<L>) -> Typed<Successor<Asked<Type>>> {
    let natural = make(Natural);
    let of = cx.part(question.of(successor.of, Some(natural)))?;
    Ok((Successor { of }, natural))
}

#[inline(never)]
pub fn type_of_match<L: Language, Q: Typing>(question: Q, matched: Match<Term>, cx: &mut Cx<L>) -> Typed<Match<Q::Part>> {
    let (result, result_value) = question.result(cx, matched.result)?;
    let natural = make(Natural);
    let (on, _) = question.of(matched.on, Some(natural)).part(cx)?;
    let taken = taken(cx, Q::term(matched.on, on))?;
    let (zero, _) = branch(cx, taken, make(Zero), |cx| question.of(matched.zero, Some(result_value)).part(cx))?;
    let (successor, _) = cx.scope(|cx| {
        let variable = cx.bind(natural)?;
        branch(cx, taken, make(Successor { of: variable }), |cx| question.under(cx, matched.successor.term(), Some(result_value)))
    })?;
    Ok((Match { on, result, zero, successor }, result_value))
}

fn type_of_flag<L: Language>(_: Type, flag: Flag, cx: &mut Cx<L>) -> Typed<Flag> {
    Ok((flag, cx.ask(BaseSort { of: make(Flag) })?))
}

fn type_of_off<L: Language>(_: Type, off: Off, _: &mut Cx<L>) -> Typed<Off> {
    Ok((off, make(Flag)))
}

fn type_of_on<L: Language>(_: Type, on: On, _: &mut Cx<L>) -> Typed<On> {
    Ok((on, make(Flag)))
}

#[inline(never)]
pub fn type_of_choose<L: Language, Q: Typing>(question: Q, chosen: Choose<Term>, cx: &mut Cx<L>) -> Typed<Choose<Q::Part>> {
    let (result, result_value) = question.result(cx, chosen.result)?;
    let (flag, _) = question.of(chosen.flag, Some(make(Flag))).part(cx)?;
    let taken = taken(cx, Q::term(chosen.flag, flag))?;
    let (off, _) = branch(cx, taken, make(Off), |cx| question.of(chosen.off, Some(result_value)).part(cx))?;
    let (on, _) = branch(cx, taken, make(On), |cx| question.of(chosen.on, Some(result_value)).part(cx))?;
    Ok((Choose { flag, result, off, on }, result_value))
}

/// The sort of a sort is the sort one level above.
#[inline(never)]
pub fn type_of_sort<L: Language, Q: Typing>(question: Q, sort: Sort<Term>, cx: &mut Cx<L>) -> Typed<Sort<Q::Part>> {
    let (level, level_value) = question.level(cx, sort.level)?;
    let above = cx.ask(Raised { level: level_value })?;
    Ok((Sort { level }, make(Sort { level: above })))
}

/// A sequence is typed statement by statement, each read by those after
/// it as a variable that is its value; its type is its last statement's.
fn type_of_statements<L: Language>(question: Type, statements: Statements<Term>, cx: &mut Cx<L>) -> Typed<Statements<Asked<Type>>> {
    let items = statements.items.items();
    let Some(last) = items.len().checked_sub(1) else {
        return Err(refuse("a sequence with no statement"));
    };
    let asked = cx.scope(|sequence| {
        let mut asked = Vec::with_capacity(items.len());
        for (at, &item) in items.iter().enumerate() {
            let typed = sequence.part(question.of(item, if at == last { question.expected } else { None }))?;
            if at < last {
                let value = sequence.value(item);
                sequence.define(typed.answer()?, value)?;
            }
            asked.push(typed);
        }
        Ok(asked)
    })?;
    let type_ = asked[last].answer()?;
    Ok((Statements { items: Asks::of(asked) }, type_))
}

/// A sequence steps to the value of its last statement, its statements
/// computed in a loop.
fn unfold_statements<L: Language>(_: Unfold, statements: Statements<Value>, _: &mut Cx<L>) -> Got<Option<Value>> {
    Ok(statements.items.sequenced().last().copied())
}

fn type_of_lowest<L: Language>(_: Type, _: Lowest, _: &mut Cx<L>) -> Typed<Lowest> {
    Err(refuse("a level is no term with a type"))
}

fn is_sort<L: Language>(_: IsSort, _: Sort<Value>, _: &mut Cx<L>) -> Got<bool> {
    Ok(true)
}

/// A type the language gives is of the lowest sort.
fn base_sort<L: Language>(_: BaseSort, _: Value, _: &mut Cx<L>) -> Got<Value> {
    Ok(make(Sort { level: make(Lowest) }))
}

/// A function type is of the sort of the highest of its binder's level and
/// its result's.
fn joined_sorts<L: Language>(_: Joined, sorts: (Sort<Value>, Sort<Value>), cx: &mut Cx<L>) -> Got<Value> {
    let level = cx.ask(Highest { left: sorts.0.level, right: sorts.1.level })?;
    Ok(make(Sort { level }))
}

/// Two sorts are one where their levels are; one fits another where its
/// level is at most the other's.
fn equal_sorts<L: Language>(question: Equal, sorts: (Sort<Value>, Sort<Value>), cx: &mut Cx<L>) -> Got<()> {
    let (left, right) = sorts;
    cx.ask(AtMost { lower: left.level, upper: right.level })?;
    match question.relation {
        Relation::Fits => Ok(()),
        Relation::Same => cx.ask(AtMost { lower: right.level, upper: left.level }),
    }
}

// --------------------------------------------------------------- comparing

/// Two function types are one binder for binder; one fits another by its
/// result.
fn equal_function_types<L: Language>(question: Equal, types: (FunctionType<Value>, FunctionType<Value>), cx: &mut Cx<L>) -> Got<()> {
    let (left, right) = types;
    if left.first != right.first {
        return Err(refuse("the two function types differ in where a function begins"));
    }
    same(cx, left.parameter, right.parameter)?;
    let variable = fresh(left.result, right.result)?;
    compare(cx, left.result.given(variable), right.result.given(variable), question.relation)
}

/// Two functions are the same where they give the same for a variable.
fn equal_functions<L: Language>(_: Equal, functions: (Function<Value>, Function<Value>), cx: &mut Cx<L>) -> Got<()> {
    let (left, right) = functions;
    let variable = fresh(left.body, right.body)?;
    same(cx, left.body.given(variable), right.body.given(variable))
}

/// A function is the same as what gives the same when it is called.
fn equal_function_and_other<L: Language>(_: Equal, pair: (Function<Value>, Value), cx: &mut Cx<L>) -> Got<()> {
    let (function, other) = pair;
    let variable = fresh(function.body, other)?;
    same(cx, function.body.given(variable), make(Call { function: other, argument: variable }))
}

fn equal_other_and_function<L: Language>(_: Equal, pair: (Value, Function<Value>), cx: &mut Cx<L>) -> Got<()> {
    let (other, function) = pair;
    let variable = fresh(other, function.body)?;
    same(cx, make(Call { function: other, argument: variable }), function.body.given(variable))
}

/// Two mentions that do not unfold are one where they are of one block
/// and read it at one reading, or the block has no body: nothing of it
/// depends on the reading.
fn equal_reads<L: Language>(_: Equal, reads: (Read<Value>, Read<Value>), cx: &mut Cx<L>) -> Got<()> {
    let (left, right) = reads;
    same(cx, left.definition, right.definition)?;
    if let Some(waiting) = left.definition.is::<Waiting>()
        && cx.ask(BlockOf { cell: waiting.cell }).is_ok_and(|block| block.declared)
    {
        return Ok(());
    }
    same(cx, left.instance, right.instance)
}

/// Two mentions compared as written: one where they are of one block read
/// at one reading; otherwise compared again once one has taken a step.
fn equal_reads_unfolding<L: Language>(question: Equal, reads: (Read<Value>, Read<Value>), cx: &mut Cx<L>) -> Got<()> {
    equal_reads(question, reads, cx).or_else(|stop| unfolded(cx, question, stop))
}

/// A mention of an admitted block steps to its body at the mention's
/// reading, where every feature permits it to unfold.
fn unfold_read<L: Language>(question: Unfold, read: Read<Value>, cx: &mut Cx<L>) -> Got<Option<Value>> {
    let Some(reading) = read.definition.is::<Reading<Value>>() else { return Ok(None) };
    if !cx.ask(Unfolds { read: question.of })? {
        return Ok(None);
    }
    Ok(Some(reading.body.given(read.instance)))
}

/// How a value of the language computes, and how two are compared where
/// part by part is not the answer: the same in every language.
pub fn comparisons<L: Language>(app: App<L, impl Rules<L>>) -> App<L, impl Rules<L>> {
    app.answer(equal_function_types)
        .answer(equal_functions)
        .answer(equal_function_and_other)
        .answer(equal_other_and_function)
        .answer(equal_reads_unfolding)
        .answer(unfold_read)
        .answer(equal_sorts)
        .answer(is_sort)
        .answer(base_sort)
        .answer(joined_sorts)
        .answer(call_of_function)
        .answer(match_of_zero)
        .answer(match_of_successor)
        .answer(choose_of_off)
        .answer(choose_of_on)
}

/// Typing in the kernel: what is valid.
pub fn kernel<L: Language>(app: App<L, impl Rules<L>>) -> App<L, impl Rules<L>> {
    app.add_plugin(comparisons)
        .by_parts(type_of_variable)
        .by_parts(type_of_read)
        .by_parts(type_of_function_type::<L, Type>)
        .by_parts(type_of_function::<L, Type>)
        .by_parts(type_of_call::<L, Type>)
        .by_parts(type_of_natural)
        .by_parts(type_of_zero)
        .by_parts(type_of_successor)
        .by_parts(type_of_match::<L, Type>)
        .by_parts(type_of_flag)
        .by_parts(type_of_off)
        .by_parts(type_of_on)
        .by_parts(type_of_choose::<L, Type>)
        .by_parts(type_of_sort::<L, Type>)
        .by_parts(type_of_lowest)
        .by_parts(type_of_statements)
        .answer(unfold_statements)
        .answer(admit_defined)
        .answer(admit_declared)
}
