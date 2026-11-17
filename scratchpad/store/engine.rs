//! The engine: what every feature shares.
//!
//! **Pieces.** A term is kept once for each shape, behind a handle; a
//! value is made where it is computed. A kind of piece is a plain struct
//! whose parts are handles (`Kind`): from the one function that says its
//! parts, the engine evaluates a term, reads a value back, compares two
//! values part by part and writes a term again. What is written is a term
//! like any other. Variables and cells are the engine's own, because
//! binding is. Computing is a question like any other (`Unfold`): the
//! step a value takes is what its rules answer.
//!
//! **One store.** Everything a language knows is the answer to a question
//! (`Question`), kept in its context (`Cx`): one entry for each answer,
//! with the question, the answer and the record of what answering it read,
//! asked and told. A question about a piece is answered by the rule its
//! language gives for the piece's kind; a question about nothing
//! (`Subject = ()`) is answered only by being told (`Cx::tell`). From the
//! record the engine derives, with nothing written in any rule:
//! - memory: an answer is given again wherever what it read gives the
//!   same: the depth, where it read the depth, the types of the variables
//!   it read, and the cells and facts it found empty. An answer is found
//!   by the place of its subject, the number of the piece it is about,
//!   with no hash: the answers about one piece are a chain, the latest
//!   first. A fact is found by its question;
//! - undo: a question with no answer leaves nothing, and neither does a
//!   closure run by `attempt` that fails;
//! - waiting: an answer told of a question a rule answers is checked; where
//!   the check waits for something nobody told yet, it is kept with its
//!   scope and checked again when that is told. What still waits when an
//!   `attempt` ends refuses it;
//! - reading a record: the facts told while something was answered
//!   (`told`), and what a rule that answers part by part handed back of
//!   each part (`parts`), so that an analysis that rides on typing reads,
//!   by place, what typing asked of each part. A living record's facts
//!   are always in the store: undo
//!   drops facts and records together, so a record used again is only
//!   linked to whoever asked.
//! A cell is the engine's own told question (`Filled`), kept beside the
//! pieces because evaluation reads it.
//!
//! Time: a piece is made or read in O(1) expected. A value is O(its term)
//! the first time and O(1) after where it is kept. Two values are compared
//! in O(the parts read until they differ). A question is found in O(1)
//! expected and checked in O(the variables and empty things it read); an
//! answer found costs its rule and O(what it asked and told) to record.
//! Space: an entry for each answer, and a word for each part it handed
//! back.

use std::any::{Any, TypeId};
use std::cell::{Cell as Flag, RefCell, UnsafeCell};
use std::collections::HashMap;
use std::hash::{BuildHasher, BuildHasherDefault, Hash, Hasher};
use std::marker::PhantomData;
use std::rc::Rc;

// ---------------------------------------------------------------- hashing

/// A hash for small keys of handles: one multiplication a word.
#[derive(Default)]
pub struct Mix(u64);

impl Hasher for Mix {
    fn finish(&self) -> u64 {
        self.0.rotate_left(26)
    }
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(word));
        }
    }
    fn write_u8(&mut self, word: u8) {
        self.write_u64(word as u64);
    }
    fn write_u16(&mut self, word: u16) {
        self.write_u64(word as u64);
    }
    fn write_u32(&mut self, word: u32) {
        self.write_u64(word as u64);
    }
    fn write_usize(&mut self, word: usize) {
        self.write_u64(word as u64);
    }
    fn write_u64(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}

pub type Map<K, V> = HashMap<K, V, BuildHasherDefault<Mix>>;

fn hashed<K: Hash>(key: &K) -> u64 {
    BuildHasherDefault::<Mix>::default().hash_one(key)
}

// ---------------------------------------------------------------- handles

/// The engine's kinds: of terms, a variable and a reference; of values, a
/// free variable and an empty cell.
const VARIABLE: u16 = 0;
const REFERENCE: u16 = 1;
const FREE: u16 = 0;
const WAITING: u16 = 1;

/// As many variables may be open at once. One more is refused.
pub const DEEPEST: u32 = REACH - 1;

/// How far a piece reaches, as a handle keeps it: one more is kept as this.
const REACH: u32 = (1 << 21) - 1;

/// As many kinds of piece in a phase.
const KINDS: usize = 1 << 10;

/// As many questions may be open at once. One more is refused.
const LONGEST: u32 = 200_000;

/// A kept piece: its kind, its place among the pieces of the kind, how
/// far it reaches (a term: how many variables around it it mentions; a
/// value: one more than the highest variable it mentions) and whether it
/// waits for a cell (a value) or reads one (a term).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Piece(u64);

impl Piece {
    fn new(kind: u16, index: u32, reach: u32, waits: bool) -> Piece {
        Piece((waits as u64) << 63 | (reach.min(REACH) as u64) << 42 | (kind as u64) << 32 | index as u64)
    }
    fn kind(self) -> u16 {
        (self.0 >> 32) as u16 & (KINDS as u16 - 1)
    }
    fn index(self) -> u32 {
        self.0 as u32
    }
    fn reach(self) -> u32 {
        (self.0 >> 42) as u32 & REACH
    }
    fn waits(self) -> bool {
        self.0 >> 63 == 1
    }
}

/// A term: what is written, and what the kernel is shown.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Term(Piece);

/// What a term comes to. A value is always computed as far as it goes.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Value(Piece);

/// A term under one more variable.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Body(Term);

/// A body with the values of the variables around it: a value under one
/// more variable.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Closure {
    environment: Environment,
    body: Body,
}

/// The value of each open variable, the innermost first: a list, or the
/// identity of a scope of some depth, where each variable is its own free
/// variable and nothing is listed.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Environment(u64);

/// A place that is filled once with a value: a definition, or what an
/// elaborator does not know yet. A cell nobody fills is a fresh name.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct Cell(u32);

/// A part left out: a piece at this phase is its own data and no more.
#[doc(hidden)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Outline;

/// A variable in a term, counted from the innermost binder.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Variable {
    pub index: u32,
}

/// A variable left open in a value, counted from the outermost binder.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Free {
    pub level: u32,
}

/// A cell read in a term.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Reference {
    pub cell: Cell,
}

/// A cell read in a value, while the cell is empty.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Waiting {
    pub cell: Cell,
}

impl Term {
    pub fn variable(index: u32) -> Term {
        Term(Piece::new(VARIABLE, index, index + 1, false))
    }
    pub fn reference(cell: Cell) -> Term {
        Term(Piece::new(REFERENCE, cell.0, 0, true))
    }
    /// The name of its kind.
    pub fn name(self) -> &'static str {
        core().terms.borrow().list[self.0.kind() as usize].name
    }
    /// The term as a piece of a kind, where it is one.
    pub fn is<C: Pattern<Term>>(self) -> Option<C> {
        let core = core();
        let of = core.terms.borrow().list[self.0.kind() as usize].of;
        C::kind().is_none_or(|kind| kind == of).then(|| C::read(core, self))
    }
}

impl Value {
    fn free(level: u32) -> Value {
        Value(Piece::new(FREE, level, level + 1, false))
    }
    fn waiting(core: &Core, cell: Cell) -> Value {
        Value(Piece::new(WAITING, cell.0, core.cells.borrow().depth(cell), true))
    }
    /// The value as a piece of a kind, where it is one. A cell filled
    /// since the value was made is read through first.
    pub fn is<C: Pattern<Value>>(self) -> Option<C> {
        let core = core();
        let value = force(core, self);
        let of = core.values.borrow().list[value.0.kind() as usize].of;
        C::kind().is_none_or(|kind| kind == of).then(|| C::read(core, value))
    }
    /// The name of its kind, cells filled since read through.
    pub fn name(self) -> &'static str {
        let core = core();
        core.values.borrow().list[force(core, self).0.kind() as usize].name
    }
    /// One more than the highest variable the value mentions.
    pub fn reach(self) -> u32 {
        self.0.reach()
    }
}

impl Body {
    /// `term`, which mentions one more variable than what is around it.
    pub fn under(term: Term) -> Body {
        Body(term)
    }
    /// The term under the variable.
    pub fn term(self) -> Term {
        self.0
    }
    /// The body as a value under its variable, where it mentions no
    /// other variable.
    pub fn alone(self) -> Closure {
        assert!(self.0.0.reach() <= 1, "a body stands alone where it mentions its own variable only");
        Closure { environment: Environment::EMPTY, body: self }
    }
}

impl Closure {
    /// The value under the variable, with `value` for the variable.
    pub fn given(self, value: Value) -> Value {
        let core = core();
        evaluate_in(core, self.body.0, push(core, self.environment, value))
    }
}

const IDENTITY: u64 = 1 << 31;

impl Environment {
    const EMPTY: Environment = Environment(0);
    /// Each of `depth` variables is its own free variable.
    fn identity(depth: u32) -> Environment {
        Environment((depth as u64) << 32 | IDENTITY | depth as u64)
    }
    fn is_identity(self) -> bool {
        self.0 & IDENTITY != 0
    }
    fn index(self) -> usize {
        self.0 as u32 as usize
    }
    fn reach(self) -> u32 {
        (self.0 >> 32) as u32
    }
}

impl Cell {
    /// How many variables were open where the cell was made: what fills
    /// it may mention those and no other.
    pub fn depth(self) -> u32 {
        core().cells.borrow().depth(self)
    }
}

impl Waiting {
    pub fn value(self) -> Value {
        Value::waiting(core(), self.cell)
    }
}

// ------------------------------------------------------------- the kinds

/// Where a piece lives: a term or a value.
pub trait Phase: Copy + Eq + Hash + 'static {
    /// A part under one more variable.
    type Under: Copy + Eq + Hash + 'static;
    /// A part that is a list, each item under the items before it.
    type List: Copy + Eq + Hash + 'static;
}

impl Phase for Term {
    type Under = Body;
    type List = Terms;
}

impl Phase for Value {
    type Under = Closure;
    type List = Values;
}

/// A list left out is its length.
impl Phase for Outline {
    type Under = Outline;
    type List = u32;
}

/// A kind of piece: one struct for the term and the value, whose parts
/// are handles of the phase. Every piece it holds is one of its parts.
pub trait Kind<P: Phase>: Copy + Eq + Hash + 'static {
    const NAME: &'static str;
    /// The same struct at another phase.
    type In<Q: Phase>: Kind<Q>;
    /// The struct with each part taken to another phase. `used` is the
    /// part a use is of: a use whose used part was made is computed.
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Self::In<Q>;
}

/// What takes each part of a piece from one phase to another.
pub trait Parts<P: Phase, Q: Phase> {
    fn piece(&mut self, piece: P) -> Q;
    fn used(&mut self, piece: P) -> Q {
        self.piece(piece)
    }
    fn under(&mut self, under: P::Under) -> Q::Under;
    fn list(&mut self, list: P::List) -> Q::List;
}

/// A list of terms, each under the items before it: an item may mention
/// the items before it as variables, the nearest first. A sequence of
/// statements, the fields of a record, a literal: a loop over an array,
/// never a nesting. Kept once for each list.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Terms(u32);

/// A list of terms each under the items before it, with the values of the
/// variables around: an item is computed where it is read, given the
/// values of the items before it.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Values {
    environment: Environment,
    terms: Terms,
}

/// The lists of terms, each kept once.
/// The lists of terms, each kept once, marked with how far each reaches
/// past its items' binders and whether it reads a cell.
type Lists = Kept<Box<[Term]>, (u32, bool)>;

impl Terms {
    /// The list of these items.
    pub fn of(items: &[Term]) -> Terms {
        let lists = core().lists.borrow_mut();
        if let Some(list) = lists.find(items) {
            return Terms(list);
        }
        writes(core());
        let reach = items.iter().enumerate().map(|(at, item)| item.0.reach().saturating_sub(at as u32)).max().unwrap_or(0);
        let waits = items.iter().any(|item| item.0.waits());
        Terms(lists.add(items.into(), (reach, waits)))
    }
    /// The items, read at once.
    pub fn items(self) -> &'static [Term] {
        let lists = core().lists.borrow();
        // A list is boxed and kept as long as the run.
        unsafe { &*(&**lists.item(self.0) as *const [Term]) }
    }
    fn reach(self) -> (u32, bool) {
        core().lists.borrow().mark(self.0)
    }
}

impl Values {
    /// How many items.
    pub fn len(self) -> usize {
        self.terms.items().len()
    }
    /// The item at a place, given values for the items before it, the
    /// first first.
    pub fn given(self, at: usize, before: &[Value]) -> Value {
        let core = core();
        let environment = before[..at].iter().fold(self.environment, |environment, &value| push(core, environment, value));
        evaluate_in(core, self.terms.items()[at], environment)
    }
    /// Each item, given the values of the items before it: the values of
    /// a sequence, computed in a loop.
    pub fn sequenced(self) -> Vec<Value> {
        let core = core();
        let mut environment = self.environment;
        let mut values = Vec::with_capacity(self.len());
        for &term in self.terms.items() {
            let value = evaluate_in(core, term, environment);
            environment = push(core, environment, value);
            values.push(value);
        }
        values
    }
}

/// What a rule may ask to be given in place of a handle: a piece of one
/// kind, or the handle itself for a piece of any kind.
pub trait Pattern<H>: Copy + 'static {
    #[doc(hidden)]
    const NAME: &'static str;
    /// Whether it names a piece of any kind.
    #[doc(hidden)]
    const ANY: bool;
    /// The kind it names.
    #[doc(hidden)]
    fn kind() -> Option<TypeId>;
    #[doc(hidden)]
    fn read(core: &Core, handle: H) -> Self;
}

impl Pattern<Term> for Term {
    const NAME: &'static str = "anything";
    const ANY: bool = true;
    fn kind() -> Option<TypeId> {
        None
    }
    fn read(_: &Core, term: Term) -> Term {
        term
    }
}

impl Pattern<Value> for Value {
    const NAME: &'static str = "anything";
    const ANY: bool = true;
    fn kind() -> Option<TypeId> {
        None
    }
    fn read(_: &Core, value: Value) -> Value {
        value
    }
}

impl Pattern<Term> for Variable {
    const NAME: &'static str = "variable";
    const ANY: bool = false;
    fn kind() -> Option<TypeId> {
        Some(TypeId::of::<Variable>())
    }
    fn read(_: &Core, term: Term) -> Variable {
        Variable { index: term.0.index() }
    }
}

impl Pattern<Term> for Reference {
    const NAME: &'static str = "reference";
    const ANY: bool = false;
    fn kind() -> Option<TypeId> {
        Some(TypeId::of::<Reference>())
    }
    fn read(_: &Core, term: Term) -> Reference {
        Reference { cell: Cell(term.0.index()) }
    }
}

impl Pattern<Value> for Free {
    const NAME: &'static str = "free variable";
    const ANY: bool = false;
    fn kind() -> Option<TypeId> {
        Some(TypeId::of::<Free>())
    }
    fn read(_: &Core, value: Value) -> Free {
        Free { level: value.0.index() }
    }
}

impl Pattern<Value> for Waiting {
    const NAME: &'static str = "empty cell";
    const ANY: bool = false;
    fn kind() -> Option<TypeId> {
        Some(TypeId::of::<Waiting>())
    }
    fn read(_: &Core, value: Value) -> Waiting {
        Waiting { cell: Cell(value.0.index()) }
    }
}

impl<C: Kind<Term>> Pattern<Term> for C {
    const NAME: &'static str = C::NAME;
    const ANY: bool = false;
    fn kind() -> Option<TypeId> {
        Some(TypeId::of::<C>())
    }
    #[inline(always)]
    fn read(core: &Core, term: Term) -> C {
        core.terms.borrow().read(term.0)
    }
}

impl<C: Kind<Value>> Pattern<Value> for C {
    const NAME: &'static str = C::NAME;
    const ANY: bool = false;
    fn kind() -> Option<TypeId> {
        Some(TypeId::of::<C>())
    }
    #[inline(always)]
    fn read(core: &Core, value: Value) -> C {
        core.values.borrow().read(value.0)
    }
}

// ------------------------------------------------------------ the pieces

/// What a store keeps, each once, numbered in the order it was made,
/// with a mark of each: the pieces of a kind, the environments, the lists.
/// A store over a frozen one (`Engine::over`) numbers on from where the
/// frozen one ends, and finds there first what it holds.
struct Kept<T, M> {
    items: Vec<T>,
    marks: Vec<M>,
    found: Map<T, u32>,
    base: *const Kept<T, M>,
    start: u32,
}

impl<T: Clone + Eq + Hash, M: Copy> Kept<T, M> {
    fn new() -> Kept<T, M> {
        Kept { items: Vec::new(), marks: Vec::new(), found: Map::default(), base: std::ptr::null(), start: 0 }
    }

    /// A store over a frozen one, which outlives it (`Core::base`).
    fn over(base: &Kept<T, M>) -> Kept<T, M> {
        Kept { base, start: base.next(), ..Kept::new() }
    }

    fn base(&self) -> Option<&Kept<T, M>> {
        // Frozen, and held by the core of this store.
        unsafe { self.base.as_ref() }
    }

    fn next(&self) -> u32 {
        self.start + self.items.len() as u32
    }

    fn find<K: Hash + Eq + ?Sized>(&self, item: &K) -> Option<u32>
    where
        T: std::borrow::Borrow<K>,
    {
        self.base().and_then(|base| base.find(item)).or_else(|| self.found.get(item).copied())
    }

    fn item(&self, index: u32) -> &T {
        match index.checked_sub(self.start) {
            Some(own) => &self.items[own as usize],
            None => self.base().expect("a store under this one").item(index),
        }
    }

    fn mark(&self, index: u32) -> M {
        match index.checked_sub(self.start) {
            Some(own) => self.marks[own as usize],
            None => self.base().expect("a store under this one").mark(index),
        }
    }

    fn add(&mut self, item: T, mark: M) -> u32 {
        let index = self.next();
        self.found.insert(item.clone(), index);
        self.items.push(item);
        self.marks.push(mark);
        index
    }
}

/// The pieces of one kind.
type Store<C> = Kept<C, Piece>;

/// What the engine does with the terms of a kind.
#[derive(Clone, Copy)]
struct TermDoes {
    /// The parts evaluating a term of the kind evaluates, in order, and
    /// the value made of their values.
    pieces: fn(&Core, Piece, &mut Vec<Term>),
    build: fn(&Core, Piece, Environment, Option<&[Value]>) -> Option<Value>,
    rewrite: fn(&Rewriting, Piece, u32) -> Term,
    used: fn(&Core, Piece) -> Option<Term>,
    parts: fn(&Core, Piece, &mut Vec<Term>),
}

/// What the engine does with the values of a kind.
#[derive(Clone, Copy)]
struct ValueDoes {
    force: fn(&Core, Value) -> Value,
    quote: fn(&Core, Piece, u32) -> Term,
    parts: fn(&Core, Piece, Value, &mut Vec<Value>),
    alike: fn(&Core, Piece, Piece) -> bool,
    used: fn(&Core, Piece) -> Option<Value>,
    reuse: fn(&Core, Value, Value) -> Value,
}

/// A kind the engine knows: its name, the type of its pieces and its
/// store, numbered in the order the run met it.
struct Known<D> {
    name: &'static str,
    of: TypeId,
    store: Box<dyn Any>,
    /// A store of the kind over this one.
    over: fn(&dyn Any) -> Box<dyn Any>,
    does: Option<D>,
    /// For each term of the kind, its value where it was evaluated closed
    /// or under the identity of a scope, and that environment.
    values: Vec<Option<(Environment, Value)>>,
}

/// The kinds of one phase.
struct Kinds<D> {
    list: Vec<Known<D>>,
    numbers: Map<TypeId, u16>,
    base: *const Kinds<D>,
}

impl<D> Kinds<D> {
    fn new<A: 'static, B: 'static>(first: &'static str, second: &'static str) -> Kinds<D> {
        let known = |name, of| Known { name, of, store: Box::new(()), over: |_| Box::new(()), does: None, values: Vec::new() };
        let numbers = [(TypeId::of::<A>(), 0), (TypeId::of::<B>(), 1)].into_iter().collect();
        Kinds { list: vec![known(first, TypeId::of::<A>()), known(second, TypeId::of::<B>())], numbers, base: std::ptr::null() }
    }

    /// The kinds over frozen ones: numbered alike, each store over its own.
    fn over(base: &Kinds<D>) -> Kinds<D>
    where
        D: Copy,
    {
        let list = base
            .list
            .iter()
            .map(|known| Known {
                name: known.name,
                of: known.of,
                store: (known.over)(known.store.as_ref()),
                over: known.over,
                does: known.does,
                values: Vec::new(),
            })
            .collect();
        Kinds { list, numbers: base.numbers.clone(), base }
    }

    /// The value kept of a term, here or in the store under this one.
    fn kept(&self, kind: u16, index: usize) -> Option<(Environment, Value)> {
        let own = self.list[kind as usize].values.get(index).copied().flatten();
        // Frozen, and held by the core of this store.
        own.or_else(|| unsafe { self.base.as_ref() }.filter(|base| (kind as usize) < base.list.len()).and_then(|base| base.kept(kind, index)))
    }

    /// The number of a type of piece: its store is made the first time.
    #[inline]
    fn number<C: Clone + Eq + Hash + 'static>(&mut self, name: &'static str) -> u16 {
        if let Some(&number) = self.numbers.get(&TypeId::of::<C>()) {
            return number;
        }
        let number = self.list.len() as u16;
        assert!(self.list.len() < KINDS, "as many kinds of piece in a phase as a handle holds");
        let store = Box::new(Store::<C>::new());
        let over: fn(&dyn Any) -> Box<dyn Any> = |base| Box::new(Store::<C>::over(base.downcast_ref().expect("the store of the kind")));
        self.list.push(Known { name, of: TypeId::of::<C>(), store, over, does: None, values: Vec::new() });
        self.numbers.insert(TypeId::of::<C>(), number);
        number
    }

    #[inline]
    fn store<C: Clone + Eq + Hash + 'static>(&mut self, number: u16) -> &mut Store<C> {
        let known = &mut self.list[number as usize];
        debug_assert!(known.of == TypeId::of::<C>(), "a kind keeps the pieces of one type");
        // The number was given the type when the store was made (`number`).
        unsafe { &mut *(known.store.as_mut() as *mut dyn Any as *mut Store<C>) }
    }

    #[inline]
    fn read<C: Copy + Eq + Hash + 'static>(&self, piece: Piece) -> C {
        let known = &self.list[piece.kind() as usize];
        debug_assert!(known.of == TypeId::of::<C>(), "a piece of another kind");
        // As in `store`: the number of a piece's kind is of one type.
        let store = unsafe { &*(known.store.as_ref() as *const dyn Any as *const Store<C>) };
        *store.item(piece.index())
    }
}

impl<D: Copy> Kinds<D> {
    fn does(&self, number: u16) -> D {
        self.list[number as usize].does.expect("a piece of the kind was made")
    }
}

/// The cells, numbered in the order made, on from those of the frozen
/// store under them, which are never filled here.
struct Cells {
    content: Vec<Option<Value>>,
    depth: Vec<u32>,
    /// The scope each was made in, where a context made it (`Cx::cell`).
    made_in: Vec<Scope<Binding>>,
    /// The greatest depth a cell was made at.
    deepest: u32,
    base: *const Cells,
    start: u32,
}

impl Cells {
    fn new() -> Cells {
        Cells { content: Vec::new(), depth: Vec::new(), made_in: Vec::new(), deepest: 0, base: std::ptr::null(), start: 0 }
    }

    fn over(base: &Cells) -> Cells {
        Cells { deepest: base.deepest, base, start: base.start + base.content.len() as u32, ..Cells::new() }
    }

    fn base(&self) -> &Cells {
        // Frozen, and held by the core of these cells.
        unsafe { self.base.as_ref() }.expect("cells under these")
    }

    fn content(&self, cell: Cell) -> Option<Value> {
        match cell.0.checked_sub(self.start) {
            Some(own) => self.content[own as usize],
            None => self.base().content(cell),
        }
    }

    fn depth(&self, cell: Cell) -> u32 {
        match cell.0.checked_sub(self.start) {
            Some(own) => self.depth[own as usize],
            None => self.base().depth(cell),
        }
    }

    fn made_in(&self, cell: Cell) -> Scope<Binding> {
        match cell.0.checked_sub(self.start) {
            Some(own) => self.made_in[own as usize],
            None => self.base().made_in(cell),
        }
    }

    fn add(&mut self, depth: u32, made_in: Scope<Binding>) -> Cell {
        self.content.push(None);
        self.depth.push(depth);
        self.made_in.push(made_in);
        self.deepest = self.deepest.max(depth);
        Cell(self.start + self.content.len() as u32 - 1)
    }

    /// Fills a cell of its own, or empties it again.
    fn set(&mut self, cell: Cell, value: Option<Value>) -> Got<()> {
        let own = cell.0.checked_sub(self.start).ok_or_else(|| refuse("a cell of the frozen store is filled"))?;
        self.content[own as usize] = value;
        Ok(())
    }
}


/// What the engine takes back when a question has no answer.
enum Undone {
    Filled(Cell),
    Kept(Term, Option<(Environment, Value)>),
}


/// A part of what a run shares, read and written by the engine's own
/// functions on one thread. None of them holds what it read across a
/// call that writes the same part: each copies out what it reads.
#[derive(Default)]
struct Shared<T>(UnsafeCell<T>);

impl<T> Shared<T> {
    fn new(value: T) -> Shared<T> {
        Shared(UnsafeCell::new(value))
    }
    #[inline(always)]
    fn borrow(&self) -> &T {
        // One thread, and no reference held across a write (above).
        unsafe { &*self.0.get() }
    }
    #[inline(always)]
    #[allow(clippy::mut_from_ref, reason = "the engine's own discipline, above")]
    fn borrow_mut(&self) -> &mut T {
        unsafe { &mut *self.0.get() }
    }
}

/// What a run shares: the pieces, the cells and the values kept, how uses
/// step, and what the answers being found read empty.
#[doc(hidden)]
pub struct Core {
    terms: Shared<Kinds<TermDoes>>,
    values: Shared<Kinds<ValueDoes>>,
    environments: Shared<Environments>,
    lists: Shared<Lists>,
    /// The lists of parts handed back, by the question asked of them.
    asks: Shared<Map<TypeId, Box<dyn Any>>>,
    cells: Shared<Cells>,
    /// What was filled and kept while a question is open.
    log: Shared<Vec<Undone>>,
    /// The cells and facts the answers being found read and found empty.
    empties: Shared<Vec<On>>,
    spare: Shared<Vec<Vec<Value>>>,
    evaluations: Shared<Evaluations>,
    scopes: Shared<Map<TypeId, Box<dyn Any>>>,
    /// The questions open, in every context.
    open: Flag<u32>,
    /// Whether the run is over and the store frozen: read by any thread,
    /// written by none.
    frozen: Flag<bool>,
    tuning: Flag<Tuning>,
    /// The steps taken since no question was open: spent, never taken
    /// back.
    spent: Flag<u64>,
    /// Where the stack stood when the run began.
    stack: Flag<usize>,
    /// How many cells were made: an answer found while one was is new
    /// each time, and is not given again.
    made: Flag<u64>,
    asked: Flag<u64>,
    /// How many times a rule was run for an answer not found.
    ran: Flag<u64>,
    /// The frozen store this one is over, where it is.
    base: Option<std::sync::Arc<Base>>,
}

impl Core {
    fn new() -> Core {
        let nothing = Value(Piece::new(FREE, 0, 0, false));
        Core {
            terms: Shared::new(Kinds::new::<Variable, Reference>("variable", "reference")),
            values: Shared::new(Kinds::new::<Free, Waiting>("free variable", "empty cell")),
            environments: Shared::new({
                let mut environments = Environments::new();
                environments.add((Environment::EMPTY, nothing), Environment::EMPTY);
                environments
            }),
            lists: Shared::new(Lists::new()),
            asks: Shared::default(),
            cells: Shared::new(Cells::new()),
            log: Shared::default(),
            empties: Shared::default(),
            spare: Shared::default(),
            evaluations: Shared::default(),
            scopes: Shared::default(),
            open: Flag::new(0),
            frozen: Flag::new(false),
            tuning: Flag::new(Tuning::default()),
            spent: Flag::new(0),
            stack: Flag::new(0),
            made: Flag::new(0),
            asked: Flag::new(0),
            ran: Flag::new(0),
            base: None,
        }
    }

    /// A store over a frozen one: what it holds is found there, and what
    /// this one makes is numbered on from it.
    fn over(base: &std::sync::Arc<Base>) -> Core {
        let under = &base.core;
        let mut core = Core::new();
        core.terms = Shared::new(Kinds::over(under.terms.borrow()));
        core.values = Shared::new(Kinds::over(under.values.borrow()));
        core.environments = Shared::new(Kept::over(under.environments.borrow()));
        core.lists = Shared::new(Kept::over(under.lists.borrow()));
        core.cells = Shared::new(Cells::over(under.cells.borrow()));
        core.tuning.set(under.tuning.get());
        core.base = Some(base.clone());
        core
    }

    fn borrowed(&self) -> Vec<Value> {
        self.spare.borrow_mut().pop().unwrap_or_default()
    }

    fn returned(&self, mut list: Vec<Value>) {
        list.clear();
        self.spare.borrow_mut().push(list);
    }

    /// That an answer being found read something empty.
    fn read_empty(&self, on: On) {
        if self.open.get() > 0 {
            self.empties.borrow_mut().push(on);
        }
    }

    /// Takes back what was filled and kept since `mark`.
    fn undo(&self, mark: usize) {
        let log = self.log.borrow_mut();
        while log.len() > mark {
            match log.pop().expect("an entry since the mark") {
                Undone::Filled(cell) => self.cells.borrow_mut().set(cell, None).expect("a cell of its own was filled"),
                Undone::Kept(term, before) => {
                    self.terms.borrow_mut().list[term.0.kind() as usize].values[term.0.index() as usize] = before;
                }
            }
        }
    }
}

thread_local! {
    static RUNNING: Flag<*const Core> = const { Flag::new(std::ptr::null()) };
}

/// That the store is written: never where it is frozen.
fn writes(core: &Core) {
    assert!(!core.frozen.get(), "a frozen store is read, not written: a thread that checks writes in a store of its own");
}

/// The engine that runs on this thread.
fn core() -> &'static Core {
    let running = RUNNING.with(Flag::get);
    assert!(!running.is_null(), "a piece is made and a question asked inside `Engine::run`");
    // The engine outlives the run: `Engine::run` holds it until the run
    // ends, and no reference to it leaves the engine's own functions.
    unsafe { &*running }
}

/// What is made of a kind of piece at a phase.
pub trait Makes: Phase {
    #[doc(hidden)]
    fn made<C: Kind<Self>>(core: &Core, construct: C) -> Self;
}

/// The piece of this shape. A value that is a use of what was made is
/// computed: no value is left with a step to take.
pub fn make<P: Makes, C: Kind<P>>(construct: C) -> P {
    P::made(core(), construct)
}

/// How far a term reaches, and whether it reads a cell.
struct TermReach(u32, bool, Option<Term>);

impl Parts<Term, Outline> for TermReach {
    fn piece(&mut self, piece: Term) -> Outline {
        self.0 = self.0.max(piece.0.reach());
        self.1 |= piece.0.waits();
        Outline
    }
    fn used(&mut self, piece: Term) -> Outline {
        self.2 = Some(piece);
        self.piece(piece)
    }
    fn under(&mut self, body: Body) -> Outline {
        let reach = body.0.0.reach();
        self.0 = self.0.max(if reach == REACH { reach } else { reach.saturating_sub(1) });
        self.1 |= body.0.0.waits();
        Outline
    }
    fn list(&mut self, list: Terms) -> u32 {
        let (reach, waits) = list.reach();
        self.0 = self.0.max(reach);
        self.1 |= waits;
        list.items().len() as u32
    }
}

impl Makes for Term {
    fn made<C: Kind<Term>>(core: &Core, construct: C) -> Term {
        let kinds = core.terms.borrow_mut();
        let kind = kinds.number::<C>(C::NAME);
        kinds.list[kind as usize].does.get_or_insert(TermDoes {
            pieces: pieces_kind::<C>,
            build: build_kind::<C>,
            rewrite: rewrite_kind::<C>,
            used: used_term::<C>,
            parts: term_parts::<C>,
        });
        let store = kinds.store::<C>(kind);
        if let Some(index) = store.find(&construct) {
            return Term(store.mark(index));
        }
        let mut reach = TermReach(0, false, None);
        construct.map::<Outline>(&mut reach);
        let store = kinds.store::<C>(kind);
        writes(core);
        let piece = Piece::new(kind, store.next(), reach.0, reach.1);
        store.add(construct, piece);
        Term(piece)
    }
}

struct ValueReach {
    reach: u32,
    used: Option<Value>,
}

impl Parts<Value, Outline> for ValueReach {
    fn piece(&mut self, piece: Value) -> Outline {
        self.reach = self.reach.max(piece.0.reach());
        Outline
    }
    fn used(&mut self, piece: Value) -> Outline {
        self.used = Some(piece);
        self.piece(piece)
    }
    fn under(&mut self, closure: Closure) -> Outline {
        self.reach = self.reach.max(closure.environment.reach());
        Outline
    }
    fn list(&mut self, list: Values) -> u32 {
        self.reach = self.reach.max(list.environment.reach());
        list.len() as u32
    }
}

impl Makes for Value {
    fn made<C: Kind<Value>>(core: &Core, construct: C) -> Value {
        let kind = {
            let kinds = core.values.borrow_mut();
            let kind = kinds.number::<C>(C::NAME);
            kinds.list[kind as usize].does.get_or_insert(ValueDoes {
                force: force_kind::<C>,
                quote: quote_kind::<C>,
                parts: parts_kind::<C>,
                alike: alike_kind::<C>,
                used: used_kind::<C>,
                reuse: reuse_kind::<C>,
            });
            kind
        };
        let mut measure = ValueReach { reach: 0, used: None };
        construct.map::<Outline>(&mut measure);
        let mut waits = false;
        if let Some(used) = measure.used {
            waits = used.0.waits();
        }
        let kinds = core.values.borrow_mut();
        let store = kinds.store::<C>(kind);
        if let Some(index) = store.find(&construct) {
            return Value(store.mark(index));
        }
        writes(core);
        let piece = Piece::new(kind, store.next(), measure.reach, waits);
        store.add(construct, piece);
        Value(piece)
    }
}

// ----------------------------------------------------------- environments

/// The environments, each kept once: equal values in equal environments
/// are one environment, so equal closures are one value.
type Environments = Kept<(Environment, Value), Environment>;

fn push(core: &Core, environment: Environment, value: Value) -> Environment {
    let all = core.environments.borrow_mut();
    if let Some(index) = all.find(&(environment, value)) {
        return all.mark(index);
    }
    writes(core);
    let reach = environment.reach().max(value.0.reach());
    let made = Environment((reach as u64) << 32 | all.next() as u64);
    all.add((environment, value), made);
    made
}

fn lookup(core: &Core, environment: Environment, index: u32) -> Value {
    let all = core.environments.borrow();
    let (mut at, mut index) = (environment, index);
    loop {
        if at.is_identity() {
            let depth = at.reach();
            assert!(index < depth, "a term is evaluated with its variables open");
            return Value::free(depth - 1 - index);
        }
        assert!(at.index() != 0, "a term is evaluated with its variables open");
        let (rest, value) = *all.item(at.index() as u32);
        if index == 0 {
            return value;
        }
        (at, index) = (rest, index - 1);
    }
}

// ------------------------------------------------------------- the cells

/// An empty cell, made where `depth` variables are open. An answer found
/// while a cell was made is new each time, and is not given again.
pub fn cell(depth: u32) -> Cell {
    made(depth, Scope::empty())
}

fn made(depth: u32, made_in: Scope<Binding>) -> Cell {
    let core = core();
    writes(core);
    core.made.set(core.made.get() + 1);
    core.cells.borrow_mut().add(depth, made_in)
}

/// Gives each free variable a value mentions, by level, until `each` says
/// it found what it sought. Time: the parts of the value, those under a
/// binder opened at a fresh level.
fn free_in(core: &Core, value: Value, each: &mut impl FnMut(u32) -> bool) -> bool {
    let value = force(core, value);
    match value.0.kind() {
        FREE => each(value.0.index()),
        WAITING => false,
        kind => {
            let Ok(variable) = fresh(value, value) else { return true };
            let mut parts = core.borrowed();
            (core.values.borrow().does(kind).parts)(core, value.0, variable, &mut parts);
            let found = parts.iter().any(|&part| free_in(core, part, each));
            core.returned(parts);
            found
        }
    }
}

fn content(core: &Core, cell: Cell) -> Option<Value> {
    core.cells.borrow().content(cell)
}

// ------------------------------------------------------------ evaluation

/// What a term comes to in an environment: a loop over the term with a
/// stack of its own, each part evaluated before the piece it is part of,
/// so that a term as deep as it is long takes no stack of the thread.
/// What is under a binder is not evaluated: it is kept with the
/// environment (`Closure`). Time: the parts evaluated, those already kept
/// for a closed term or the identity read once.
fn evaluate_in(core: &Core, term: Term, environment: Environment) -> Value {
    match nested(core, term, environment) {
        Some(value) => value,
        None => deep(core, term, environment),
    }
}

/// What a term too deep to nest on the thread's stack comes to, in the
/// loop.
#[cold]
#[inline(never)]
fn deep(core: &Core, term: Term, environment: Environment) -> Value {
    // Each term, its environment, and once its parts are on the stack of
    // values, how many there are. The stacks are the run's, taken and
    // given back, so that an evaluation allocates nothing once warm.
    let Evaluations { mut work, mut values, mut parts } = std::mem::take(core.evaluations.borrow_mut());
    work.push((term, environment, None));
    while let Some((term, environment, ready)) = work.pop() {
        let kind = term.0.kind();
        match ready {
            None => {
                if let Some(value) = evaluated(core, term, environment) {
                    values.push(value);
                    continue;
                }
                let does = core.terms.borrow().does(kind);
                // Where every part is found with none evaluated, the piece
                // is made at once.
                if let Some(value) = (does.build)(core, term.0, environment, None) {
                    keep(core, term, environment, value);
                    values.push(value);
                    continue;
                }
                parts.clear();
                (does.pieces)(core, term.0, &mut parts);
                work.push((term, environment, Some(parts.len())));
                work.extend(parts.iter().rev().map(|&part| (part, environment, None)));
            }
            Some(count) => {
                let start = values.len() - count;
                let value = (core.terms.borrow().does(kind).build)(core, term.0, environment, Some(&values[start..])).expect("a value for each part");
                values.truncate(start);
                keep(core, term, environment, value);
                values.push(value);
            }
        }
    }
    let value = values.pop().expect("the value of the term");
    *core.evaluations.borrow_mut() = Evaluations { work, values, parts };
    value
}

/// The stacks of an evaluation, kept between evaluations.
#[derive(Default)]
struct Evaluations {
    work: Vec<(Term, Environment, Option<usize>)>,
    values: Vec<Value>,
    parts: Vec<Term>,
}

/// The bytes of the thread's stack taken since the run began.
fn stack_taken(core: &Core) -> usize {
    let here = 0u8;
    core.stack.get().saturating_sub(std::hint::black_box(&here) as *const u8 as usize)
}

/// The value of a term evaluated nesting on the thread's stack, where it
/// needs no more of it than the questions may take (`Tuning::stack`):
/// a shortcut for the terms most are, which changes no value. Deeper,
/// it is not found, and is evaluated in the loop.
fn nested(core: &Core, term: Term, environment: Environment) -> Option<Value> {
    if let Some(value) = evaluated(core, term, environment) {
        return Some(value);
    }
    if stack_taken(core) > core.tuning.get().stack {
        return None;
    }
    let value = (core.terms.borrow().does(term.0.kind()).build)(core, term.0, environment, None)?;
    keep(core, term, environment, value);
    Some(value)
}

/// The value of a term found with no part evaluated: a variable, a cell,
/// or a value kept for a closed term or the identity.
fn evaluated(core: &Core, term: Term, environment: Environment) -> Option<Value> {
    let piece = term.0;
    match piece.kind() {
        VARIABLE => Some(lookup(core, environment, piece.index())),
        REFERENCE => {
            let cell = Cell(piece.index());
            Some(content(core, cell).unwrap_or_else(|| {
                core.read_empty(On::Cell(cell));
                Value::waiting(core, cell)
            }))
        }
        kind if piece.reach() == 0 || environment.is_identity() => {
            let environment = if piece.reach() == 0 { Environment::EMPTY } else { environment };
            core.terms.borrow().kept(kind, piece.index() as usize).filter(|&(at, _)| at == environment).map(|(_, value)| value)
        }
        _ => None,
    }
}

/// Keeps the value of a closed term, or of a term under the identity.
fn keep(core: &Core, term: Term, environment: Environment, value: Value) {
    let piece = term.0;
    if !(piece.reach() == 0 || environment.is_identity()) {
        return;
    }
    let environment = if piece.reach() == 0 { Environment::EMPTY } else { environment };
    let (kind, index) = (piece.kind(), piece.index() as usize);
    // Only a value read from a cell can be taken back.
    if piece.waits() && core.open.get() > 0 {
        let kept = core.terms.borrow().kept(kind, index);
        core.log.borrow_mut().push(Undone::Kept(term, kept));
    }
    writes(core);
    let values = &mut core.terms.borrow_mut().list[kind as usize].values;
    if values.len() <= index {
        values.resize(index + 1, None);
    }
    values[index] = Some((environment, value));
}

/// The parts of a term that evaluating it evaluates, in order.
struct PiecesOf<'p>(&'p mut Vec<Term>);

impl Parts<Term, Outline> for PiecesOf<'_> {
    fn piece(&mut self, piece: Term) -> Outline {
        self.0.push(piece);
        Outline
    }
    fn under(&mut self, _: Body) -> Outline {
        Outline
    }
    fn list(&mut self, _: Terms) -> u32 {
        0
    }
}

fn pieces_kind<C: Kind<Term>>(core: &Core, piece: Piece, parts: &mut Vec<Term>) {
    let construct: C = core.terms.borrow().read(piece);
    construct.map::<Outline>(&mut PiecesOf(parts));
}

/// A piece made of the values of its parts: those evaluated already, in
/// order, or where none were, those evaluated nesting (`nested`). Where
/// one is not, the piece is not made.
struct Evaluating<'c, 'v> {
    core: &'c Core,
    values: Option<std::slice::Iter<'v, Value>>,
    environment: Environment,
    missing: bool,
}

impl Parts<Term, Value> for Evaluating<'_, '_> {
    fn piece(&mut self, part: Term) -> Value {
        let found = match &mut self.values {
            Some(values) => values.next().copied(),
            None if self.missing => None,
            None => nested(self.core, part, self.environment),
        };
        found.unwrap_or_else(|| {
            self.missing = true;
            Value::free(0)
        })
    }
    fn under(&mut self, body: Body) -> Closure {
        let environment = if body.0.0.reach() <= 1 { Environment::EMPTY } else { self.environment };
        Closure { environment, body }
    }
    fn list(&mut self, terms: Terms) -> Values {
        let environment = if terms.reach().0 == 0 { Environment::EMPTY } else { self.environment };
        Values { environment, terms }
    }
}

fn build_kind<C: Kind<Term>>(core: &Core, piece: Piece, environment: Environment, values: Option<&[Value]>) -> Option<Value> {
    let construct: C = core.terms.borrow().read(piece);
    let mut evaluating = Evaluating { core, values: values.map(<[Value]>::iter), environment, missing: false };
    let made = construct.map::<Value>(&mut evaluating);
    (!evaluating.missing).then(|| Value::made(core, made))
}

/// The value with every cell filled since it was made read through, as
/// far as its head goes.
fn force(core: &Core, value: Value) -> Value {
    if !value.0.waits() {
        return value;
    }
    if value.0.kind() == WAITING {
        let cell = Cell(value.0.index());
        return match content(core, cell) {
            Some(content) => force(core, content),
            None => {
                core.read_empty(On::Cell(cell));
                value
            }
        };
    }
    (core.values.borrow().does(value.0.kind()).force)(core, value)
}

/// A use with its used part in place of the one it has.
struct Reusing(Value);

impl Parts<Value, Value> for Reusing {
    fn piece(&mut self, piece: Value) -> Value {
        piece
    }
    fn used(&mut self, _: Value) -> Value {
        self.0
    }
    fn under(&mut self, closure: Closure) -> Closure {
        closure
    }
    fn list(&mut self, list: Values) -> Values {
        list
    }
}

fn reuse_kind<C: Kind<Value>>(core: &Core, value: Value, used: Value) -> Value {
    let construct: C = core.values.borrow().read(value.0);
    Value::made(core, construct.map::<Value>(&mut Reusing(used)))
}

/// The part a value uses, where its kind names one.
fn used_value(core: &Core, value: Value) -> Option<Value> {
    match value.0.kind() {
        FREE | WAITING => None,
        kind => (core.values.borrow().does(kind).used)(core, value.0),
    }
}

/// A use with every cell filled since read through in the part it uses.
fn force_kind<C: Kind<Value>>(core: &Core, value: Value) -> Value {
    let Some(used) = used_kind::<C>(core, value.0) else { return value };
    let forced = force(core, used);
    if forced == used { value } else { reuse_kind::<C>(core, value, forced) }
}

fn used_term<C: Kind<Term>>(core: &Core, piece: Piece) -> Option<Term> {
    let construct: C = core.terms.borrow().read(piece);
    let mut reach = TermReach(0, false, None);
    construct.map::<Outline>(&mut reach);
    reach.2
}

fn term_parts<C: Kind<Term>>(core: &Core, piece: Piece, parts: &mut Vec<Term>) {
    let construct: C = core.terms.borrow().read(piece);
    construct.map::<Outline>(&mut PartsOf(parts));
}

/// The parts of a term, in the order its kind names them, the items of a
/// list each one. It writes nothing: a frozen store can be read so.
pub fn parts(term: Term) -> Vec<Term> {
    let core = core();
    let mut parts = Vec::new();
    if !matches!(term.0.kind(), VARIABLE | REFERENCE) {
        (core.terms.borrow().does(term.0.kind()).parts)(core, term.0, &mut parts);
    }
    parts
}

fn used_kind<C: Kind<Value>>(core: &Core, piece: Piece) -> Option<Value> {
    let construct: C = core.values.borrow().read(piece);
    let mut measure = ValueReach { reach: 0, used: None };
    construct.map::<Outline>(&mut measure);
    measure.used
}

/// The cell a value waits for, where it waits for one.
fn blocker(core: &Core, value: Value) -> Option<Cell> {
    let value = force(core, value);
    if !value.0.waits() {
        return None;
    }
    if value.0.kind() == WAITING {
        return Some(Cell(value.0.index()));
    }
    (core.values.borrow().does(value.0.kind()).used)(core, value.0).and_then(|used| blocker(core, used))
}

/// The term that comes to a value, where `depth` variables are open.
pub fn quote(value: Value, depth: u32) -> Term {
    quote_in(core(), value, depth)
}

fn quote_in(core: &Core, value: Value, depth: u32) -> Term {
    let value = force(core, value);
    match value.0.kind() {
        FREE => {
            let level = value.0.index();
            assert!(level < depth, "a value is read back where its variables are open");
            Term::variable(depth - level - 1)
        }
        WAITING => Term::reference(Cell(value.0.index())),
        kind => (core.values.borrow().does(kind).quote)(core, value.0, depth),
    }
}

struct Quoting<'c> {
    core: &'c Core,
    depth: u32,
}

impl Parts<Value, Term> for Quoting<'_> {
    fn piece(&mut self, piece: Value) -> Term {
        quote_in(self.core, piece, self.depth)
    }
    fn under(&mut self, closure: Closure) -> Body {
        Body(quote_in(self.core, closure.given(Value::free(self.depth)), self.depth + 1))
    }
    fn list(&mut self, list: Values) -> Terms {
        let variables: Vec<Value> = (0..list.len() as u32).map(|at| Value::free(self.depth + at)).collect();
        let items: Vec<Term> = (0..list.len()).map(|at| quote_in(self.core, list.given(at, &variables), self.depth + at as u32)).collect();
        Terms::of(&items)
    }
}

fn quote_kind<C: Kind<Value>>(core: &Core, piece: Piece, depth: u32) -> Term {
    let construct: C = core.values.borrow().read(piece);
    Term::made(core, construct.map::<Term>(&mut Quoting { core, depth }))
}

struct Listing<'l> {
    variable: Value,
    parts: &'l mut Vec<Value>,
}

impl Parts<Value, Outline> for Listing<'_> {
    fn piece(&mut self, piece: Value) -> Outline {
        self.parts.push(piece);
        Outline
    }
    fn under(&mut self, closure: Closure) -> Outline {
        self.parts.push(closure.given(self.variable));
        Outline
    }
    fn list(&mut self, list: Values) -> u32 {
        let level = self.variable.0.index();
        let variables: Vec<Value> = (0..list.len() as u32).map(|at| Value::free(level + at)).collect();
        self.parts.extend((0..list.len()).map(|at| list.given(at, &variables)));
        list.len() as u32
    }
}

fn parts_kind<C: Kind<Value>>(core: &Core, piece: Piece, variable: Value, parts: &mut Vec<Value>) {
    let construct: C = core.values.borrow().read(piece);
    construct.map::<Outline>(&mut Listing { variable, parts });
}

struct Blanking;

impl Parts<Value, Outline> for Blanking {
    fn piece(&mut self, _: Value) -> Outline {
        Outline
    }
    fn under(&mut self, _: Closure) -> Outline {
        Outline
    }
    fn list(&mut self, list: Values) -> u32 {
        list.len() as u32
    }
}

fn alike_kind<C: Kind<Value>>(core: &Core, left: Piece, right: Piece) -> bool {
    let kinds = core.values.borrow();
    let (left, right): (C, C) = (kinds.read(left), kinds.read(right));
    left.map::<Outline>(&mut Blanking) == right.map::<Outline>(&mut Blanking)
}

/// What can say how far it reaches among the open variables.
pub trait Reaches {
    fn reach(&self) -> u32;
}

impl Reaches for Value {
    fn reach(&self) -> u32 {
        self.0.reach()
    }
}

impl Reaches for Closure {
    fn reach(&self) -> u32 {
        self.environment.reach()
    }
}

/// A number of open variables.
impl Reaches for u32 {
    fn reach(&self) -> u32 {
        *self
    }
}

/// A variable that neither side mentions, to open what the two bind.
pub fn fresh(left: impl Reaches, right: impl Reaches) -> Got<Value> {
    let level = left.reach().max(right.reach()).max(core().cells.borrow().deepest);
    if level >= DEEPEST { Err(Stop::Bound(Limit::Variables)) } else { Ok(Value::free(level)) }
}

/// Whether a value mentions a cell.
pub fn mentions(value: Value, cell: Cell) -> bool {
    mentions_in(core(), value, cell)
}

fn mentions_in(core: &Core, value: Value, cell: Cell) -> bool {
    let value = force(core, value);
    match value.0.kind() {
        FREE => false,
        WAITING => value.0.index() == cell.0,
        kind => {
            let Ok(variable) = fresh(value, value) else { return true };
            let mut parts = core.borrowed();
            (core.values.borrow().does(kind).parts)(core, value.0, variable, &mut parts);
            let found = parts.iter().any(|&part| mentions_in(core, part, cell));
            core.returned(parts);
            found
        }
    }
}

/// A term written again with each cell it reads as `to` says, where it
/// says; `to` is told how many variables are open at the reference. A
/// part that reads no cell is not visited; a part drawn once is written
/// again once for each depth it stands at.
pub fn rewrite(term: Term, depth: u32, to: &dyn Fn(Cell, u32) -> Option<Term>) -> Term {
    Rewriting { core: core(), to, written: RefCell::default() }.term(term, depth)
}

struct Rewriting<'c> {
    core: &'c Core,
    to: &'c dyn Fn(Cell, u32) -> Option<Term>,
    written: RefCell<Map<(Term, u32), Term>>,
}

impl Rewriting<'_> {
    fn term(&self, term: Term, depth: u32) -> Term {
        if !term.0.waits() {
            return term;
        }
        match term.0.kind() {
            VARIABLE => term,
            REFERENCE => (self.to)(Cell(term.0.index()), depth).unwrap_or(term),
            kind => {
                if let Some(&written) = self.written.borrow().get(&(term, depth)) {
                    return written;
                }
                let written = (self.core.terms.borrow().does(kind).rewrite)(self, term.0, depth);
                self.written.borrow_mut().insert((term, depth), written);
                written
            }
        }
    }
}

struct RewritingAt<'r, 'c> {
    rewriting: &'r Rewriting<'c>,
    depth: u32,
}

impl Parts<Term, Term> for RewritingAt<'_, '_> {
    fn piece(&mut self, piece: Term) -> Term {
        self.rewriting.term(piece, self.depth)
    }
    fn under(&mut self, body: Body) -> Body {
        Body(self.rewriting.term(body.0, self.depth + 1))
    }
    fn list(&mut self, list: Terms) -> Terms {
        let items: Vec<Term> = list.items().iter().enumerate().map(|(at, &item)| self.rewriting.term(item, self.depth + at as u32)).collect();
        Terms::of(&items)
    }
}

fn rewrite_kind<C: Kind<Term>>(rewriting: &Rewriting, piece: Piece, depth: u32) -> Term {
    let construct: C = rewriting.core.terms.borrow().read(piece);
    Term::made(rewriting.core, construct.map::<Term>(&mut RewritingAt { rewriting, depth }))
}

/// Two values no rule compares: the same kind of piece with the same
/// data, whose parts `compare` finds the same. Where they differ and one
/// waits for a cell, the answer waits for it.
pub fn alike(left: Value, right: Value, mut compare: impl FnMut(Value, Value) -> Got<()>) -> Got<()> {
    let core = core();
    let (left, right) = (force(core, left), force(core, right));
    if left == right {
        return Ok(());
    }
    let kind = left.0.kind();
    let differ = |core: &Core| match blocker(core, left).or_else(|| blocker(core, right)) {
        Some(cell) => Stop::Waits(Blocked(On::Cell(cell))),
        None => refuse("the two are different"),
    };
    if kind != right.0.kind() || kind == FREE || kind == WAITING {
        return Err(differ(core));
    }
    let does = core.values.borrow().does(kind);
    if !(does.alike)(core, left.0, right.0) {
        return Err(differ(core));
    }
    let variable = fresh(left, right)?;
    let (mut lefts, mut rights) = (core.borrowed(), core.borrowed());
    (does.parts)(core, left.0, variable, &mut lefts);
    (does.parts)(core, right.0, variable, &mut rights);
    let mut answer = Ok(());
    for (&left, &right) in lefts.iter().zip(&rights) {
        answer = compare(left, right);
        if answer.is_err() {
            break;
        }
    }
    core.returned(lefts);
    core.returned(rights);
    answer
}

// -------------------------------------------------------------- the scopes

/// The open variables, each with what is known of it: kept once for each
/// list of entries opened in turn, so equal scopes are one handle. A scope
/// is never changed: opening a variable is a new scope one longer, and
/// giving a variable a definition is a new scope beside. The entries of
/// scopes opened in turn share one array, so opening a variable is O(1):
/// a loop that opens many nests nothing and copies nothing.
pub struct Scope<E: 'static>(*const ScopeNode<E>);

struct ScopeNode<E: 'static> {
    scopes: *const Scopes<E>,
    arena: u32,
    length: u32,
    /// Whether an entry says what its variable is: then the values of the
    /// variables are a list, built once.
    defined: bool,
    environment: Flag<Option<Environment>>,
    /// The scope it opened a variable beside, where it did.
    parent: *const ScopeNode<E>,
}

/// What is known of an open variable: its type; what it is, where a
/// definition says, which evaluation reads in its place; and what a branch
/// knows it is, which only its head reads, a step, so a value written of
/// it holds outside the branch too.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Binding {
    pub type_: Value,
    pub value: Option<Value>,
    pub known: Option<Value>,
}

impl<E> Clone for Scope<E> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<E> Copy for Scope<E> {}
impl<E> PartialEq for Scope<E> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}
impl<E> Eq for Scope<E> {}
impl<E> Hash for Scope<E> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        (self.0 as usize).hash(state)
    }
}

/// The scopes of one kind of entry: their arrays, each scope once.
struct Scopes<E: 'static> {
    nodes: Vec<Box<ScopeNode<E>>>,
    arenas: Vec<Vec<E>>,
    found: Map<(usize, E), *const ScopeNode<E>>,
}

impl<E: Copy + Eq + Hash + 'static> Scope<E> {
    /// No variable open.
    pub fn empty() -> Scope<E> {
        Scope(std::ptr::null())
    }

    fn node(&self) -> Option<&ScopeNode<E>> {
        // A scope node lives as long as the run that made it: it is kept in
        // the engine's store, which no run frees while it runs.
        unsafe { self.0.as_ref() }
    }

    /// How many variables are open.
    pub fn depth(self) -> u32 {
        self.node().map_or(0, |node| node.length)
    }

    /// What is known of each open variable, the outermost first. The slice
    /// is read at once: opening a variable may move it.
    pub fn entries(&self) -> &[E] {
        match self.node() {
            None => &[],
            Some(node) => {
                // The scopes outlive the run, as the node does.
                let scopes = unsafe { &*node.scopes };
                &scopes.arenas[node.arena as usize][..node.length as usize]
            }
        }
    }

    fn scopes() -> &'static mut Scopes<E> {
        let all = core().scopes.borrow_mut();
        let scopes: &mut Scopes<E> = all
            .entry(TypeId::of::<E>())
            .or_insert_with(|| Box::new(Scopes::<E> { nodes: Vec::new(), arenas: Vec::new(), found: Map::default() }))
            .downcast_mut()
            .expect("the scopes of one kind of entry");
        // Kept in the core, which outlives the run.
        unsafe { &mut *(scopes as *mut Scopes<E>) }
    }

    fn made(scopes: &mut Scopes<E>, arena: u32, length: u32, defined: bool, parent: *const ScopeNode<E>) -> Scope<E> {
        let node = Box::new(ScopeNode { scopes, arena, length, defined, environment: Flag::new(None), parent });
        let pointer: *const ScopeNode<E> = &*node;
        scopes.nodes.push(node);
        Scope(pointer)
    }

    /// The scope with one more variable, known so, and the variable.
    pub fn bind(self, entry: E) -> Got<(Scope<E>, Value)> {
        let depth = self.depth();
        if depth >= DEEPEST {
            return Err(Stop::Bound(Limit::Variables));
        }
        let variable = Value::free(depth);
        let scopes = Self::scopes();
        if let Some(&node) = scopes.found.get(&(self.0 as usize, entry)) {
            return Ok((Scope(node), variable));
        }
        writes(core());
        let arena = match self.node() {
            Some(node) if scopes.arenas[node.arena as usize].len() == node.length as usize => {
                scopes.arenas[node.arena as usize].push(entry);
                node.arena
            }
            _ => {
                scopes.arenas.push(self.entries().iter().copied().chain([entry]).collect());
                scopes.arenas.len() as u32 - 1
            }
        };
        let defined = self.node().is_some_and(|node| node.defined);
        let scope = Self::made(scopes, arena, depth + 1, defined, self.0);
        scopes.found.insert((self.0 as usize, entry), scope.0);
        Ok((scope, variable))
    }

    /// The same scope with the entry at a level, counted from the
    /// outermost, known otherwise.
    fn with(self, level: u32, entry: E, defined: bool) -> Scope<E> {
        let scopes = Self::scopes();
        let mut entries: Vec<E> = self.entries().to_vec();
        entries[level as usize] = entry;
        scopes.arenas.push(entries);
        Self::made(scopes, scopes.arenas.len() as u32 - 1, self.depth(), defined || self.node().is_some_and(|node| node.defined), std::ptr::null())
    }
}

impl Scope<Binding> {
    /// The value of each open variable: each its own free variable, or
    /// what an entry says it is.
    fn environment(self) -> Environment {
        let Some(node) = self.node() else { return Environment::EMPTY };
        if !node.defined {
            return Environment::identity(node.length);
        }
        if let Some(environment) = node.environment.get() {
            return environment;
        }
        // The values are built from those of the nearest scope this one
        // opened variables beside whose values are built, one variable at a
        // time: a sequence builds them in a loop.
        let core = core();
        let mut opened = Vec::new();
        let mut at = self;
        let mut environment = loop {
            let node = at.node().expect("a scope with variables");
            if let Some(environment) = node.environment.get() {
                break environment;
            }
            if !node.defined {
                break Environment::identity(node.length);
            }
            if node.parent.is_null() {
                let mut environment = Environment::EMPTY;
                for (level, entry) in at.entries().to_vec().into_iter().enumerate() {
                    environment = push(core, environment, entry.value.unwrap_or(Value::free(level as u32)));
                }
                node.environment.set(Some(environment));
                break environment;
            }
            opened.push(at);
            at = Scope(node.parent);
        };
        for scope in opened.into_iter().rev() {
            let node = scope.node().expect("a scope with variables");
            let entry = scope.entries()[node.length as usize - 1];
            environment = push(core, environment, entry.value.unwrap_or(Value::free(node.length - 1)));
            node.environment.set(Some(environment));
        }
        environment
    }
}

// ---------------------------------------------------------------- answers

/// Why a question has no answer.
#[derive(Clone, Debug)]
pub enum Stop {
    /// The law refuses.
    Wrong(Refusal),
    /// The answer waits for something nobody told yet.
    Waits(Blocked),
    /// No rule answers the question for this kind of piece.
    NoRule { question: &'static str, about: &'static str },
    /// A bound of the engine was reached: a refusal, never an answer.
    Bound(Limit),
}

/// What the law refuses: a reason of the feature's own, with its data, and
/// the place: the term whose question refused, the innermost, which the
/// engine sets.
#[derive(Clone)]
pub struct Refusal {
    pub reason: Rc<dyn Reason>,
    pub place: Option<Term>,
}

impl Refusal {
    /// The reason, where it is of this type.
    pub fn is<R: Reason>(&self) -> Option<&R> {
        <dyn Reason>::as_any(&*self.reason).downcast_ref()
    }
}

impl std::fmt::Debug for Refusal {
    fn fmt(&self, formatter: &mut std::fmt::Formatter) -> std::fmt::Result {
        std::fmt::Display::fmt(&self.reason, formatter)
    }
}

/// Why the law refuses: a type of a feature's own that says it
/// (`Display`), with what data it carries, or only what it says.
pub trait Reason: std::fmt::Display + Any {
    #[doc(hidden)]
    fn as_any(&self) -> &dyn Any;
}

impl<R: std::fmt::Display + Any> Reason for R {
    fn as_any(&self) -> &dyn Any {
        self
    }
}

/// That the law refuses, for this reason.
pub fn refuse(reason: impl Reason) -> Stop {
    Stop::Wrong(Refusal { reason: Rc::new(reason), place: None })
}

/// A bound of the engine.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Limit {
    /// As many questions open at once.
    Questions,
    /// As many variables open at once.
    Variables,
    /// As many steps of computing in one question asked from outside.
    Steps,
    /// As many bytes of the thread's stack.
    Stack,
}

/// How an engine runs: its bounds, which only refuse, and its shortcuts,
/// none of which changes an answer. The test nets run every program under
/// each and compare.
#[derive(Clone, Copy, Debug)]
pub struct Tuning {
    /// Whether an answer found is given again.
    pub remember: bool,
    /// Whether the checks woken by one tell are taken the latest first.
    pub latest_first: bool,
    /// As many steps of computing in one question asked from outside.
    pub steps: u64,
    /// As many bytes of stack the questions open may take.
    pub stack: usize,
}

impl Default for Tuning {
    fn default() -> Tuning {
        Tuning { remember: true, latest_first: false, steps: 1 << 22, stack: 192 << 20 }
    }
}

pub type Got<T> = Result<T, Stop>;

/// What an answer waits for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Blocked(On);

/// A cell, or a fact of a table of a context, by the hash of its question.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum On {
    Cell(Cell),
    Fact(u16, u64),
}

/// That no rule answers a question for the kind of its subject.
pub fn no_rule<Q: Question>(question: &Q) -> Stop {
    let core = core();
    Stop::NoRule { question: Q::NAME, about: question.subject().forced(core).name(core) }
}

// ---------------------------------------------------------- the questions

/// How the rules that name a subject's kinds answer a question. Neither
/// depends on the order the rules were listed in.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Law {
    /// The rule that names them most precisely; two that name the same
    /// do not compile.
    One,
    /// Every rule that names them, each answer joined to the others: the
    /// join says the same whatever their order.
    Every,
}

/// A question: a plain struct, and its answer. What flows down to the
/// parts of a piece is a field of it.
pub trait Question: Clone + Eq + Hash + 'static {
    type Answer: Clone + PartialEq + Send + Sync + 'static;
    /// What the question is about; a rule is chosen by its kind. A
    /// question about nothing (`()`) is answered only by being told.
    type Subject: Subject;
    /// Its name, one in the program: what two rules are told apart by, and
    /// what it is known by beyond one run.
    const NAME: &'static str;
    const LAW: Law = Law::One;
    /// Whether a rule hands back its piece with what asking about each
    /// part gave (`App::by_parts`), so that no part goes unanswered.
    const BY_PARTS: bool = false;
    fn subject(&self) -> Self::Subject;
    /// The answer where no rule names the subject's kind.
    fn otherwise<L: Language>(self, _: &mut Cx<L>) -> Got<Self::Answer> {
        Err(no_rule(&self))
    }
    /// What every answer passes, whichever rule gave it.
    fn answered<L: Language>(&self, _: &Self::Answer, _: &mut Cx<L>) -> Got<()> {
        Ok(())
    }
    /// One answer of two given to the question: told twice, given by two
    /// rules of the law `Every`, or found again around a cycle. Two that
    /// differ are refused.
    fn join(first: Self::Answer, second: Self::Answer) -> Got<Self::Answer> {
        if first == second { Ok(first) } else { Err(refuse("two answers given to one question differ")) }
    }
    /// What the question assumes of itself where answering it asks it
    /// again: the least answer, from which the answer is found again until
    /// joining what was found changes nothing. None refuses the cycle.
    fn assumed(&self) -> Option<Self::Answer> {
        None
    }
    /// The answer the engine gives itself, with no rule and no entry:
    /// what a run reads of itself where it is asked. Only the engine's
    /// own questions give one.
    #[doc(hidden)]
    fn answer_here<L: Language>(&self, _: &mut Cx<L>) -> Option<Got<Self::Answer>> {
        None
    }
}

/// What a question is asked about: one piece, two values compared, or
/// nothing.
pub trait Subject: Copy + 'static {
    /// Whether the question is answered only by being told.
    #[doc(hidden)]
    const TOLD: bool = false;
    /// The kind that chooses the rule: of the piece, or of the left of
    /// two.
    #[doc(hidden)]
    fn kind(self, core: &Core) -> TypeId;
    /// The subject with every cell filled since it was made read through.
    #[doc(hidden)]
    fn forced(self, core: &Core) -> Self;
    #[doc(hidden)]
    fn name(self, core: &Core) -> &'static str;
    /// The subject as a term, where it is one: the place of a refusal.
    #[doc(hidden)]
    fn term(self) -> Option<Term> {
        None
    }
    /// Where the answers about the subject are found: the kind and the
    /// index of its piece.
    #[doc(hidden)]
    fn place(self) -> Option<(u16, u32)> {
        None
    }
}

impl Subject for () {
    const TOLD: bool = true;
    fn kind(self, _: &Core) -> TypeId {
        TypeId::of::<()>()
    }
    fn forced(self, _: &Core) {}
    fn name(self, _: &Core) -> &'static str {
        "nothing"
    }
}

impl Subject for Term {
    #[inline(always)]
    fn kind(self, core: &Core) -> TypeId {
        core.terms.borrow().list[self.0.kind() as usize].of
    }
    #[inline(always)]
    fn forced(self, _: &Core) -> Term {
        self
    }
    fn name(self, core: &Core) -> &'static str {
        core.terms.borrow().list[self.0.kind() as usize].name
    }
    fn term(self) -> Option<Term> {
        Some(self)
    }
    #[inline(always)]
    fn place(self) -> Option<(u16, u32)> {
        Some((self.0.kind(), self.0.index()))
    }
}

impl Subject for Value {
    #[inline(always)]
    fn kind(self, core: &Core) -> TypeId {
        core.values.borrow().list[self.0.kind() as usize].of
    }
    #[inline(always)]
    fn forced(self, core: &Core) -> Value {
        force(core, self)
    }
    fn name(self, core: &Core) -> &'static str {
        core.values.borrow().list[self.0.kind() as usize].name
    }
    #[inline(always)]
    fn place(self) -> Option<(u16, u32)> {
        Some((self.0.kind(), self.0.index()))
    }
}

impl Subject for (Value, Value) {
    #[inline(always)]
    fn kind(self, core: &Core) -> TypeId {
        self.0.kind(core)
    }
    #[inline(always)]
    fn forced(self, core: &Core) -> (Value, Value) {
        (force(core, self.0), force(core, self.1))
    }
    fn name(self, core: &Core) -> &'static str {
        Subject::name(self.0, core)
    }
    #[inline(always)]
    fn place(self) -> Option<(u16, u32)> {
        self.0.place()
    }
}

/// What a rule names in place of its subject: a piece of one kind, the
/// handle for a piece of any kind, a term of one kind and the kind of the
/// part it uses, or two of these for two values. A rule that names more
/// is asked first.
pub trait Node<S: Subject>: Copy + 'static {
    /// How much it names: two kinds (3), one kind, or the left of two (2),
    /// the right of two (1), nothing (0).
    #[doc(hidden)]
    const PRECISION: u8;
    #[doc(hidden)]
    const NAMES: (&'static str, &'static str);
    /// Whether it names the subject, whose first kind is `kind`.
    #[doc(hidden)]
    fn names(core: &Core, subject: S, kind: TypeId) -> bool;
    /// Whether it may name a subject whose first kind is `kind`.
    #[doc(hidden)]
    fn may_name(kind: TypeId) -> bool;
    #[doc(hidden)]
    fn read(core: &Core, subject: S) -> Self;
}

#[inline(always)]
fn of_kind<H, P: Pattern<H>>(kind: TypeId) -> bool {
    P::kind().is_none_or(|named| named == kind)
}

impl<P: Pattern<Term>> Node<Term> for P {
    const PRECISION: u8 = if P::ANY { 0 } else { 2 };
    const NAMES: (&'static str, &'static str) = (P::NAME, "");
    #[inline(always)]
    fn names(_: &Core, _: Term, kind: TypeId) -> bool {
        of_kind::<Term, P>(kind)
    }
    fn may_name(kind: TypeId) -> bool {
        of_kind::<Term, P>(kind)
    }
    #[inline(always)]
    fn read(core: &Core, subject: Term) -> P {
        P::read(core, subject)
    }
}

/// A term of a kind, and the part it uses of a kind: chosen before a rule
/// that names the term's kind alone. Where the part is anything, it is
/// that rule.
impl<C: Kind<Term>, M: Pattern<Term>> Node<Term> for (C, M) {
    const PRECISION: u8 = if M::ANY { 2 } else { 3 };
    const NAMES: (&'static str, &'static str) = (C::NAME, if M::ANY { "" } else { M::NAME });
    #[inline(always)]
    fn names(core: &Core, subject: Term, kind: TypeId) -> bool {
        kind == TypeId::of::<C>() && used(core, subject).is_some_and(|used| of_kind::<Term, M>(used.kind(core)))
    }
    fn may_name(kind: TypeId) -> bool {
        kind == TypeId::of::<C>()
    }
    #[inline(always)]
    fn read(core: &Core, subject: Term) -> (C, M) {
        let used = used(core, subject).expect("the part a term uses");
        (core.terms.borrow().read(subject.0), M::read(core, used))
    }
}

impl<P: Pattern<Value>> Node<Value> for P {
    const PRECISION: u8 = if P::ANY { 0 } else { 2 };
    const NAMES: (&'static str, &'static str) = (P::NAME, "");
    #[inline(always)]
    fn names(_: &Core, _: Value, kind: TypeId) -> bool {
        of_kind::<Value, P>(kind)
    }
    fn may_name(kind: TypeId) -> bool {
        of_kind::<Value, P>(kind)
    }
    #[inline(always)]
    fn read(core: &Core, subject: Value) -> P {
        P::read(core, subject)
    }
}

/// A value of a kind, and the part it uses of a kind: chosen before a
/// rule that names the value's kind alone. Where the part is anything, it
/// is that rule.
impl<C: Kind<Value>, M: Pattern<Value>> Node<Value> for (C, M) {
    const PRECISION: u8 = if M::ANY { 2 } else { 3 };
    const NAMES: (&'static str, &'static str) = (C::NAME, if M::ANY { "" } else { M::NAME });
    #[inline(always)]
    fn names(core: &Core, subject: Value, kind: TypeId) -> bool {
        kind == TypeId::of::<C>() && used_value(core, subject).is_some_and(|used| of_kind::<Value, M>(used.kind(core)))
    }
    fn may_name(kind: TypeId) -> bool {
        kind == TypeId::of::<C>()
    }
    #[inline(always)]
    fn read(core: &Core, subject: Value) -> (C, M) {
        let used = used_value(core, subject).expect("the part a value uses");
        (core.values.borrow().read(subject.0), M::read(core, used))
    }
}

impl<A: Pattern<Value>, B: Pattern<Value>> Node<(Value, Value)> for (A, B) {
    const PRECISION: u8 = match (A::ANY, B::ANY) {
        (false, false) => 3,
        (false, true) => 2,
        (true, false) => 1,
        (true, true) => 0,
    };
    const NAMES: (&'static str, &'static str) = (A::NAME, B::NAME);
    #[inline(always)]
    fn names(core: &Core, subject: (Value, Value), kind: TypeId) -> bool {
        of_kind::<Value, A>(kind) && (B::ANY || of_kind::<Value, B>(subject.1.kind(core)))
    }
    fn may_name(kind: TypeId) -> bool {
        of_kind::<Value, A>(kind)
    }
    #[inline(always)]
    fn read(core: &Core, subject: (Value, Value)) -> (A, B) {
        (A::read(core, subject.0), B::read(core, subject.1))
    }
}

/// The part a term uses, where it has one.
fn used(core: &Core, term: Term) -> Option<Term> {
    match term.0.kind() {
        VARIABLE | REFERENCE => None,
        kind => (core.terms.borrow().does(kind).used)(core, term.0),
    }
}

/// The one step a value takes, where it takes one: calling a function,
/// choosing a branch, opening a definition or a rule the program states.
/// Before any rule, a variable a branch refined steps to what the branch
/// knows of it, and a use whose used part is not a weak head steps that
/// part; the rules see a use whose used part is a head. A rule may read
/// what it needs, be refused, wait, or decline. One rule says the step
/// for one pattern.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Unfold {
    pub of: Value,
}

impl Question for Unfold {
    type Answer = Option<Value>;
    type Subject = Value;
    const NAME: &'static str = "unfold";
    fn subject(&self) -> Value {
        self.of
    }
    fn answer_here<L: Language>(&self, cx: &mut Cx<L>) -> Option<Got<Option<Value>>> {
        Some(cx.unfold(self.of))
    }
    fn otherwise<L: Language>(self, _: &mut Cx<L>) -> Got<Option<Value>> {
        Ok(None)
    }
}

/// A cell, as a question: what fills it. Told once.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Filled {
    pub cell: Cell,
}

impl Question for Filled {
    type Answer = Value;
    type Subject = ();
    const NAME: &'static str = "filled";
    fn subject(&self) {}
    fn answer_here<L: Language>(&self, cx: &mut Cx<L>) -> Option<Got<Value>> {
        Some(cx.filled(self.cell))
    }
}

/// What the engine's own readings are about: the run where they are
/// asked. An answer to one is never kept: it is read where it is asked.
#[derive(Clone, Copy)]
pub struct Here;

impl Subject for Here {
    fn kind(self, _: &Core) -> TypeId {
        TypeId::of::<Here>()
    }
    fn forced(self, _: &Core) -> Here {
        self
    }
    fn name(self, _: &Core) -> &'static str {
        "here"
    }
}

/// How many variables are open.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Depth;

impl Question for Depth {
    type Answer = u32;
    type Subject = Here;
    const NAME: &'static str = "depth";
    fn subject(&self) -> Here {
        Here
    }
    fn answer_here<L: Language>(&self, cx: &mut Cx<L>) -> Option<Got<u32>> {
        Some(Ok(cx.read_depth()))
    }
}

/// The type of the open variable at a level, counted from the outermost.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct TypeAt {
    pub level: u32,
}

impl Question for TypeAt {
    type Answer = Option<Value>;
    type Subject = Here;
    const NAME: &'static str = "type at";
    fn subject(&self) -> Here {
        Here
    }
    fn answer_here<L: Language>(&self, cx: &mut Cx<L>) -> Option<Got<Option<Value>>> {
        Some(Ok(cx.type_at(self.level)))
    }
}

/// What a term comes to with the open variables as they are: what their
/// entries say they are, or themselves.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct ValueOf {
    pub term: Term,
}

impl Question for ValueOf {
    type Answer = Value;
    type Subject = Here;
    const NAME: &'static str = "value of";
    fn subject(&self) -> Here {
        Here
    }
    fn answer_here<L: Language>(&self, cx: &mut Cx<L>) -> Option<Got<Value>> {
        Some(Ok(cx.value_of(self.term)))
    }
}

/// The context of a type in force, where one is.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct InForce<C>(PhantomData<C>);

impl<C> InForce<C> {
    pub fn new() -> InForce<C> {
        InForce(PhantomData)
    }
}

impl<C: Copy + Eq + Hash + Send + Sync + 'static> Question for InForce<C> {
    type Answer = Option<C>;
    type Subject = Here;
    const NAME: &'static str = "in force";
    fn subject(&self) -> Here {
        Here
    }
    fn answer_here<L: Language>(&self, cx: &mut Cx<L>) -> Option<Got<Option<C>>> {
        Some(Ok(cx.in_force::<C>()))
    }
}

/// The facts of a question `F` told while a question was answered: by its
/// rule and by every answer the rule used.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct FactsTold<F, Q> {
    pub of: Q,
    facts: PhantomData<F>,
}

impl<F, Q> FactsTold<F, Q> {
    pub fn of(of: Q) -> FactsTold<F, Q> {
        FactsTold { of, facts: PhantomData }
    }
}

impl<F: Question + Send + Sync, Q: Question> Question for FactsTold<F, Q> {
    type Answer = Vec<(F, F::Answer)>;
    type Subject = Here;
    const NAME: &'static str = "facts told";
    fn subject(&self) -> Here {
        Here
    }
    fn answer_here<L: Language>(&self, cx: &mut Cx<L>) -> Option<Got<Vec<(F, F::Answer)>>> {
        Some(cx.told_of::<F, Q>(self.of.clone()))
    }
}

/// An empty cell, made where the variables open now are, which a branch
/// entered after is not to fill with what holds only there.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct NewCell;

impl Question for NewCell {
    type Answer = Cell;
    type Subject = Here;
    const NAME: &'static str = "new cell";
    fn subject(&self) -> Here {
        Here
    }
    fn answer_here<L: Language>(&self, cx: &mut Cx<L>) -> Option<Got<Cell>> {
        Some(Ok(cx.make_cell()))
    }
}

// ------------------------------------------------------------ the parts

/// A part of a piece, as a rule that answers part by part hands it back:
/// the part, and what was asked of it with its answer, or nothing where
/// the rule says it asks nothing of it. Only asking (`Cx::part`) and
/// `unasked` make one.
pub struct Asked<Q: Question> {
    part: Term,
    asked: Option<(Q, Q::Answer)>,
    entry: u32,
    /// The scope it was asked in, and the scope of the rule that asked it:
    /// what lies between is what the rule put.
    scope: Scope<Binding>,
    from: Scope<Binding>,
}

impl<Q: Question> Asked<Q> {
    /// A part the rule asks nothing of: one it evaluates, or a cell it
    /// reads.
    pub fn unasked(part: Term) -> Asked<Q> {
        Asked { part, asked: None, entry: NONE, scope: Scope::empty(), from: Scope::empty() }
    }
    /// What was asked of the part.
    pub fn question(&self) -> Got<Q> {
        self.asked.as_ref().map(|(question, _)| question.clone()).ok_or_else(|| refuse("nothing was asked of the part"))
    }
    pub fn answer(&self) -> Got<Q::Answer> {
        self.asked.as_ref().map(|(_, answer)| answer.clone()).ok_or_else(|| refuse("nothing was asked of the part"))
    }
}

impl<Q: Question + Copy> Clone for Asked<Q>
where
    Q::Answer: Copy,
{
    fn clone(&self) -> Self {
        *self
    }
}
impl<Q: Question + Copy> Copy for Asked<Q> where Q::Answer: Copy {}
impl<Q: Question> PartialEq for Asked<Q> {
    fn eq(&self, other: &Self) -> bool {
        self.part == other.part && self.entry == other.entry
    }
}
impl<Q: Question> Eq for Asked<Q> {}
impl<Q: Question> Hash for Asked<Q> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        (self.part, self.entry).hash(state)
    }
}

impl<Q: Question + Copy> Phase for Asked<Q>
where
    Q::Answer: Copy,
{
    type Under = Asked<Q>;
    type List = Asks<Q>;
}

/// A list of parts handed back, kept for the run.
pub struct Asks<Q: Question> {
    index: u32,
    length: u32,
    of: PhantomData<fn() -> Q>,
}

impl<Q: Question> Clone for Asks<Q> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<Q: Question> Copy for Asks<Q> {}
impl<Q: Question> PartialEq for Asks<Q> {
    fn eq(&self, other: &Self) -> bool {
        (self.index, self.length) == (other.index, other.length)
    }
}
impl<Q: Question> Eq for Asks<Q> {}
impl<Q: Question> Hash for Asks<Q> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        (self.index, self.length).hash(state)
    }
}

impl<Q: Question + Copy> Asks<Q>
where
    Q::Answer: Copy,
{
    fn kept() -> &'static mut Vec<Asked<Q>> {
        let all = core().asks.borrow_mut();
        let kept: &mut Vec<Asked<Q>> =
            all.entry(TypeId::of::<Q>()).or_insert_with(|| Box::new(Vec::<Asked<Q>>::new())).downcast_mut().expect("the parts of one question");
        // Kept in the core, which outlives the run.
        unsafe { &mut *(kept as *mut Vec<Asked<Q>>) }
    }
    /// The list of these parts.
    pub fn of(items: Vec<Asked<Q>>) -> Asks<Q> {
        writes(core());
        let kept = Self::kept();
        let index = kept.len() as u32;
        let length = items.len() as u32;
        kept.extend(items);
        Asks { index, length, of: PhantomData }
    }
    /// The parts, read at once.
    pub fn items(self) -> &'static [Asked<Q>] {
        &Self::kept()[self.index as usize..(self.index + self.length) as usize]
    }
}

/// What a rule handed back of a part: the entry asked of it, or `NONE`,
/// and the scope it was asked in.
#[doc(hidden)]
pub type Handing = (u32, Scope<Binding>, Scope<Binding>);

/// What a rule that answers part by part names: its piece, which it hands
/// back with each part asked (`Handed`).
pub trait Pieced<Q: Question>: Node<Term> {
    type Handed: Copy;
    /// Whether each part handed back stands where the piece has it; the
    /// entries of what was asked of each, in order, are pushed.
    #[doc(hidden)]
    fn stands(self, handed: &Self::Handed, entries: &mut Vec<Handing>, terms: &mut Vec<Term>) -> bool;
    /// The piece with each part as the record says it was asked: none
    /// where the record has another number of parts.
    #[doc(hidden)]
    fn rebuild(self, entries: &[Handing], asked: &dyn Fn(u32) -> (Q, Q::Answer)) -> Option<Self::Handed>;
}

/// The terms of the parts of a piece, in the order its kind names them.
struct PartsOf<'p>(&'p mut Vec<Term>);

impl Parts<Term, Outline> for PartsOf<'_> {
    fn piece(&mut self, piece: Term) -> Outline {
        self.0.push(piece);
        Outline
    }
    fn under(&mut self, body: Body) -> Outline {
        self.0.push(body.0);
        Outline
    }
    fn list(&mut self, list: Terms) -> u32 {
        self.0.extend_from_slice(list.items());
        list.items().len() as u32
    }
}

/// Each part handed back, against the terms of the piece.
struct Standing<'s, Q: Question> {
    terms: std::slice::Iter<'s, Term>,
    entries: &'s mut Vec<Handing>,
    stands: bool,
    of: PhantomData<Q>,
}

impl<Q: Question + Copy> Parts<Asked<Q>, Outline> for Standing<'_, Q>
where
    Q::Answer: Copy,
{
    fn piece(&mut self, asked: Asked<Q>) -> Outline {
        self.stands &= self.terms.next() == Some(&asked.part);
        self.entries.push((asked.entry, asked.scope, asked.from));
        Outline
    }
    fn under(&mut self, asked: Asked<Q>) -> Outline {
        self.piece(asked)
    }
    fn list(&mut self, list: Asks<Q>) -> u32 {
        for &asked in list.items() {
            self.piece(asked);
        }
        list.items().len() as u32
    }
}

/// Each part of a piece, as the record says it was asked.
struct Rebuilding<'r, Q: Question> {
    entries: std::slice::Iter<'r, Handing>,
    asked: &'r dyn Fn(u32) -> (Q, Q::Answer),
    whole: bool,
}

impl<Q: Question + Copy> Parts<Term, Asked<Q>> for Rebuilding<'_, Q>
where
    Q::Answer: Copy,
{
    fn piece(&mut self, part: Term) -> Asked<Q> {
        match self.entries.next() {
            Some(&(NONE, _, _)) => Asked::unasked(part),
            Some(&(entry, scope, from)) => Asked { part, asked: Some((self.asked)(entry)), entry, scope, from },
            None => {
                self.whole = false;
                Asked::unasked(part)
            }
        }
    }
    fn under(&mut self, body: Body) -> Asked<Q> {
        self.piece(body.0)
    }
    fn list(&mut self, list: Terms) -> Asks<Q> {
        let items: Vec<Asked<Q>> = list.items().iter().map(|&item| self.piece(item)).collect();
        Asks::of(items)
    }
}

impl<Q: Question + Copy, C: Kind<Term>> Pieced<Q> for C
where
    Q::Answer: Copy,
{
    type Handed = C::In<Asked<Q>>;
    fn stands(self, handed: &Self::Handed, entries: &mut Vec<Handing>, terms: &mut Vec<Term>) -> bool {
        terms.clear();
        self.map::<Outline>(&mut PartsOf(terms));
        let mut standing = Standing { terms: terms.iter(), entries, stands: true, of: PhantomData };
        handed.map::<Outline>(&mut standing);
        standing.stands && standing.terms.next().is_none()
    }
    fn rebuild(self, entries: &[Handing], asked: &dyn Fn(u32) -> (Q, Q::Answer)) -> Option<Self::Handed> {
        let mut rebuilding = Rebuilding { entries: entries.iter(), asked, whole: true };
        let handed = self.map::<Asked<Q>>(&mut rebuilding);
        (rebuilding.whole && rebuilding.entries.next().is_none()).then_some(handed)
    }
}

impl<Q: Question + Copy, C: Kind<Term>, M: Pattern<Term>> Pieced<Q> for (C, M)
where
    Q::Answer: Copy,
{
    type Handed = C::In<Asked<Q>>;
    fn stands(self, handed: &Self::Handed, entries: &mut Vec<Handing>, terms: &mut Vec<Term>) -> bool {
        self.0.stands(handed, entries, terms)
    }
    fn rebuild(self, entries: &[Handing], asked: &dyn Fn(u32) -> (Q, Q::Answer)) -> Option<Self::Handed> {
        self.0.rebuild(entries, asked)
    }
}

impl<Q: Question> Pieced<Q> for Variable {
    type Handed = Variable;
    fn stands(self, _: &Variable, _: &mut Vec<Handing>, _: &mut Vec<Term>) -> bool {
        true
    }
    fn rebuild(self, entries: &[Handing], _: &dyn Fn(u32) -> (Q, Q::Answer)) -> Option<Variable> {
        entries.is_empty().then_some(self)
    }
}

// --------------------------------------------------------------- the rules

/// The rules a language lists, as a constant: what refuses two that
/// answer one question for the same kinds when the program is compiled.
#[doc(hidden)]
pub enum Listed {
    Nothing,
    Rule { question: &'static str, every: bool, names: (&'static str, &'static str), rest: &'static Listed },
    Both(&'static Listed, &'static Listed),
}

const fn same(left: &str, right: &str) -> bool {
    let (left, right) = (left.as_bytes(), right.as_bytes());
    if left.len() != right.len() {
        return false;
    }
    let mut at = 0;
    while at < left.len() {
        if left[at] != right[at] {
            return false;
        }
        at += 1;
    }
    true
}

/// Whether the list holds a rule of the law `One` for this question and
/// these kinds.
const fn lists(list: &Listed, question: &str, names: (&str, &str)) -> bool {
    match list {
        Listed::Nothing => false,
        Listed::Rule { question: other, every, names: named, rest } => {
            (!*every && same(other, question) && same(named.0, names.0) && same(named.1, names.1)) || lists(rest, question, names)
        }
        Listed::Both(left, right) => lists(left, question, names) || lists(right, question, names),
    }
}

/// Whether a rule of the right list answers what one of the left does.
const fn overlaps(left: &Listed, right: &Listed) -> bool {
    match right {
        Listed::Nothing => false,
        Listed::Rule { question, every, names, rest } => (!*every && lists(left, question, *names)) || overlaps(left, rest),
        Listed::Both(first, second) => overlaps(left, first) || overlaps(left, second),
    }
}

/// The functions a language was given, as a list in its type: each rule
/// a plain function, an item of its own type that takes no room. A rule of
/// another question is a comparison of two constants, gone when compiled.
pub trait Rules<L: Language>: Copy + 'static {
    #[doc(hidden)]
    const LISTED: &'static Listed;
    /// Evaluated where the language is used: it does not compile where two
    /// rules answer one question of the law `One` for the same kinds.
    #[doc(hidden)]
    const SOUND: ();
    /// The answer of the first rule of this precision that names the
    /// subject, where one does.
    #[doc(hidden)]
    fn answer<Q: Question>(self, precision: u8, question: &Q, subject: Q::Subject, kind: TypeId, cx: &mut Cx<L>) -> Option<Got<Q::Answer>>;
    /// Every rule that names the subject, each answer joined into
    /// `joined`.
    #[doc(hidden)]
    fn every<Q: Question>(
        self,
        question: &Q,
        subject: Q::Subject,
        kind: TypeId,
        cx: &mut Cx<L>,
        joined: &mut Option<Q::Answer>,
    ) -> Got<()>;
    /// Whether a rule of the question may name a subject of this kind.
    #[doc(hidden)]
    fn may_name<Q: Question>(self, kind: TypeId) -> bool;
}

/// No rule.
#[doc(hidden)]
#[derive(Clone, Copy)]
pub struct Nothing;

impl<L: Language> Rules<L> for Nothing {
    const LISTED: &'static Listed = &Listed::Nothing;
    const SOUND: () = ();
    #[inline(always)]
    fn answer<Q: Question>(self, _: u8, _: &Q, _: Q::Subject, _: TypeId, _: &mut Cx<L>) -> Option<Got<Q::Answer>> {
        None
    }
    #[inline(always)]
    fn every<Q: Question>(self, _: &Q, _: Q::Subject, _: TypeId, _: &mut Cx<L>, _: &mut Option<Q::Answer>) -> Got<()> {
        Ok(())
    }
    fn may_name<Q: Question>(self, _: TypeId) -> bool {
        false
    }
}

/// How a rule hands back what it found: its answer whole, or its piece
/// with each part asked and its answer.
#[doc(hidden)]
pub trait Hands<L: Language, Q: Question, N: Node<Q::Subject>, F>: Copy + 'static {
    fn run(function: F, question: Q, subject: Q::Subject, cx: &mut Cx<L>) -> Got<Q::Answer>;
}

/// A rule that answers whole.
#[doc(hidden)]
#[derive(Clone, Copy)]
pub struct Whole;

/// A rule that hands back its piece, each part asked.
#[doc(hidden)]
#[derive(Clone, Copy)]
pub struct ByParts;

impl<L: Language, Q: Question, N: Node<Q::Subject>, F: Fn(Q, N, &mut Cx<L>) -> Got<Q::Answer>> Hands<L, Q, N, F> for Whole {
    #[inline(always)]
    fn run(function: F, question: Q, subject: Q::Subject, cx: &mut Cx<L>) -> Got<Q::Answer> {
        function(question, N::read(core(), subject), cx)
    }
}

impl<L: Language, Q: Question<Subject = Term>, N: Pieced<Q>, F: Fn(Q, N, &mut Cx<L>) -> Got<(N::Handed, Q::Answer)>> Hands<L, Q, N, F>
    for ByParts
{
    #[inline(always)]
    fn run(function: F, question: Q, subject: Term, cx: &mut Cx<L>) -> Got<Q::Answer> {
        let piece = N::read(core(), subject);
        let (handed, answer) = function(question, piece, cx)?;
        if !piece.stands(&handed, &mut cx.handed, &mut cx.standing) {
            return Err(refuse("a rule handed back a part where its piece has another"));
        }
        Ok(answer)
    }
}

/// A rule that answers a question `Q` for the pieces `N` names, handing
/// back what it found as `H` says.
#[doc(hidden)]
pub struct Answer<Q, N, F, H, Rest> {
    function: F,
    rest: Rest,
    of: PhantomData<fn(Q, N, H)>,
}

impl<Q, N, F: Copy, H, Rest: Copy> Clone for Answer<Q, N, F, H, Rest> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<Q, N, F: Copy, H, Rest: Copy> Copy for Answer<Q, N, F, H, Rest> {}

impl<Q: Question, N: Node<Q::Subject>, F: Copy + 'static, H, Rest: Copy + 'static> Answer<Q, N, F, H, Rest> {
    /// This rule's answer to the question asked, which the caller found
    /// to be `Q`.
    #[inline(always)]
    fn run<L: Language, A: Question>(self, question: &A, subject: A::Subject, cx: &mut Cx<L>) -> Got<A::Answer>
    where
        H: Hands<L, Q, N, F>,
    {
        // The caller found the two questions one type: their type ids are
        // equal, and so are their subjects and answers.
        let question: &Q = unsafe { &*(question as *const A as *const Q) };
        let subject: Q::Subject = unsafe { std::mem::transmute_copy(&subject) };
        let answer = std::mem::ManuallyDrop::new(H::run(self.function, question.clone(), subject, cx));
        unsafe { std::mem::transmute_copy(&*answer) }
    }
}

impl<L: Language, Q: Question, N: Node<Q::Subject>, F: Copy + 'static, H: Hands<L, Q, N, F>, Rest: Rules<L>> Rules<L>
    for Answer<Q, N, F, H, Rest>
{
    const LISTED: &'static Listed =
        &Listed::Rule { question: Q::NAME, every: matches!(Q::LAW, Law::Every), names: N::NAMES, rest: Rest::LISTED };
    const SOUND: () = {
        let () = Rest::SOUND;
        assert!(
            matches!(Q::LAW, Law::Every) || !lists(Rest::LISTED, Q::NAME, N::NAMES),
            "two rules answer one question for the same kinds of piece"
        );
    };
    #[inline(always)]
    fn answer<A: Question>(self, precision: u8, question: &A, subject: A::Subject, kind: TypeId, cx: &mut Cx<L>) -> Option<Got<A::Answer>> {
        if TypeId::of::<A>() == TypeId::of::<Q>() && N::PRECISION == precision {
            // One type, as above.
            let named: Q::Subject = unsafe { std::mem::transmute_copy(&subject) };
            if N::names(core(), named, kind) {
                return Some(self.run(question, subject, cx));
            }
        }
        self.rest.answer(precision, question, subject, kind, cx)
    }
    #[inline(always)]
    fn every<A: Question>(
        self,
        question: &A,
        subject: A::Subject,
        kind: TypeId,
        cx: &mut Cx<L>,
        joined: &mut Option<A::Answer>,
    ) -> Got<()> {
        self.rest.every(question, subject, kind, cx, joined)?;
        if TypeId::of::<A>() == TypeId::of::<Q>() {
            // One type, as above.
            let named: Q::Subject = unsafe { std::mem::transmute_copy(&subject) };
            if N::names(core(), named, kind) {
                let answer = self.run(question, subject, cx)?;
                *joined = Some(match joined.take() {
                    None => answer,
                    Some(before) => A::join(before, answer)?,
                });
            }
        }
        Ok(())
    }
    fn may_name<A: Question>(self, kind: TypeId) -> bool {
        (TypeId::of::<A>() == TypeId::of::<Q>() && N::may_name(kind)) || self.rest.may_name::<A>(kind)
    }
}

/// The rules of two plugins.
#[doc(hidden)]
#[derive(Clone, Copy)]
pub struct Both<A, B>(A, B);

impl<L: Language, A: Rules<L>, B: Rules<L>> Rules<L> for Both<A, B> {
    const LISTED: &'static Listed = &Listed::Both(A::LISTED, B::LISTED);
    const SOUND: () = {
        let ((), ()) = (A::SOUND, B::SOUND);
        assert!(!overlaps(A::LISTED, B::LISTED), "two rules answer one question for the same kinds of piece");
    };
    #[inline(always)]
    fn answer<Q: Question>(self, precision: u8, question: &Q, subject: Q::Subject, kind: TypeId, cx: &mut Cx<L>) -> Option<Got<Q::Answer>> {
        match self.0.answer(precision, question, subject, kind, cx) {
            None => self.1.answer(precision, question, subject, kind, cx),
            answer => answer,
        }
    }
    #[inline(always)]
    fn every<Q: Question>(
        self,
        question: &Q,
        subject: Q::Subject,
        kind: TypeId,
        cx: &mut Cx<L>,
        joined: &mut Option<Q::Answer>,
    ) -> Got<()> {
        self.0.every(question, subject, kind, cx, joined)?;
        self.1.every(question, subject, kind, cx, joined)
    }
    fn may_name<Q: Question>(self, kind: TypeId) -> bool {
        self.0.may_name::<Q>(kind) || self.1.may_name::<Q>(kind)
    }
}

// ------------------------------------------------------------ the language

/// A language: a type the listing names, whose `build` gives it its
/// features, as a Bevy app is given plugins.
pub trait Language: Sized + 'static {
    fn build() -> impl Rules<Self>;
}

/// The rules of a language, refused when the program is compiled where
/// two answer one question for the same kinds.
#[inline(always)]
fn rules<L: Language>() -> impl Rules<L> {
    fn sound<L: Language, R: Rules<L>>(rules: R) -> R {
        const { R::SOUND };
        rules
    }
    sound(L::build())
}

/// A language being put together: what it was given so far.
pub struct App<L, R> {
    rules: R,
    language: PhantomData<fn(L)>,
}

impl<L: Language> App<L, Nothing> {
    pub fn new() -> Self {
        App { rules: Nothing, language: PhantomData }
    }
}

impl<L: Language, R: Rules<L>> App<L, R> {
    /// Gives the language a feature: a plain function that gives rules to
    /// a list of its own, kept beside what the language had.
    pub fn add_plugin<S: Rules<L>>(self, plugin: impl FnOnce(App<L, Nothing>) -> App<L, S>) -> App<L, Both<R, S>> {
        App { rules: Both(self.rules, plugin(App::new()).rules), language: PhantomData }
    }
    /// Gives the language a rule: a plain function of a question and the
    /// pieces its second parameter names, that answers whole.
    pub fn answer<Q: Question, N: Node<Q::Subject>, F>(self, function: F) -> App<L, Answer<Q, N, F, Whole, R>>
    where
        F: Fn(Q, N, &mut Cx<L>) -> Got<Q::Answer> + Copy + 'static,
    {
        const { assert!(!Q::BY_PARTS, "a rule of this question hands back its piece: give it with `by_parts`") };
        App { rules: Answer { function, rest: self.rules, of: PhantomData }, language: PhantomData }
    }
    /// Gives the language a rule that hands back its piece with what asking
    /// about each part gave, and its answer: a part it forgot does not
    /// compile.
    pub fn by_parts<Q: Question<Subject = Term>, N: Pieced<Q>, F>(self, function: F) -> App<L, Answer<Q, N, F, ByParts, R>>
    where
        F: Fn(Q, N, &mut Cx<L>) -> Got<(N::Handed, Q::Answer)> + Copy + 'static,
    {
        const { assert!(Q::BY_PARTS && matches!(Q::LAW, Law::One), "a rule hands back its piece only for a question that says so") };
        App { rules: Answer { function, rest: self.rules, of: PhantomData }, language: PhantomData }
    }
}

impl<L, R: Copy> Clone for App<L, R> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<L, R: Copy> Copy for App<L, R> {}

impl<L: Language, R: Rules<L>> Rules<L> for App<L, R> {
    const LISTED: &'static Listed = R::LISTED;
    const SOUND: () = R::SOUND;
    #[inline(always)]
    fn answer<Q: Question>(self, precision: u8, question: &Q, subject: Q::Subject, kind: TypeId, cx: &mut Cx<L>) -> Option<Got<Q::Answer>> {
        self.rules.answer(precision, question, subject, kind, cx)
    }
    #[inline(always)]
    fn every<Q: Question>(
        self,
        question: &Q,
        subject: Q::Subject,
        kind: TypeId,
        cx: &mut Cx<L>,
        joined: &mut Option<Q::Answer>,
    ) -> Got<()> {
        self.rules.every(question, subject, kind, cx, joined)
    }
    fn may_name<Q: Question>(self, kind: TypeId) -> bool {
        self.rules.may_name::<Q>(kind)
    }
}

// ---------------------------------------------------------------- the store

/// The record of an answer: where it was found, what it read of the
/// scope, what it found empty, what it asked and what it told.
#[derive(Clone)]
struct Record {
    scope: Scope<Binding>,
    /// Whether it read how many variables are open.
    depth: bool,
    /// The variables whose types it read, by level, below 64.
    mask: u64,
    /// Whether it read the type of a variable at a level of 64 or more.
    wide: bool,
    /// Whether it made a cell, or woke a check: it is new each time.
    fresh: bool,
    /// What it found empty, in the context's list.
    empties: (u32, u32),
    /// The context that flows down it read, the type and the value, and
    /// the facts that may improve it read, in the context's list.
    contexts: (u32, u32),
    /// What its rule handed back of each part of its piece, in order: the
    /// entry asked of it, or `NONE`, in the context's list.
    parts: (u32, u32),
    /// What it told, and what the answers it used told.
    told: Option<Rc<Told>>,
}

impl Record {
    fn none() -> Record {
        Record {
            scope: Scope::empty(),
            depth: false,
            mask: 0,
            wide: false,
            fresh: false,
            empties: (0, 0),
            contexts: (0, 0),
            parts: (0, 0),
            told: None,
        }
    }
}

/// What an answer told: its own facts, by table and entry, and what the
/// answers it used told, each kept once and shared.
struct Told {
    own: Vec<(u16, u32)>,
    parts: Vec<Rc<Told>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum How {
    /// Being answered: asked again, it would ask itself.
    Answering,
    /// Being answered, and asked again around a cycle, which was given
    /// what it assumes of itself.
    Leaned,
    Answered,
    Told,
}

const NONE: u32 = u32::MAX;

/// What marks a read of a fact that may improve, among the reads of
/// context: the table, and the entry read.
const IMPROVING: u16 = 1 << 15;

/// The table of a frame that answers no question: an attempt's.
const ATTEMPT: u16 = u16::MAX;

struct Entry<Q: Question> {
    question: Q,
    answer: Option<Q::Answer>,
    how: How,
    record: Record,
    /// The entry before this one at its place, or of its fact, or `NONE`.
    previous: u32,
}

/// The answers of one question.
struct Answers<Q: Question> {
    /// The latest entry at each place of a subject, by kind and index.
    places: Vec<Vec<u32>>,
    /// The latest entry of each fact.
    facts: Map<Q, u32>,
    entries: Vec<Entry<Q>>,
    /// How many facts are told of each hash of a question.
    hashes: Map<u64, u32>,
}

impl<Q: Question> Answers<Q> {
    /// The latest entry at the question's place, or of the fact.
    #[inline]
    fn head(&self, question: &Q) -> u32 {
        match question.subject().place() {
            Some((kind, index)) => self.places.get(kind as usize).and_then(|places| places.get(index as usize)).copied().unwrap_or(NONE),
            None => self.facts.get(question).copied().unwrap_or(NONE),
        }
    }

    #[inline]
    fn set_head(&mut self, question: &Q, id: u32) {
        match question.subject().place() {
            Some((kind, index)) => {
                if self.places.len() <= kind as usize {
                    self.places.resize_with(kind as usize + 1, Vec::new);
                }
                let places = &mut self.places[kind as usize];
                if places.len() <= index as usize {
                    places.resize(index as usize + 1, NONE);
                }
                places[index as usize] = id;
            }
            None if id == NONE => {
                self.facts.remove(question);
            }
            None => {
                self.facts.insert(question.clone(), id);
            }
        }
    }

    /// The latest entry of the question.
    fn latest(&self, question: &Q) -> Option<u32> {
        let mut id = self.head(question);
        while id != NONE {
            let entry = &self.entries[id as usize];
            if entry.question == *question {
                return Some(id);
            }
            id = entry.previous;
        }
        None
    }
}

/// What the engine does with the answers of a question, whatever it is.
trait Table {
    /// Takes back the last entry.
    fn undo(&mut self);
    /// Whether a fact is told of a question of this hash.
    fn holds(&self, hash: u64) -> bool;
    /// Whether an entry is still the latest of its question.
    fn current(&self, id: u32) -> bool;
    /// The hash of an entry's question.
    fn hash_of(&self, id: u32) -> u64;
    fn any(&mut self) -> &mut dyn Any;
    fn seen(&self) -> &dyn Any;
    /// How many entries, and the bytes they and their index take.
    fn measure(&self) -> (usize, usize);
}

impl<Q: Question> Table for Answers<Q> {
    fn undo(&mut self) {
        let entry = self.entries.pop().expect("an entry to take back");
        if entry.how == How::Told {
            let hash = hashed(&entry.question);
            let count = self.hashes.get_mut(&hash).expect("a fact told");
            *count -= 1;
            if *count == 0 {
                self.hashes.remove(&hash);
            }
        }
        self.set_head(&entry.question, entry.previous);
    }
    fn holds(&self, hash: u64) -> bool {
        self.hashes.contains_key(&hash)
    }
    fn current(&self, id: u32) -> bool {
        self.latest(&self.entries[id as usize].question) == Some(id)
    }
    fn hash_of(&self, id: u32) -> u64 {
        hashed(&self.entries[id as usize].question)
    }
    fn any(&mut self) -> &mut dyn Any {
        self
    }
    fn seen(&self) -> &dyn Any {
        self
    }
    fn measure(&self) -> (usize, usize) {
        let entries = self.entries.len() * std::mem::size_of::<Entry<Q>>();
        let index = self.facts.len() * (std::mem::size_of::<(Q, u32)>() + 1) + self.places.iter().map(Vec::len).sum::<usize>() * 4;
        (self.entries.len(), entries + index)
    }
}

/// What a context takes back when a question has no answer.
enum Done<L: Language> {
    Entry(u16),
    Parked,
    Woke(usize, Pending<L>),
}

/// An answer told of a question a rule answers, whose check waits.
struct Pending<L: Language> {
    on: On,
    scope: Scope<Binding>,
    /// The value of each context in force where it was told.
    contexts: Rc<[u32]>,
    check: Rc<dyn Fn(&mut Cx<L>) -> Got<()>>,
}

impl<L: Language> Clone for Pending<L> {
    fn clone(&self) -> Self {
        Pending { on: self.on, scope: self.scope, contexts: self.contexts.clone(), check: self.check.clone() }
    }
}

/// A question being answered, or a closure being tried: what it read so
/// far, and where what it asked, told and did begins in the context's
/// lists.
#[derive(Clone, Copy)]
struct Frame {
    /// The entry it answers, by table and number, or none.
    answers: (u16, u32),
    /// The scope it was opened in.
    scope: Scope<Binding>,
    depth: u32,
    reads_depth: bool,
    mask: u64,
    wide: bool,
    made: u64,
    woke: bool,
    /// Whether it read an answer a cycle had not settled yet.
    provisional: bool,
    told: u32,
    parts: u32,
    handed: u32,
    done: u32,
    log: u32,
    empties: u32,
    pending: u32,
    contexts: u32,
    records: (u32, u32, u32),
}

/// The scope a rule puts things in force in, inside `Cx::scope`.
pub struct Scoped<'c, L: Language> {
    cx: &'c mut Cx<L>,
    /// Each context put: its slot, what was in force around, and where its
    /// reads begin.
    contexts: Vec<(u16, u32, usize)>,
}

impl<L: Language> Scoped<'_, L> {
    /// Puts something in force to the end of the scope, and gives what
    /// putting it gives.
    pub fn put<P: Put>(&mut self, entry: P) -> Got<P::Gives> {
        entry.put(self)
    }
}

/// What a rule may put in force for the extent of a scope.
pub trait Put {
    /// What putting it gives: the variable a binding opens, or nothing.
    type Gives;
    #[doc(hidden)]
    fn put<L: Language>(self, scoped: &mut Scoped<L>) -> Got<Self::Gives>;
}

/// One more variable, of this type: it gives the variable.
pub struct Bind {
    pub type_: Value,
}

impl Put for Bind {
    type Gives = Value;
    fn put<L: Language>(self, scoped: &mut Scoped<L>) -> Got<Value> {
        let cx = &mut *scoped.cx;
        cx.reads_depth();
        let (scope, variable) = cx.scope.bind(Binding { type_: self.type_, value: None, known: None })?;
        cx.scope = scope;
        Ok(variable)
    }
}

/// One more variable, of this type, that is this value: every question
/// beneath reads it as the value.
pub struct Define {
    pub type_: Value,
    pub value: Value,
}

impl Put for Define {
    type Gives = ();
    fn put<L: Language>(self, scoped: &mut Scoped<L>) -> Got<()> {
        let cx = &mut *scoped.cx;
        cx.reads_depth();
        let (scope, _) = cx.scope.bind(Binding { type_: self.type_, value: Some(self.value), known: None })?;
        cx.scope = scope;
        Ok(())
    }
}

/// An open variable, at a level counted from the outermost, known as this
/// value: what a branch knows of what it took apart. What reads it beneath
/// is not given again outside.
pub struct Refine {
    pub level: u32,
    pub value: Value,
}

impl Put for Refine {
    type Gives = ();
    fn put<L: Language>(self, scoped: &mut Scoped<L>) -> Got<()> {
        let cx = &mut *scoped.cx;
        cx.reads_depth();
        let Some(&entry) = cx.scope.entries().get(self.level as usize) else {
            return Err(refuse("a variable that is not open is refined"));
        };
        cx.mark(self.level);
        // What is known of a variable only grows: a branch learns it once.
        if entry.known.is_some() {
            return Err(refuse("a variable known already is refined"));
        }
        cx.scope = cx.scope.with(self.level, Binding { known: Some(self.value), ..entry }, false);
        Ok(())
    }
}

/// What the rule that asked a part put before it asked, put again here: a
/// rule that rides on another reads each part where the other read it.
/// Where the answer the part comes from was found in this scope, that is
/// the part's scope; where it was found in another that agrees on what it
/// read, what the rule put is put again on this one: the variables a
/// branch refined, then those it opened. Time: nothing, or the variables
/// open, as a refinement takes.
pub struct Under<'a, Q: Question>(pub &'a Asked<Q>);

impl<Q: Question> Put for Under<'_, Q> {
    type Gives = ();
    fn put<L: Language>(self, scoped: &mut Scoped<L>) -> Got<()> {
        let cx = &mut *scoped.cx;
        cx.reads_depth();
        let (from, to) = (self.0.from, self.0.scope);
        if cx.scope == from {
            cx.scope = to;
            return Ok(());
        }
        debug_assert_eq!(cx.scope.depth(), from.depth(), "a part read where its rule read the depth");
        let mut scope = cx.scope;
        for (level, (then, now)) in from.entries().iter().zip(to.entries()).enumerate() {
            if then.known != now.known {
                let here = scope.entries()[level];
                scope = scope.with(level as u32, Binding { known: now.known, ..here }, false);
            }
        }
        for &entry in &to.entries()[from.depth() as usize..] {
            scope = scope.bind(entry)?.0;
        }
        cx.scope = scope;
        Ok(())
    }
}

/// A context of a type, or none of it, for every question beneath: what
/// it reads there is its own, and is not read of what is around.
pub struct Context<C>(pub Option<C>);

impl<C: Copy + Eq + Hash + 'static> Put for Context<C> {
    type Gives = ();
    fn put<L: Language>(self, scoped: &mut Scoped<L>) -> Got<()> {
        let cx = &mut *scoped.cx;
        let slot = cx.slot::<C>();
        let number = match self.0 {
            Some(value) => {
                let contexts = cx.contexts::<C>(slot);
                let next = contexts.values.len() as u32;
                *contexts.numbers.entry(value).or_insert_with(|| {
                    contexts.values.push(value);
                    next
                })
            }
            None => NONE,
        };
        let around = cx.contexts[slot as usize].1.current();
        cx.contexts[slot as usize].1.set(number);
        let mark = cx.read.len();
        scoped.contexts.push((slot, around, mark));
        Ok(())
    }
}

impl<L: Language> std::ops::Deref for Scoped<'_, L> {
    type Target = Cx<L>;
    fn deref(&self) -> &Cx<L> {
        self.cx
    }
}

impl<L: Language> std::ops::DerefMut for Scoped<'_, L> {
    fn deref_mut(&mut self) -> &mut Cx<L> {
        self.cx
    }
}

/// The values of one type of context that flows down, each kept once, and
/// the one in force.
struct Contexts<C> {
    values: Vec<C>,
    numbers: Map<C, u32>,
    current: u32,
}

/// What the engine does with a type of context, whatever it is.
trait ContextSlot {
    fn current(&self) -> u32;
    fn set(&mut self, value: u32);
    fn any(&mut self) -> &mut dyn Any;
}

impl<C: Copy + Eq + Hash + 'static> ContextSlot for Contexts<C> {
    fn current(&self) -> u32 {
        self.current
    }
    fn set(&mut self, value: u32) {
        self.current = value;
    }
    fn any(&mut self) -> &mut dyn Any {
        self
    }
}

/// Where a language's questions are asked and answered: its one store.
pub struct Cx<L: Language> {
    tables: Vec<(TypeId, Box<dyn Table>)>,
    frames: Vec<Frame>,
    /// The facts told by the frames open, by table and entry.
    told: Vec<(u16, u32)>,
    /// What the answers used by the frames open told.
    parts: Vec<Rc<Told>>,
    /// What the rules of the frames open handed back of each part.
    handed: Vec<Handing>,
    /// The parts of a piece a rule hands back, while they are checked.
    standing: Vec<Term>,
    /// What the records handed back of each part, and found empty.
    record_parts: Vec<Handing>,
    record_empties: Vec<On>,
    done: Vec<Done<L>>,
    pending: Vec<Option<Pending<L>>>,
    /// The open variables, each with its type.
    scope: Scope<Binding>,
    /// Each type of context that flows down.
    contexts: Vec<(TypeId, Box<dyn ContextSlot>)>,
    /// For each kind of value, whether a rule may say what it steps to.
    unfolding: Vec<Option<bool>>,
    /// The contexts the frames open read, by type and value.
    read: Vec<(u16, u32)>,
    record_contexts: Vec<(u16, u32)>,
    /// How many frames were open when the check woken last began.
    waking: u32,
    /// The checks told around the innermost attempt that its work woke, by
    /// their place among the checks told.
    deferred: Vec<usize>,
    /// The answers of this language in the frozen store under this one.
    base: *const Answered,
}

impl<L: Language> Default for Cx<L> {
    fn default() -> Self {
        Cx {
            tables: Vec::new(),
            frames: Vec::new(),
            told: Vec::new(),
            parts: Vec::new(),
            handed: Vec::new(),
            standing: Vec::new(),
            record_parts: Vec::new(),
            record_empties: Vec::new(),
            done: Vec::new(),
            pending: Vec::new(),
            scope: Scope::empty(),
            contexts: Vec::new(),
            unfolding: Vec::new(),
            read: Vec::new(),
            record_contexts: Vec::new(),
            waking: 0,
            deferred: Vec::new(),
            base: base_answers(TypeId::of::<L>()),
        }
    }
}

/// The answers of a language in the frozen store under the one running.
fn base_answers(language: TypeId) -> *const Answered {
    let running = RUNNING.with(Flag::get);
    // As in `core`.
    let base = unsafe { running.as_ref() }.and_then(|core| core.base.as_ref());
    base.and_then(|base| base.answered.iter().find(|answered| answered.language == language)).map_or(std::ptr::null(), |answered| answered as *const Answered)
}

/// The answers a context found, kept when its store is frozen
/// (`Engine::freeze`): a context of the language over the frozen store
/// takes from them what it reads.
pub struct Answered {
    language: TypeId,
    tables: Vec<(TypeId, Box<dyn Table>)>,
}

impl<L: Language> From<Cx<L>> for Answered {
    fn from(cx: Cx<L>) -> Answered {
        assert!(cx.pending.iter().all(Option::is_none), "a context whose checks still wait is not kept");
        Answered { language: TypeId::of::<L>(), tables: cx.tables }
    }
}

impl<L: Language> Cx<L> {
    pub fn new() -> Cx<L> {
        Cx::default()
    }

    // ------------------------------------------------------------ the verbs

    /// The answer to a question: given again where it was found and what
    /// it read still gives the same; told; or found by the rule that names
    /// the subject's kinds, or what the question says where none does. A
    /// question about nothing that nobody told waits.
    #[inline]
    pub fn ask<Q: Question>(&mut self, question: Q) -> Got<Q::Answer> {
        let core = core();
        core.asked.set(core.asked.get() + 1);
        if let Some(answer) = question.answer_here(self) {
            return answer;
        }
        let (table, id) = self.entry_of(question)?;
        Ok(self.answers::<Q>(table).entries[id as usize].answer.clone().expect("an answer found"))
    }

    /// Asks a question about a part of the piece being answered, for a rule
    /// that hands back its piece part by part.
    pub fn part<Q: Question<Subject = Term>>(&mut self, question: Q) -> Got<Asked<Q>> {
        let core = core();
        core.asked.set(core.asked.get() + 1);
        let part = question.subject();
        let (table, id) = self.entry_of(question.clone())?;
        let answer = self.answers::<Q>(table).entries[id as usize].answer.clone().expect("an answer found");
        let from = self.frames.iter().rev().find(|frame| frame.answers.0 != ATTEMPT).map_or(Scope::empty(), |frame| frame.scope);
        Ok(Asked { part, asked: Some((question, answer)), entry: id, scope: self.scope, from })
    }

    /// What the rule that answered a question asked of each part of its
    /// piece, and the answers, read from its record by place: the piece
    /// given is the question's subject.
    pub fn parts<Q: Question + Copy, N: Pieced<Q>>(&mut self, question: Q, piece: N) -> Got<N::Handed>
    where
        Q::Answer: Copy,
    {
        let (table, id) = self.record_of(question)?;
        let answers: &Answers<Q> = self.tables[table as usize].1.seen().downcast_ref().expect("the table of the question");
        let (start, length) = answers.entries[id as usize].record.parts;
        let entries = &self.record_parts[start as usize..(start + length) as usize];
        let asked = |entry: u32| {
            let entry = &answers.entries[entry as usize];
            (entry.question, entry.answer.expect("an answer asked"))
        };
        piece.rebuild(entries, &asked).ok_or_else(|| refuse("the answer to a question was not handed back part by part"))
    }

    /// The entry of the answer to a question.
    fn entry_of<Q: Question>(&mut self, question: Q) -> Got<(u16, u32)> {
        let table = self.table::<Q>();
        if let Some(id) = self.found(table, &question)? {
            return Ok((table, id));
        }
        if <Q::Subject as Subject>::TOLD {
            let on = On::Fact(table, hashed(&question));
            core().read_empty(on);
            return Err(Stop::Waits(Blocked(on)));
        }
        Ok((table, self.answer(table, question)?))
    }

    /// Tells the answer to a question. Of a question about nothing it is a
    /// fact: kept, joined to one told before, and whoever waited for it is
    /// woken. Of a question a rule answers it is checked: now, or where
    /// the check waits, when what it waits for is told.
    pub fn tell<Q: Question>(&mut self, question: Q, answer: Q::Answer) -> Got<()> {
        if TypeId::of::<Q>() == TypeId::of::<Filled>() {
            // The question is the engine's own: one type.
            let filled: Filled = unsafe { std::mem::transmute_copy(&question) };
            let value: Value = unsafe { std::mem::transmute_copy(&answer) };
            return self.fill(filled.cell, value);
        }
        if !<Q::Subject as Subject>::TOLD {
            return match self.ask(question.clone()) {
                Ok(found) => Q::join(found, answer).map(|_| ()),
                Err(Stop::Waits(Blocked(on))) => {
                    self.park(on, question, answer);
                    Ok(())
                }
                Err(stop) => Err(stop),
            };
        }
        let table = self.table::<Q>();
        let latest = match self.answers::<Q>(table).latest(&question) {
            Some(id) => Some(id),
            None => self.import(table, &question),
        };
        let answers = self.answers::<Q>(table);
        let joined = match latest {
            Some(id) => {
                let before = answers.entries[id as usize].answer.clone().expect("a fact told");
                let joined = match Q::join(before.clone(), answer) {
                    Ok(joined) => joined,
                    Err(stop) => {
                        // That it is refused was read of the fact as it is.
                        if !self.frames.is_empty() {
                            self.read.push((IMPROVING | table, id));
                        }
                        return Err(stop);
                    }
                };
                if joined == before {
                    if !self.frames.is_empty() {
                        self.told.push((table, id));
                    }
                    return Ok(());
                }
                joined
            }
            None => answer,
        };
        let hash = hashed(&question);
        let answers = self.answers::<Q>(table);
        let id = answers.entries.len() as u32;
        let previous = answers.head(&question);
        answers.set_head(&question, id);
        answers.entries.push(Entry { question, answer: Some(joined), how: How::Told, record: Record::none(), previous });
        *answers.hashes.entry(hash).or_insert(0) += 1;
        if !self.frames.is_empty() {
            self.done.push(Done::Entry(table));
            self.told.push((table, id));
        }
        self.wake(On::Fact(table, hash))
    }

    /// The facts of a question `F` told while a question was answered: by
    /// its rule and by every answer the rule used.
    fn told_of<F: Question, Q: Question>(&mut self, question: Q) -> Got<Vec<(F, F::Answer)>> {
        let (table, id) = self.record_of(question)?;
        let wanted = self.table::<F>();
        let Some(root) = self.answers::<Q>(table).entries[id as usize].record.told.clone() else { return Ok(Vec::new()) };
        let mut found = Vec::new();
        let mut seen: Map<*const Told, ()> = Map::default();
        let mut work = vec![root];
        while let Some(told) = work.pop() {
            if seen.insert(Rc::as_ptr(&told), ()).is_some() {
                continue;
            }
            for &(of, fact) in &told.own {
                if of == wanted {
                    let entry = &self.answers::<F>(of).entries[fact as usize];
                    found.push((entry.question.clone(), entry.answer.clone().expect("a fact told")));
                }
            }
            work.extend(told.parts.iter().rev().cloned());
        }
        Ok(found)
    }

    /// An empty cell, made where the variables open now are, which a
    /// branch entered after is not to fill with what holds only there.
    fn make_cell(&mut self) -> Cell {
        let depth = self.read_depth();
        made(depth, self.scope)
    }

    /// Whether a value would fill a cell with what holds only in a branch
    /// entered since the cell was made: it mentions a variable the branch
    /// knows to be a value the cell could hold as well, so that the two
    /// are one here and two outside. Time: the parts of the value.
    fn ambiguous(&mut self, cell: Cell, value: Value) -> bool {
        let core = core();
        let made_in = core.cells.borrow().made_in(cell);
        if made_in == self.scope {
            return false;
        }
        let depth = core.cells.borrow().depth(cell);
        let (now, then) = (self.scope, made_in);
        let mut read = Vec::new();
        let found = free_in(core, value, &mut |level| {
            let refined = now.entries().get(level as usize).and_then(|entry| entry.known);
            let before = then.entries().get(level as usize).and_then(|entry| entry.known);
            if level < depth {
                read.push(level);
            }
            level < depth && before.is_none() && refined.is_some_and(|known| known.reach() <= depth)
        });
        for level in read {
            self.mark(level);
        }
        found
    }

    /// Runs `inside` with a scope it puts things in force in (`Scoped::put`):
    /// each holds to the end, and what was in force around comes back
    /// whether or not it has an answer. What is put in a loop nests
    /// nothing.
    pub fn scope<T>(&mut self, inside: impl FnOnce(&mut Scoped<L>) -> Got<T>) -> Got<T> {
        let outer = self.scope;
        let mut scoped = Scoped { cx: self, contexts: Vec::new() };
        let answer = inside(&mut scoped);
        let put = std::mem::take(&mut scoped.contexts);
        self.scope = outer;
        for (slot, around, mark) in put.into_iter().rev() {
            self.contexts[slot as usize].1.set(around);
            // What was read of the context put is its own, not read of what
            // is around.
            let mut at = mark;
            while at < self.read.len() {
                if self.read[at].0 == slot {
                    self.read.swap_remove(at);
                } else {
                    at += 1;
                }
            }
        }
        answer
    }

    /// The context of a type in force, where one is.
    fn in_force<C: Copy + Eq + Hash + 'static>(&mut self) -> Option<C> {
        let slot = self.slot::<C>();
        let contexts = self.contexts::<C>(slot);
        let current = contexts.current;
        let value = (current != NONE).then(|| contexts.values[current as usize]);
        if !self.frames.is_empty() {
            self.read.push((slot, current));
        }
        value
    }

    /// Runs `inside`, and where it has no answer takes back all it did.
    /// What it told that still waits to be checked when it ends refuses it.
    pub fn attempt<T, E: From<Stop>>(&mut self, inside: impl FnOnce(&mut Cx<L>) -> Result<T, E>) -> Result<T, E> {
        if stack_taken(core()) > core().tuning.get().stack {
            return Err(E::from(Stop::Bound(Limit::Stack)));
        }
        self.open();
        let (mark, floor) = (self.deferred.len(), self.pending.len());
        // Its own checks that the attempts inside it woke are its work.
        let answer = inside(self).and_then(|answer| self.taken_up(mark, floor).and_then(|()| self.settled()).map(|()| answer).map_err(E::from));
        match answer {
            Ok(answer) => {
                self.close_into_parent();
                // Checks told outside every attempt that it woke are taken up
                // outside it, now that it is kept.
                if !self.frames.iter().any(|frame| frame.answers.0 == ATTEMPT) {
                    self.taken_up(mark, 0).map_err(E::from)?;
                }
                Ok(answer)
            }
            Err(stop) => {
                // What it filled is taken back, and what that woke with it.
                self.deferred.truncate(mark);
                self.fail();
                Err(stop)
            }
        }
    }

    // ---------------------------------------------------------- the readers

    /// How many variables are open.
    fn read_depth(&mut self) -> u32 {
        self.reads_depth();
        self.scope.depth()
    }

    /// The one step a value takes (`Unfold`): a cell filled since it was
    /// made steps to what fills it; then the engine's own part of a step;
    /// then, where a rule may say what a value of its kind steps to, the
    /// rules. Each step is spent of the bound (`Tuning::steps`).
    fn unfold(&mut self, of: Value) -> Got<Option<Value>> {
        let core = core();
        let value = force(core, of);
        if value != of {
            return Ok(Some(value));
        }
        let stepped = match self.taken(value)? {
            Some(stepped) => Some(stepped),
            None if self.unfolds(value) => {
                let (table, id) = self.entry_of(Unfold { of: value })?;
                self.answers::<Unfold>(table).entries[id as usize].answer.expect("an answer found")
            }
            None => None,
        };
        if stepped.is_some() {
            let spent = core.spent.get() + 1;
            if spent > core.tuning.get().steps {
                return Err(Stop::Bound(Limit::Steps));
            }
            core.spent.set(spent);
        }
        Ok(stepped)
    }

    /// The engine's own part of a step, before any rule's: a variable a
    /// branch refined steps to what the branch knows of it, and a use whose
    /// used part is not a weak head takes the steps of that part.
    fn taken(&mut self, value: Value) -> Got<Option<Value>> {
        let core = core();
        if value.0.kind() == FREE {
            let level = value.0.index();
            // Whether the branch knows it or not is read.
            self.mark(level);
            return Ok(self.scope.entries().get(level as usize).and_then(|entry| entry.known));
        }
        if let Some(used) = used_value(core, value) {
            let head = self.head(used)?;
            if head != used {
                return Ok(Some((core.values.borrow().does(value.0.kind()).reuse)(core, value, head)));
            }
        }
        Ok(None)
    }

    /// Whether a rule may say what a value of this kind steps to, kept for
    /// each kind.
    fn unfolds(&mut self, value: Value) -> bool {
        let kind = value.0.kind() as usize;
        if self.unfolding.len() <= kind {
            self.unfolding.resize(kind + 1, None);
        }
        *self.unfolding[kind].get_or_insert_with(|| rules::<L>().may_name::<Unfold>(Subject::kind(value, core())))
    }

    /// The type of the variable at a level, counted from the outermost.
    fn type_at(&mut self, level: u32) -> Option<Value> {
        // Past the variables open, what is found is how many are open.
        if level >= self.scope.depth() {
            self.reads_depth();
        }
        self.mark(level);
        self.scope.entries().get(level as usize).map(|entry| entry.type_)
    }

    /// What a term comes to with the open variables as they are: what
    /// their entries say they are, or themselves.
    fn value_of(&mut self, term: Term) -> Value {
        let reach = term.0.reach();
        if reach == 0 {
            return evaluate_in(core(), term, Environment::EMPTY);
        }
        let depth = self.read_depth();
        if let Some(frame) = self.frames.last_mut() {
            let low = depth.saturating_sub(reach);
            let below = |level: u32| if level >= 64 { u64::MAX } else { (1u64 << level) - 1 };
            frame.mask |= below(depth) & !below(low);
            frame.wide |= depth > 64;
        }
        evaluate_in(core(), term, self.scope.environment())
    }

    /// That the frame open read the entry at a level.
    fn mark(&mut self, level: u32) {
        if let Some(frame) = self.frames.last_mut() {
            match level {
                0..64 => frame.mask |= 1 << level,
                _ => frame.wide = true,
            }
        }
    }

    // ------------------------------------------------------------ the store

    fn reads_depth(&mut self) {
        if let Some(frame) = self.frames.last_mut() {
            frame.reads_depth = true;
        }
    }

    /// The number of a type of context, made the first time.
    fn slot<C: Copy + Eq + Hash + 'static>(&mut self) -> u16 {
        let of = TypeId::of::<C>();
        if let Some(at) = self.contexts.iter().position(|(slot, _)| *slot == of) {
            return at as u16;
        }
        self.contexts.push((of, Box::new(Contexts::<C> { values: Vec::new(), numbers: Map::default(), current: NONE })));
        self.contexts.len() as u16 - 1
    }

    fn contexts<C: Copy + Eq + Hash + 'static>(&mut self, slot: u16) -> &mut Contexts<C> {
        self.contexts[slot as usize].1.any().downcast_mut().expect("the contexts of the type")
    }

    /// The number of the table of a question, made the first time.
    #[inline]
    fn table<Q: Question>(&mut self) -> u16 {
        let of = TypeId::of::<Q>();
        if let Some(at) = self.tables.iter().position(|(table, _)| *table == of) {
            return at as u16;
        }
        let answers = Answers::<Q> { places: Vec::new(), facts: Map::default(), entries: Vec::new(), hashes: Map::default() };
        self.tables.push((of, Box::new(answers)));
        self.tables.len() as u16 - 1
    }

    /// The answer the frozen store under this one has of a question, kept
    /// here as told: a fact, or an answer that read nothing a run may
    /// change and told nothing. Time: a lookup there.
    fn import<Q: Question>(&mut self, table: u16, question: &Q) -> Option<u32> {
        // Frozen, and held by the core of this run.
        let base = unsafe { self.base.as_ref() }?;
        let (_, under) = base.tables.iter().find(|(of, _)| *of == TypeId::of::<Q>())?;
        let under: &Answers<Q> = under.seen().downcast_ref().expect("the table of the question");
        let entry = &under.entries[under.latest(question)? as usize];
        let closed = |record: &Record| {
            !record.depth && record.mask == 0 && !record.wide && !record.fresh && record.empties.1 == 0 && record.contexts.1 == 0 && record.parts.1 == 0 && record.told.is_none()
        };
        if !(entry.how == How::Told || entry.how == How::Answered && closed(&entry.record)) {
            return None;
        }
        let answer = entry.answer.clone();
        let answers = self.answers::<Q>(table);
        let id = answers.entries.len() as u32;
        let previous = answers.head(question);
        answers.set_head(question, id);
        answers.entries.push(Entry { question: question.clone(), answer, how: How::Told, record: Record::none(), previous });
        *answers.hashes.entry(hashed(question)).or_insert(0) += 1;
        if !self.frames.is_empty() {
            self.done.push(Done::Entry(table));
        }
        Some(id)
    }

    #[inline]
    fn answers<Q: Question>(&mut self, table: u16) -> &mut Answers<Q> {
        self.tables[table as usize].1.any().downcast_mut().expect("the table of the question")
    }

    /// The entry of an answer to the question that holds here, where one
    /// does: the answer is used, and what it read is read here.
    fn found<Q: Question>(&mut self, table: u16, question: &Q) -> Got<Option<u32>> {
        let answers: &Answers<Q> = self.tables[table as usize].1.seen().downcast_ref().expect("the table of the question");
        let mut id = answers.head(question);
        let mut none_here = false;
        let usable = loop {
            if id == NONE {
                none_here = true;
                break None;
            }
            let entry = &answers.entries[id as usize];
            if entry.question == *question {
                // The latest answer of the question holds here, or none
                // does: an answer found in another scope is found again
                // here, and the chain is not walked further.
                match entry.how {
                    // A check woken while it was being answered is no part
                    // of it: it asks the question anew.
                    How::Answering | How::Leaned if self.frames[..self.waking as usize].iter().any(|frame| frame.answers == (table, id)) => break None,
                    How::Answering | How::Leaned if entry.answer.is_none() => return Err(refuse("a question asks itself")),
                    How::Answering | How::Leaned => {
                        // Around a cycle: what the question assumes of
                        // itself so far, which its answer is found again
                        // from until it changes nothing. What reads it is
                        // found anew each time: it read what was not yet
                        // an answer.
                        self.answers::<Q>(table).entries[id as usize].how = How::Leaned;
                        if let Some(frame) = self.frames.last_mut() {
                            frame.provisional = true;
                        }
                        return Ok(Some(id));
                    }
                    How::Told => break Some(id),
                    How::Answered if !entry.record.fresh && core().tuning.get().remember && self.holds(&entry.record) => break Some(id),
                    How::Answered => break None,
                }
            }
            id = entry.previous;
        };
        let usable = if none_here { self.import(table, question) } else { usable };
        if let Some(id) = usable {
            self.used::<Q>(table, id);
        }
        Ok(usable)
    }

    /// Whether what a record read gives the same here.
    fn holds(&self, record: &Record) -> bool {
        let scope = self.scope;
        if record.scope != scope {
            if record.wide || record.depth && record.scope.depth() != scope.depth() {
                return false;
            }
            let (now, then) = (scope.entries(), record.scope.entries());
            let mut mask = record.mask;
            while mask != 0 {
                let level = mask.trailing_zeros() as usize;
                if now.get(level) != then.get(level) {
                    return false;
                }
                mask &= mask - 1;
            }
        }
        let core = core();
        let (start, length) = record.empties;
        self.record_empties[start as usize..(start + length) as usize].iter().all(|on| match *on {
            On::Cell(cell) => content(core, cell).is_none(),
            On::Fact(table, hash) => !self.tables[table as usize].1.holds(hash),
        }) && {
            let (start, length) = record.contexts;
            let read = &self.record_contexts[start as usize..(start + length) as usize];
            read.iter().all(|&(slot, value)| match slot & IMPROVING {
                0 => self.contexts[slot as usize].1.current() == value,
                _ => self.tables[(slot & !IMPROVING) as usize].1.current(value),
            })
        }
    }

    /// That the frame open used an entry: what its record read is read,
    /// and what it told is told, by the frame.
    fn used<Q: Question>(&mut self, table: u16, id: u32) {
        let Cx { tables, frames, parts, record_empties, read, record_contexts, .. } = self;
        let Some(frame) = frames.last_mut() else { return };
        let answers: &Answers<Q> = tables[table as usize].1.seen().downcast_ref().expect("the table of the question");
        let entry = &answers.entries[id as usize];
        if entry.how == How::Told {
            // A later tell may join another answer to it.
            read.push((IMPROVING | table, id));
            return;
        }
        let record = &entry.record;
        frame.reads_depth |= record.depth;
        frame.mask |= record.mask;
        frame.wide |= record.wide;
        if let Some(told) = &record.told {
            parts.push(told.clone());
        }
        let (start, length) = record.empties;
        if length > 0 {
            core().empties.borrow_mut().extend_from_slice(&record_empties[start as usize..(start + length) as usize]);
        }
        let (start, length) = record.contexts;
        read.extend_from_slice(&record_contexts[start as usize..(start + length) as usize]);
    }

    /// The entry of the answer whose record is read: one that holds here,
    /// the latest where it is new each time, or a new one.
    fn record_of<Q: Question>(&mut self, question: Q) -> Got<(u16, u32)> {
        let table = self.table::<Q>();
        if let Some(id) = self.found(table, &question)? {
            return Ok((table, id));
        }
        let latest = self.answers::<Q>(table).latest(&question);
        if let Some(id) = latest
            && self.answers::<Q>(table).entries[id as usize].record.fresh
        {
            self.used::<Q>(table, id);
            return Ok((table, id));
        }
        self.ask(question.clone())?;
        Ok((table, self.answers::<Q>(table).latest(&question).expect("the answer just found")))
    }

    /// Finds the answer to a question by its rules, and records it. Where
    /// it is asked again around a cycle, it is found again from what it
    /// assumes of itself, joined with what was found, until that changes
    /// nothing; what was found from an assumption that changed is taken
    /// back.
    fn answer<Q: Question>(&mut self, table: u16, question: Q) -> Got<u32> {
        let core = core();
        if core.open.get() >= LONGEST {
            return Err(Stop::Bound(Limit::Questions));
        }
        if stack_taken(core) > core.tuning.get().stack {
            return Err(Stop::Bound(Limit::Stack));
        }
        let mut assumed = question.assumed();
        core.ran.set(core.ran.get() + 1);
        loop {
            self.open();
            let answers = self.answers::<Q>(table);
            let previous = answers.head(&question);
            let id = answers.entries.len() as u32;
            answers.set_head(&question, id);
            let entry = Entry { question: question.clone(), answer: assumed.clone(), how: How::Answering, record: Record::none(), previous };
            answers.entries.push(entry);
            self.done.push(Done::Entry(table));
            self.frames.last_mut().expect("the frame just opened").answers = (table, id);
            let subject = question.subject().forced(core);
            let kind = subject.kind(core);
            let rules = rules::<L>();
            let found = match Q::LAW {
                Law::One => {
                    let mut found = None;
                    for precision in [3, 2, 1, 0] {
                        found = rules.answer(precision, &question, subject, kind, self);
                        if found.is_some() {
                            break;
                        }
                    }
                    found
                }
                Law::Every => {
                    let mut joined = None;
                    match rules.every(&question, subject, kind, self, &mut joined) {
                        Ok(()) => joined.map(Ok),
                        Err(stop) => Some(Err(stop)),
                    }
                }
            };
            let answer = match found {
                Some(answer) => answer,
                None => question.clone().otherwise(self),
            };
            let answer = answer.and_then(|answer| question.answered(&answer, self).map(|()| answer));
            let leaned = self.answers::<Q>(table).entries[id as usize].how == How::Leaned;
            let answer = match (answer, &assumed) {
                (Ok(answer), Some(assumed)) if leaned => Q::join(assumed.clone(), answer),
                (answer, _) => answer,
            };
            match answer {
                Ok(answer) if leaned && Some(&answer) != assumed.as_ref() => {
                    self.fail();
                    assumed = Some(answer);
                }
                Ok(answer) => {
                    let record = self.close();
                    let entry = &mut self.answers::<Q>(table).entries[id as usize];
                    entry.answer = Some(answer);
                    entry.how = How::Answered;
                    entry.record = record;
                    self.used::<Q>(table, id);
                    return Ok(id);
                }
                Err(mut stop) => {
                    self.fail();
                    if let Stop::Wrong(refusal) = &mut stop
                        && refusal.place.is_none()
                    {
                        refusal.place = question.subject().term();
                    }
                    return Err(stop);
                }
            }
        }
    }

    // ------------------------------------------------------------ the frames

    fn open(&mut self) {
        let core = core();
        core.open.set(core.open.get() + 1);
        self.frames.push(Frame {
            depth: self.scope.depth(),
            reads_depth: false,
            mask: 0,
            wide: false,
            made: core.made.get(),
            woke: false,
            provisional: false,
            told: self.told.len() as u32,
            parts: self.parts.len() as u32,
            handed: self.handed.len() as u32,
            done: self.done.len() as u32,
            log: core.log.borrow().len() as u32,
            empties: core.empties.borrow().len() as u32,
            pending: self.pending.len() as u32,
            contexts: self.read.len() as u32,
            records: (self.record_parts.len() as u32, self.record_empties.len() as u32, self.record_contexts.len() as u32),
            answers: (ATTEMPT, NONE),
            scope: self.scope,
        });
    }

    /// Closes the frame of an answer found, and gives its record.
    fn close(&mut self) -> Record {
        let core = core();
        let frame = self.frames.pop().expect("a frame open");
        // What it read of the variables it opened is its own.
        let mask = if frame.depth >= 64 { frame.mask } else { frame.mask & ((1u64 << frame.depth) - 1) };
        let wide = frame.wide && frame.depth > 64;
        let empties = core.empties.borrow_mut();
        let start = self.record_empties.len() as u32;
        if empties.len() > frame.empties as usize {
            let mut found: Vec<On> = empties.drain(frame.empties as usize..).collect();
            found.sort_unstable_by_key(|on| match *on {
                On::Cell(cell) => (0, cell.0 as u64),
                On::Fact(table, hash) => (1 + table as u64, hash),
            });
            found.dedup();
            self.record_empties.extend_from_slice(&found);
        }
        let found = self.record_empties.len() as u32 - start;
        let contexts_start = self.record_contexts.len() as u32;
        if self.read.len() > frame.contexts as usize {
            let mut read: Vec<(u16, u32)> = self.read.drain(frame.contexts as usize..).collect();
            read.sort_unstable();
            read.dedup();
            self.record_contexts.extend_from_slice(&read);
        }
        let read = self.record_contexts.len() as u32 - contexts_start;
        let parts_start = self.record_parts.len() as u32;
        self.record_parts.extend(self.handed.drain(frame.handed as usize..));
        let told = self.sealed(frame.told as usize, frame.parts as usize);
        let record = Record {
            scope: self.scope,
            depth: frame.reads_depth,
            mask,
            wide,
            fresh: frame.woke || frame.provisional || core.made.get() != frame.made,
            empties: (start, found),
            contexts: (contexts_start, read),
            parts: (parts_start, self.record_parts.len() as u32 - parts_start),
            told,
        };
        self.closed(core);
        record
    }

    /// Closes the frame of a closure tried that has an answer: what it read,
    /// asked and told is the frame's around it.
    fn close_into_parent(&mut self) {
        let core = core();
        let frame = self.frames.pop().expect("a frame open");
        if let Some(parent) = self.frames.last_mut() {
            parent.reads_depth |= frame.reads_depth;
            parent.mask |= frame.mask;
            parent.wide |= frame.wide;
            parent.woke |= frame.woke;
            parent.provisional |= frame.provisional;
        }
        self.closed(core);
    }

    /// Closes a frame that has no answer: all it did is taken back, and
    /// nothing it read: whoever goes on from its failure read what it read.
    fn fail(&mut self) {
        let core = core();
        let frame = self.frames.pop().expect("a frame open");
        if let Some(parent) = self.frames.last_mut() {
            parent.reads_depth |= frame.reads_depth;
            parent.mask |= frame.mask;
            parent.wide |= frame.wide;
            parent.provisional |= frame.provisional;
        }
        while self.done.len() > frame.done as usize {
            match self.done.pop().expect("a thing done since") {
                Done::Entry(table) => self.tables[table as usize].1.undo(),
                Done::Parked => {
                    self.pending.pop();
                }
                Done::Woke(at, pending) => self.pending[at] = Some(pending),
            }
        }
        core.undo(frame.log as usize);
        self.told.truncate(frame.told as usize);
        self.parts.truncate(frame.parts as usize);
        self.handed.truncate(frame.handed as usize);
        self.record_parts.truncate(frame.records.0 as usize);
        self.record_empties.truncate(frame.records.1 as usize);
        self.record_contexts.truncate(frame.records.2 as usize);
        self.closed(core);
    }

    /// After a frame closed: with none left open, nothing can be taken
    /// back, and what was kept to take back goes.
    fn closed(&mut self, core: &Core) {
        core.open.set(core.open.get() - 1);
        if self.frames.is_empty() {
            self.done.clear();
            self.told.clear();
            self.parts.clear();
            self.handed.clear();
            self.read.clear();
            if core.open.get() == 0 {
                core.log.borrow_mut().clear();
                core.empties.borrow_mut().clear();
                core.spent.set(0);
            }
        }
    }

    /// What was told since the marks, as one part.
    fn sealed(&mut self, told: usize, parts: usize) -> Option<Rc<Told>> {
        if self.told.len() == told && self.parts.len() == parts {
            return None;
        }
        let own: Vec<(u16, u32)> = self.told.drain(told..).collect();
        let parts: Vec<Rc<Told>> = self.parts.drain(parts..).collect();
        match (own.is_empty(), parts.len()) {
            (true, 1) => parts.into_iter().next(),
            _ => Some(Rc::new(Told { own, parts })),
        }
    }

    // ----------------------------------------------------------- the cells

    fn filled(&mut self, cell: Cell) -> Got<Value> {
        let core = core();
        match content(core, cell) {
            Some(value) => Ok(value),
            None => {
                core.read_empty(On::Cell(cell));
                Err(Stop::Waits(Blocked(On::Cell(cell))))
            }
        }
    }

    fn fill(&mut self, cell: Cell, value: Value) -> Got<()> {
        let core = core();
        match content(core, cell) {
            Some(before) if before == value => return Ok(()),
            Some(_) => return Err(refuse("the cell is filled already")),
            None => {}
        }
        if self.ambiguous(cell, value) {
            // Outside the branch the value is one of two that hold here:
            // the cell waits for what fills it everywhere.
            let on = On::Cell(cell);
            core.read_empty(on);
            return Err(Stop::Waits(Blocked(on)));
        }
        core.cells.borrow_mut().set(cell, Some(value))?;
        if core.open.get() > 0 {
            core.log.borrow_mut().push(Undone::Filled(cell));
        }
        self.wake(On::Cell(cell))
    }

    // ------------------------------------------------------------ waiting

    /// Keeps an answer told whose check waits, with the scope it was told
    /// in.
    fn park<Q: Question>(&mut self, on: On, question: Q, answer: Q::Answer) {
        let check = Rc::new(move |cx: &mut Cx<L>| cx.tell(question.clone(), answer.clone()));
        let contexts = self.contexts.iter().map(|(_, contexts)| contexts.current()).collect();
        self.pending.push(Some(Pending { on, scope: self.scope, contexts, check }));
        if !self.frames.is_empty() {
            self.done.push(Done::Parked);
        }
    }
    /// Checks again every answer told that waited for what was just told.
    /// One told before the innermost attempt open began waits for it to
    /// end: an attempt answers for its own work, and what it wakes of the
    /// work around it is taken up around it (`taken_up`).
    fn wake(&mut self, on: On) -> Got<()> {
        let mut woken: Vec<usize> = (0..self.pending.len()).filter(|&at| self.pending[at].as_ref().is_some_and(|pending| pending.on == on)).collect();
        if core().tuning.get().latest_first {
            woken.reverse();
        }
        let floor = self.frames.iter().rev().find(|frame| frame.answers.0 == ATTEMPT).map_or(0, |frame| frame.pending as usize);
        for at in woken.iter().copied() {
            if at < floor {
                if !self.deferred.contains(&at) {
                    self.deferred.push(at);
                }
            } else {
                self.check(at)?;
            }
        }
        // With nothing open, the checks run are dropped from the list.
        if self.frames.is_empty() {
            self.pending.retain(Option::is_some);
        }
        Ok(())
    }

    /// Runs again the check told at `at`, in the scope and the contexts it
    /// was told in, where it still waits.
    fn check(&mut self, at: usize) -> Got<()> {
        let Some(pending) = self.pending[at].take() else { return Ok(()) };
        if let Some(frame) = self.frames.last_mut() {
            frame.woke = true;
            self.done.push(Done::Woke(at, pending.clone()));
        }
        let outer = std::mem::replace(&mut self.scope, pending.scope);
        let around: Vec<u32> = self.contexts.iter().map(|(_, contexts)| contexts.current()).collect();
        for (slot, (_, contexts)) in self.contexts.iter_mut().enumerate() {
            contexts.set(pending.contexts.get(slot).copied().unwrap_or(NONE));
        }
        let waking = std::mem::replace(&mut self.waking, self.frames.len() as u32);
        // In a frame of its own, so that what it read is known: a fact a
        // join may improve that it read, it waits on again, and is run
        // again as the fact grows.
        self.open();
        let read = self.read.len();
        let checked = (pending.check)(self);
        let mut improving: Vec<On> = Vec::new();
        for &(slot, id) in &self.read[read..] {
            if slot & IMPROVING != 0 {
                let table = slot & !IMPROVING;
                let on = On::Fact(table, self.tables[table as usize].1.hash_of(id));
                if !improving.contains(&on) {
                    improving.push(on);
                }
            }
        }
        match checked {
            Ok(()) => self.close_into_parent(),
            Err(_) => self.fail(),
        }
        if checked.is_ok() {
            for on in improving {
                self.pending.push(Some(Pending { on, ..pending.clone() }));
                if !self.frames.is_empty() {
                    self.done.push(Done::Parked);
                }
            }
        }
        self.waking = waking;
        for (slot, (_, contexts)) in self.contexts.iter_mut().enumerate() {
            contexts.set(around.get(slot).copied().unwrap_or(NONE));
        }
        self.scope = outer;
        checked
    }

    /// The checks deferred since `mark` that were told at or past `floor`:
    /// run now, as the work of the attempt they were told in.
    fn taken_up(&mut self, mark: usize, floor: usize) -> Got<()> {
        let mut at = mark;
        while at < self.deferred.len() {
            let woken = self.deferred[at];
            if woken >= floor {
                self.deferred.remove(at);
                self.check(woken)?;
            } else {
                at += 1;
            }
        }
        Ok(())
    }


    /// That nothing told since the frame open began still waits.
    fn settled(&self) -> Got<()> {
        let frame = self.frames.last().expect("a frame open");
        match self.pending[frame.pending as usize..].iter().flatten().next() {
            Some(pending) => Err(Stop::Waits(Blocked(pending.on))),
            None => Ok(()),
        }
    }

    /// How many answers the store keeps, and the bytes of their entries,
    /// their index and the lists of what they asked and found empty: for
    /// the measures. What they told is not counted.
    pub fn kept(&self) -> (usize, usize) {
        let (mut entries, mut bytes) = (0, 0);
        for (_, table) in &self.tables {
            let (count, size) = table.measure();
            entries += count;
            bytes += size;
        }
        bytes += self.record_parts.len() * std::mem::size_of::<Handing>() + self.record_empties.len() * std::mem::size_of::<On>();
        (entries, bytes)
    }
}

// -------------------------------------------------------------- the engine

/// The pieces, and the store a run makes of them. The languages are
/// composed when the program is compiled.
pub struct Engine {
    core: Box<Core>,
}

impl Engine {
    pub fn new() -> Engine {
        Engine { core: Box::new(Core::new()) }
    }

    /// The engine, tuned so.
    pub fn tuned(self, tuning: Tuning) -> Engine {
        self.core.tuning.set(tuning);
        self
    }

    /// Runs with this engine: inside, pieces are made and questions asked.
    pub fn run<T>(&self, inside: impl FnOnce() -> T) -> T {
        let here = 0u8;
        self.core.stack.set(std::hint::black_box(&here) as *const u8 as usize);
        struct Restore(*const Core);
        impl Drop for Restore {
            fn drop(&mut self) {
                RUNNING.with(|running| running.set(self.0));
            }
        }
        let _restore = Restore(RUNNING.with(|running| running.replace(&*self.core)));
        inside()
    }
}

/// A store whose run is over, with the answers its contexts found: what
/// it made is read by any thread with no lock, and written by none, since
/// every path that writes refuses. A run over it (`Engine::over`) reads
/// it in place and writes a store of its own.
pub struct Frozen(std::sync::Arc<Base>);

#[doc(hidden)]
pub struct Base {
    core: Box<Core>,
    answered: Vec<Answered>,
}

// Once frozen the core is never written (`writes`), so threads that read
// it share plain memory that does not change. Of the answers kept, a
// thread clones the answer alone, which is `Send` and `Sync`
// (`Question::Answer`), and never what is shared within a record.
unsafe impl Send for Base {}
unsafe impl Sync for Base {}

impl Engine {
    /// The store of this engine frozen, with the answers of these
    /// contexts, each of another language.
    pub fn freeze(self, answered: Vec<Answered>) -> Frozen {
        self.core.frozen.set(true);
        Frozen(std::sync::Arc::new(Base { core: self.core, answered }))
    }

    /// An engine whose store is over a frozen one: its pieces, its cells
    /// and its contexts' answers are read there, and what a run here makes
    /// is its own.
    pub fn over(base: &Frozen) -> Engine {
        Engine { core: Box::new(Core::over(&base.0)) }
    }
}

impl Frozen {
    /// Reads the frozen store on this thread.
    pub fn read<T>(&self, inside: impl FnOnce() -> T) -> T {
        struct Restore(*const Core);
        impl Drop for Restore {
            fn drop(&mut self) {
                RUNNING.with(|running| running.set(self.0));
            }
        }
        let _restore = Restore(RUNNING.with(|running| running.replace(&*self.0.core)));
        inside()
    }
}

/// How many questions were asked in this run.
pub fn asked() -> u64 {
    core().asked.get()
}

/// How many times a rule was run in this run, for an answer not found.
pub fn ran() -> u64 {
    core().ran.get()
}
