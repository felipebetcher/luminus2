//! The engine: what every feature shares.
//!
//! A piece of a program is kept once for each shape, behind a handle. A
//! kind of piece is a plain struct, and says its parts in one function
//! (`Shaped::map`): from that the engine evaluates a term, reads a value
//! back, compares two values part by part and finds what a term mentions.
//! Variables and cells are the engine's own, because binding is.
//!
//! A feature is a file of plain functions. It brings the questions it
//! asks, each a plain struct with its answer (`Question`), and rules: a
//! rule answers one question for the kind of piece its second parameter
//! names (`rule`), and may ask any question again. The engine does four
//! things: it keeps the pieces, finds the rule that matches a piece, the
//! most precise first or what the question says where none does,
//! remembers the answer, and takes back a try (`Context::attempt`). Two
//! rules that could both answer for a piece are refused when the engine
//! is built.
//!
//! An answer is remembered by its question, which holds all it depends
//! on: the open variables are a `Scope` kept once for each list of
//! entries. What an answer requires of whoever is given it (a fact of
//! levels, a comparison left for later) goes with the answer to whoever
//! asked (`require`, `gather`), and with it again where it is given
//! again. A feature that keeps what changes, as what an elaborator does
//! not know yet, keeps it in a state of the engine's (`List`, `Table`),
//! which a failed try takes back.
//!
//! Computing is not a question: a `Step` says what a use comes to once
//! what it uses was made, reads no state and is run when a value is made.
//!
//! Time: a piece is made or read in O(1) expected. A value is O(its
//! term) the first time and O(1) after. Two values are compared in O(the
//! parts they differ in or share).

use std::any::{Any, TypeId};
use std::cell::{Cell as Flag, RefCell};
use std::marker::PhantomData;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hash, Hasher};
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

// ---------------------------------------------------------------- handles

const VARIABLE: u16 = 0;
const FREE: u16 = 1;
const REFERENCE: u16 = 2;
const WAITING: u16 = 3;
const ANY: u16 = u16::MAX;

/// As many variables may be open at once. One more is refused.
pub const DEEPEST: u32 = 0x7ffe;

/// As many questions may be open at once. One more is refused.
const LONGEST: u32 = 200_000;

/// A kept piece: its kind, its place among the pieces of the kind, how
/// far it reaches (a term: how many variables around it it mentions; a
/// value: one more than the highest variable it mentions) and whether it
/// waits for a cell.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Piece(u64);

impl Piece {
    fn new(kind: u16, index: u32, reach: u32, waits: bool) -> Piece {
        Piece((waits as u64) << 63 | (reach.min(0x7fff) as u64) << 48 | (kind as u64) << 32 | index as u64)
    }
    fn kind(self) -> u16 {
        (self.0 >> 32) as u16
    }
    fn index(self) -> u32 {
        self.0 as u32
    }
    fn reach(self) -> u32 {
        (self.0 >> 48) as u32 & 0x7fff
    }
    fn waits(self) -> bool {
        self.0 >> 63 == 1
    }
}

/// A finished term: what the kernel is shown.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Term(Piece);

/// What a term comes to. A value is always computed as far as it goes.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Value(Piece);

/// What was written, before an elaborator made a term of it.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Written(Piece);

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

/// The value of each open variable, the innermost first.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Environment(u64);

/// A place that is filled once with a value: a definition, or what an
/// elaborator does not know yet.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Cell(u32);

/// A part left out: a piece at this phase is its own data and no more.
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

/// A handle of a piece.
pub trait Handle: Copy + Eq + Hash + 'static {
    /// Whether nothing around the piece decides what it is.
    #[doc(hidden)]
    fn closed(self) -> bool;
}

impl Handle for Term {
    fn closed(self) -> bool {
        self.0.reach() == 0
    }
}

impl Handle for Value {
    fn closed(self) -> bool {
        self.0.reach() == 0
    }
}

impl Handle for Written {
    fn closed(self) -> bool {
        false
    }
}

impl Term {
    pub fn variable(index: u32) -> Term {
        Term(Piece::new(VARIABLE, index, index + 1, false))
    }
    pub fn reference(cell: Cell) -> Term {
        Term(Piece::new(REFERENCE, cell.0, 0, false))
    }
    /// The term as a piece of a kind, where it is one.
    pub fn is<C: Pattern<Term>>(self) -> Option<C> {
        let core = core();
        (C::kind(core) == Some(self.0.kind())).then(|| C::read(core, self))
    }
}

impl Value {
    fn free(level: u32) -> Value {
        Value(Piece::new(FREE, level, level + 1, false))
    }
    fn waiting(core: &Core, cell: Cell) -> Value {
        Value(Piece::new(WAITING, cell.0, core.cells.borrow().depth[cell.0 as usize], true))
    }
    /// The value as a piece of a kind, where it is one. A cell filled
    /// since the value was made is read through first.
    pub fn is<C: Pattern<Value>>(self) -> Option<C> {
        let core = core();
        let value = force(core, self);
        (C::kind(core) == Some(value.0.kind())).then(|| C::read(core, value))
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
    /// The term, to be read with its variable open (`bind`).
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

impl Environment {
    pub const EMPTY: Environment = Environment(0);
    fn index(self) -> usize {
        self.0 as u32 as usize
    }
    fn reach(self) -> u32 {
        (self.0 >> 32) as u32
    }
}

impl Cell {
    /// What the cell was filled with.
    pub fn content(self) -> Option<Value> {
        core().cells.borrow().content[self.0 as usize]
    }
    /// How many variables were open where the cell was made: what fills
    /// it may mention those and no other.
    pub fn depth(self) -> u32 {
        core().cells.borrow().depth[self.0 as usize]
    }
}

impl Waiting {
    pub fn value(self) -> Value {
        Value::waiting(core(), self.cell)
    }
}

// ------------------------------------------------------------ constructs

/// Where a piece lives: a term, a value, or with its parts left out.
pub trait Phase: Copy + Eq + Hash + 'static {
    /// A part under one more variable.
    type Under: Copy + Eq + Hash + 'static;
}

impl Phase for Term {
    type Under = Body;
}

impl Phase for Value {
    type Under = Closure;
}

impl Phase for Outline {
    type Under = Outline;
}

/// A kind of term and of value: one struct for the two, whose parts are
/// handles of the phase. Every piece it holds is one of its parts.
pub trait Shaped<P: Phase>: Copy + Eq + Hash + 'static {
    const NAME: &'static str;
    /// The same struct at another phase.
    type In<Q: Phase>: Shaped<Q> + Numbered;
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
}

/// A kind of what is written.
pub trait Wrote: Copy + Eq + Hash + 'static {
    const NAME: &'static str;
}

/// The number of a kind of piece, which the listing gives: the engine's
/// own kinds come first (`FIRST_KIND`), then each listed kind once for
/// each type of it.
pub trait Numbered {
    const KIND: u16;
}

/// The first number the listing gives.
pub const FIRST_KIND: u16 = 4;

/// What a rule may ask to be given in place of a handle: a piece of one
/// kind, or the handle itself for a piece of any kind.
pub trait Pattern<H: Handle>: Copy + 'static {
    #[doc(hidden)]
    fn kind(core: &Core) -> Option<u16>;
    #[doc(hidden)]
    fn read(core: &Core, piece: H) -> Self;
}

impl Pattern<Term> for Term {
    fn kind(_: &Core) -> Option<u16> {
        None
    }
    fn read(_: &Core, piece: Term) -> Term {
        piece
    }
}

impl Pattern<Value> for Value {
    fn kind(_: &Core) -> Option<u16> {
        None
    }
    fn read(_: &Core, piece: Value) -> Value {
        piece
    }
}

impl Pattern<Written> for Written {
    fn kind(_: &Core) -> Option<u16> {
        None
    }
    fn read(_: &Core, piece: Written) -> Written {
        piece
    }
}

impl Pattern<Term> for Variable {
    fn kind(_: &Core) -> Option<u16> {
        Some(VARIABLE)
    }
    fn read(_: &Core, piece: Term) -> Variable {
        Variable { index: piece.0.index() }
    }
}

impl Pattern<Value> for Free {
    fn kind(_: &Core) -> Option<u16> {
        Some(FREE)
    }
    fn read(_: &Core, piece: Value) -> Free {
        Free { level: piece.0.index() }
    }
}

impl Pattern<Term> for Reference {
    fn kind(_: &Core) -> Option<u16> {
        Some(REFERENCE)
    }
    fn read(_: &Core, piece: Term) -> Reference {
        Reference { cell: Cell(piece.0.index()) }
    }
}

impl Pattern<Value> for Waiting {
    fn kind(_: &Core) -> Option<u16> {
        Some(WAITING)
    }
    fn read(_: &Core, piece: Value) -> Waiting {
        Waiting { cell: Cell(piece.0.index()) }
    }
}

impl<C: Shaped<Term> + Numbered> Pattern<Term> for C {
    fn kind(_: &Core) -> Option<u16> {
        Some(C::KIND)
    }
    fn read(core: &Core, piece: Term) -> C {
        core.read(piece.0)
    }
}

impl<C: Shaped<Value> + Numbered> Pattern<Value> for C {
    fn kind(_: &Core) -> Option<u16> {
        Some(C::KIND)
    }
    fn read(core: &Core, piece: Value) -> C {
        core.read(piece.0)
    }
}

impl<C: Wrote + Numbered> Pattern<Written> for C {
    fn kind(_: &Core) -> Option<u16> {
        Some(C::KIND)
    }
    fn read(core: &Core, piece: Written) -> C {
        core.read(piece.0)
    }
}

// ------------------------------------------------------------ the pieces

struct Store<C> {
    items: Vec<C>,
    found: Map<C, Piece>,
}

/// What the engine does with the terms of a kind.
#[derive(Clone, Copy)]
struct TermKind {
    evaluate: fn(&Core, Piece, Environment) -> Value,
    rewrite: fn(&Rewriting, Piece, u32) -> Term,
    #[allow(dead_code, reason = "offered to the features through `parts`")]
    parts: fn(&Core, Piece, &mut Vec<(Term, u32)>),
}

/// What the engine does with the values of a kind.
#[derive(Clone, Copy)]
struct ValueKind {
    force: fn(&Core, Value) -> Value,
    quote: fn(&Core, Piece, u32) -> Term,
    parts: fn(&Core, Piece, Value, &mut Vec<Value>),
    alike: fn(&Core, Piece, Piece) -> bool,
    used: fn(&Core, Piece) -> Option<Value>,
}

struct Kind {
    name: &'static str,
    store: Box<dyn Any>,
    term: Option<TermKind>,
    value: Option<ValueKind>,
}

#[derive(Default)]
struct Kinds {
    list: Vec<Kind>,
}

impl Kinds {
    /// The kind of a type of piece, by its number: its store is made the
    /// first time.
    fn kind<C: 'static>(&mut self, kind: u16, name: &'static str) -> u16 {
        while self.list.len() <= kind as usize {
            self.list.push(Kind { name: "", store: Box::new(()), term: None, value: None });
        }
        let slot = &mut self.list[kind as usize];
        if slot.store.downcast_ref::<Store<C>>().is_none() {
            *slot = Kind { name, store: Box::new(Store::<C> { items: Vec::new(), found: Map::default() }), term: None, value: None };
        }
        kind
    }
    fn store<C: 'static>(&mut self, kind: u16) -> &mut Store<C> {
        self.list[kind as usize].store.downcast_mut().expect("a kind keeps the pieces of one type")
    }
}

struct Environments {
    entries: Vec<(Environment, Value)>,
    found: Map<(Environment, Value), Environment>,
}

#[derive(Default)]
struct Cells {
    content: Vec<Option<Value>>,
    depth: Vec<u32>,
    /// The cells filled, in order: what `attempt` empties again.
    filled: Vec<Cell>,
    /// The greatest depth a cell was made at.
    deepest: u32,
}

type StepRun = Box<dyn Fn(&Core, &dyn Any, Value) -> Value>;

/// What a run shares: the pieces, the cells, the values kept and the
/// rules.
pub struct Core {
    kinds: RefCell<Kinds>,
    environments: RefCell<Environments>,
    cells: RefCell<Cells>,
    values: RefCell<Map<(Term, Environment), Value>>,
    values_since: RefCell<Vec<(Term, Environment)>>,
    spare: RefCell<Vec<Vec<Value>>>,
    /// How a use of a kind steps, by the kind of what it uses.
    steps: Vec<Vec<Option<StepRun>>>,
    scopes: RefCell<Map<TypeId, Box<dyn Any>>>,
    attempts: Flag<u32>,
    open: Flag<u32>,
    asked: Flag<u64>,
}

impl Core {
    fn new() -> Core {
        let mut kinds = Kinds::default();
        kinds.kind::<Variable>(VARIABLE, "variable");
        kinds.kind::<Free>(FREE, "free variable");
        kinds.kind::<Reference>(REFERENCE, "reference");
        kinds.kind::<Waiting>(WAITING, "empty cell");
        let nothing = Value(Piece::new(FREE, 0, 0, false));
        Core {
            kinds: RefCell::new(kinds),
            environments: RefCell::new(Environments { entries: vec![(Environment::EMPTY, nothing)], found: Map::default() }),
            cells: RefCell::default(),
            values: RefCell::default(),
            values_since: RefCell::default(),
            spare: RefCell::default(),
            steps: Vec::new(),
            scopes: RefCell::default(),
            attempts: Flag::new(0),
            open: Flag::new(0),
            asked: Flag::new(0),
        }
    }

    fn read<C: Copy + 'static>(&self, piece: Piece) -> C {
        let kinds = self.kinds.borrow();
        let store: &Store<C> = kinds.list[piece.kind() as usize].store.downcast_ref().expect("a piece of another kind");
        store.items[piece.index() as usize]
    }

    fn name(&self, kind: u16) -> &'static str {
        if kind == ANY { "anything" } else { self.kinds.borrow().list[kind as usize].name }
    }

    fn term_kind(&self, kind: u16) -> TermKind {
        self.kinds.borrow().list[kind as usize].term.expect("a term of the kind was made")
    }

    fn value_kind(&self, kind: u16) -> ValueKind {
        self.kinds.borrow().list[kind as usize].value.expect("a value of the kind was made")
    }

    fn deeper(&self) -> Got<Deeper<'_>> {
        let open = self.open.get();
        if open >= LONGEST {
            return Err(Stop::TooDeep);
        }
        self.open.set(open + 1);
        self.asked.set(self.asked.get() + 1);
        Ok(Deeper(self))
    }

    fn borrowed(&self) -> Vec<Value> {
        self.spare.borrow_mut().pop().unwrap_or_default()
    }

    fn returned(&self, mut list: Vec<Value>) {
        list.clear();
        self.spare.borrow_mut().push(list);
    }
}

struct Deeper<'c>(&'c Core);

impl Drop for Deeper<'_> {
    fn drop(&mut self) {
        self.0.open.set(self.0.open.get() - 1);
    }
}

thread_local! {
    static RUNNING: Flag<*const Core> = const { Flag::new(std::ptr::null()) };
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
pub trait Makes: Phase + Handle {
    #[doc(hidden)]
    fn made<C: Shaped<Self> + Numbered>(core: &Core, construct: C) -> Self;
}

/// The piece of this shape. A value that is a use of what was made is
/// computed: no value is left with a step to take.
pub fn make<P: Makes, C: Shaped<P> + Numbered>(construct: C) -> P {
    P::made(core(), construct)
}

/// The piece that was written so.
pub fn write<W: Wrote + Numbered>(construct: W) -> Written {
    let mut kinds = core().kinds.borrow_mut();
    let kind = kinds.kind::<W>(W::KIND, W::NAME);
    let store = kinds.store::<W>(kind);
    if let Some(&piece) = store.found.get(&construct) {
        return Written(piece);
    }
    let piece = Piece::new(kind, store.items.len() as u32, 0, false);
    store.items.push(construct);
    store.found.insert(construct, piece);
    Written(piece)
}

struct TermReach(u32);

impl Parts<Term, Outline> for TermReach {
    fn piece(&mut self, piece: Term) -> Outline {
        self.0 = self.0.max(piece.0.reach());
        Outline
    }
    fn under(&mut self, body: Body) -> Outline {
        let reach = body.0.0.reach();
        self.0 = self.0.max(if reach == 0x7fff { reach } else { reach.saturating_sub(1) });
        Outline
    }
}

impl Makes for Term {
    fn made<C: Shaped<Term> + Numbered>(core: &Core, construct: C) -> Term {
        let mut kinds = core.kinds.borrow_mut();
        let kind = kinds.kind::<C>(C::KIND, C::NAME);
        kinds.list[kind as usize].term.get_or_insert(TermKind {
            evaluate: evaluate_shaped::<C>,
            rewrite: rewrite_shaped::<C>,
            parts: term_parts_shaped::<C>,
        });
        if let Some(&piece) = kinds.store::<C>(kind).found.get(&construct) {
            return Term(piece);
        }
        let mut reach = TermReach(0);
        construct.map::<Outline>(&mut reach);
        let store = kinds.store::<C>(kind);
        let piece = Piece::new(kind, store.items.len() as u32, reach.0, false);
        store.items.push(construct);
        store.found.insert(construct, piece);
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
}

impl Makes for Value {
    fn made<C: Shaped<Value> + Numbered>(core: &Core, construct: C) -> Value {
        let kind = {
            let mut kinds = core.kinds.borrow_mut();
            let kind = kinds.kind::<C>(C::KIND, C::NAME);
            kinds.list[kind as usize].value.get_or_insert(ValueKind {
                force: force_shaped::<C>,
                quote: quote_shaped::<C>,
                parts: parts_shaped::<C>,
                alike: alike_shaped::<C>,
                used: used_shaped::<C>,
            });
            if let Some(&piece) = kinds.store::<C>(kind).found.get(&construct) {
                return Value(piece);
            }
            kind
        };
        let mut measure = ValueReach { reach: 0, used: None };
        construct.map::<Outline>(&mut measure);
        let mut waits = false;
        if let Some(used) = measure.used {
            if let Some(step) = core.steps.get(kind as usize).and_then(|made| made.get(used.0.kind() as usize)).and_then(Option::as_ref) {
                return step(core, &construct, used);
            }
            waits = used.0.waits();
        }
        let mut kinds = core.kinds.borrow_mut();
        let store = kinds.store::<C>(kind);
        let piece = Piece::new(kind, store.items.len() as u32, measure.reach, waits);
        store.items.push(construct);
        store.found.insert(construct, piece);
        Value(piece)
    }
}

// ----------------------------------------------------------- environments

fn push(core: &Core, environment: Environment, value: Value) -> Environment {
    let mut all = core.environments.borrow_mut();
    if let Some(&found) = all.found.get(&(environment, value)) {
        return found;
    }
    let reach = environment.reach().max(value.0.reach());
    let made = Environment((reach as u64) << 32 | all.entries.len() as u64);
    all.entries.push((environment, value));
    all.found.insert((environment, value), made);
    made
}

fn lookup(core: &Core, environment: Environment, index: u32) -> Value {
    let all = core.environments.borrow();
    let mut at = environment;
    for _ in 0..index {
        at = all.entries[at.index()].0;
    }
    assert!(at.index() != 0, "a term is evaluated with its variables open");
    all.entries[at.index()].1
}

// ------------------------------------------------------------- the cells

/// An empty cell, made where `depth` variables are open.
pub fn cell(depth: u32) -> Cell {
    let mut cells = core().cells.borrow_mut();
    cells.content.push(None);
    cells.depth.push(depth);
    cells.deepest = cells.deepest.max(depth);
    Cell(cells.content.len() as u32 - 1)
}

/// Fills a cell. A cell is filled once.
pub fn fill(cell: Cell, value: Value) -> Got<()> {
    let mut cells = core().cells.borrow_mut();
    if cells.content[cell.0 as usize].is_some() {
        return Err(Stop::Wrong("the cell is filled already"));
    }
    cells.content[cell.0 as usize] = Some(value);
    cells.filled.push(cell);
    Ok(())
}

// ------------------------------------------------------------ evaluation

/// What a term comes to, with these values for its variables.
pub fn evaluate(term: Term, environment: Environment) -> Value {
    evaluate_in(core(), term, environment)
}

fn evaluate_in(core: &Core, term: Term, environment: Environment) -> Value {
    let piece = term.0;
    match piece.kind() {
        VARIABLE => lookup(core, environment, piece.index()),
        REFERENCE => {
            let content = core.cells.borrow().content[piece.index() as usize];
            content.unwrap_or_else(|| Value::waiting(core, Cell(piece.index())))
        }
        kind => {
            let environment = if piece.reach() == 0 { Environment::EMPTY } else { environment };
            if let Some(&value) = core.values.borrow().get(&(term, environment)) {
                return value;
            }
            let value = (core.term_kind(kind).evaluate)(core, piece, environment);
            core.values.borrow_mut().insert((term, environment), value);
            if core.attempts.get() > 0 {
                core.values_since.borrow_mut().push((term, environment));
            }
            value
        }
    }
}

struct Evaluating<'c> {
    core: &'c Core,
    environment: Environment,
}

impl Parts<Term, Value> for Evaluating<'_> {
    fn piece(&mut self, piece: Term) -> Value {
        evaluate_in(self.core, piece, self.environment)
    }
    fn under(&mut self, body: Body) -> Closure {
        let environment = if body.0.0.reach() <= 1 { Environment::EMPTY } else { self.environment };
        Closure { environment, body }
    }
}

fn evaluate_shaped<C: Shaped<Term>>(core: &Core, piece: Piece, environment: Environment) -> Value {
    let construct: C = core.read(piece);
    Value::made(core, construct.map::<Value>(&mut Evaluating { core, environment }))
}

/// The value with every cell filled since it was made read through, as
/// far as its head goes.
fn force(core: &Core, value: Value) -> Value {
    if !value.0.waits() {
        return value;
    }
    if value.0.kind() == WAITING {
        let content = core.cells.borrow().content[value.0.index() as usize];
        return match content {
            Some(content) => force(core, content),
            None => value,
        };
    }
    (core.value_kind(value.0.kind()).force)(core, value)
}

struct Forcing<'c> {
    core: &'c Core,
    moved: bool,
}

impl Parts<Value, Value> for Forcing<'_> {
    fn piece(&mut self, piece: Value) -> Value {
        piece
    }
    fn used(&mut self, piece: Value) -> Value {
        let forced = force(self.core, piece);
        self.moved |= forced != piece;
        forced
    }
    fn under(&mut self, closure: Closure) -> Closure {
        closure
    }
}

fn force_shaped<C: Shaped<Value>>(core: &Core, value: Value) -> Value {
    let construct: C = core.read(value.0);
    let mut forcing = Forcing { core, moved: false };
    let forced = construct.map::<Value>(&mut forcing);
    if forcing.moved { Value::made(core, forced) } else { value }
}

fn used_shaped<C: Shaped<Value>>(core: &Core, piece: Piece) -> Option<Value> {
    let construct: C = core.read(piece);
    let mut measure = ValueReach { reach: 0, used: None };
    construct.map::<Outline>(&mut measure);
    measure.used
}

fn blocker(core: &Core, value: Value) -> Option<Cell> {
    let value = force(core, value);
    if !value.0.waits() {
        return None;
    }
    if value.0.kind() == WAITING {
        return Some(Cell(value.0.index()));
    }
    (core.value_kind(value.0.kind()).used)(core, value.0).and_then(|used| blocker(core, used))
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
        kind => (core.value_kind(kind).quote)(core, value.0, depth),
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
}

fn quote_shaped<C: Shaped<Value>>(core: &Core, piece: Piece, depth: u32) -> Term {
    let construct: C = core.read(piece);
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
}

fn parts_shaped<C: Shaped<Value>>(core: &Core, piece: Piece, variable: Value, parts: &mut Vec<Value>) {
    let construct: C = core.read(piece);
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
}

fn alike_shaped<C: Shaped<Value>>(core: &Core, left: Piece, right: Piece) -> bool {
    let (left, right): (C, C) = (core.read(left), core.read(right));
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

/// A variable that neither side mentions, to open what the two bind.
pub fn fresh(left: impl Reaches, right: impl Reaches) -> Got<Value> {
    let level = left.reach().max(right.reach()).max(core().cells.borrow().deepest);
    if level >= DEEPEST { Err(Stop::TooDeep) } else { Ok(Value::free(level)) }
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
            (core.value_kind(kind).parts)(core, value.0, variable, &mut parts);
            let found = parts.iter().any(|&part| mentions_in(core, part, cell));
            core.returned(parts);
            found
        }
    }
}

/// A term written again with each cell it reads as `to` says, where it
/// says; `to` is told how many variables are open at the reference. A
/// part drawn once is written again once for each depth it stands at.
pub fn rewrite(term: Term, depth: u32, to: &dyn Fn(Cell, u32) -> Option<Term>) -> Term {
    Rewriting { core: core(), to, written: RefCell::default() }.term(term, depth)
}

/// A term written again with each reference as `to` says, where it says;
/// `to` is told how many variables are open at the reference. A part
/// drawn once is written again once for each depth it stands at.
struct Rewriting<'c> {
    core: &'c Core,
    to: &'c dyn Fn(Cell, u32) -> Option<Term>,
    written: RefCell<Map<(Term, u32), Term>>,
}

impl Rewriting<'_> {
    fn term(&self, term: Term, depth: u32) -> Term {
        match term.0.kind() {
            VARIABLE => term,
            REFERENCE => (self.to)(Cell(term.0.index()), depth).unwrap_or(term),
            kind => {
                if let Some(&written) = self.written.borrow().get(&(term, depth)) {
                    return written;
                }
                let written = (self.core.term_kind(kind).rewrite)(self, term.0, depth);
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
}

struct TermListing<'l>(&'l mut Vec<(Term, u32)>);

impl Parts<Term, Outline> for TermListing<'_> {
    fn piece(&mut self, piece: Term) -> Outline {
        self.0.push((piece, 0));
        Outline
    }
    fn under(&mut self, body: Body) -> Outline {
        self.0.push((body.0, 1));
        Outline
    }
}

fn term_parts_shaped<C: Shaped<Term>>(core: &Core, piece: Piece, parts: &mut Vec<(Term, u32)>) {
    let construct: C = core.read(piece);
    construct.map::<Outline>(&mut TermListing(parts));
}

fn rewrite_shaped<C: Shaped<Term>>(rewriting: &Rewriting, piece: Piece, depth: u32) -> Term {
    let construct: C = rewriting.core.read(piece);
    Term::made(rewriting.core, construct.map::<Term>(&mut RewritingAt { rewriting, depth }))
}

// ---------------------------------------------------------------- answers

/// Why a question has no answer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stop {
    /// The law refuses.
    Wrong(&'static str),
    /// The answer waits for a cell to be filled.
    Waits(Cell),
    /// No rule answers the question for this kind of piece.
    NoRule { question: &'static str, about: &'static str },
    /// A limit of the engine was reached.
    TooDeep,
}

pub type Got<T> = Result<T, Stop>;

// -------------------------------------------------------------- the scopes

/// The open variables, each with what is known of it: kept once for each
/// list of entries, so equal scopes are one handle and a question that
/// holds its scope is remembered by it. A scope is never changed: binding
/// a variable is a new scope one longer.
pub struct Scope<E: 'static>(*const ScopeNode<E>);

struct ScopeNode<E> {
    entries: Box<[E]>,
    environment: Environment,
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

/// The scopes of one kind of entry, each kept once.
struct Scopes<E> {
    nodes: Vec<Box<ScopeNode<E>>>,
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
        self.node().map_or(0, |node| node.entries.len() as u32)
    }

    /// The value of each open variable.
    pub fn environment(self) -> Environment {
        self.node().map_or(Environment::EMPTY, |node| node.environment)
    }

    /// What is known of a variable, counted from the innermost.
    pub fn entry(self, index: u32) -> Option<E> {
        let entries = &self.node()?.entries;
        let at = entries.len().checked_sub(1 + index as usize)?;
        Some(entries[at])
    }

    /// What is known of each open variable, the outermost first.
    pub fn entries(&self) -> &[E] {
        self.node().map_or(&[], |node| &node.entries)
    }

    /// The scope with one more variable, known so, and the variable.
    pub fn bind(self, entry: E) -> Got<(Scope<E>, Value)> {
        let core = core();
        let depth = self.depth();
        if depth >= DEEPEST {
            return Err(Stop::TooDeep);
        }
        let variable = Value::free(depth);
        let mut all = core.scopes.borrow_mut();
        let scopes: &mut Scopes<E> = all
            .entry(TypeId::of::<E>())
            .or_insert_with(|| Box::new(Scopes::<E> { nodes: Vec::new(), found: Map::default() }))
            .downcast_mut()
            .expect("the scopes of one kind of entry");
        if let Some(&node) = scopes.found.get(&(self.0 as usize, entry)) {
            return Ok((Scope(node), variable));
        }
        let entries: Box<[E]> = self.entries().iter().copied().chain([entry]).collect();
        let node = Box::new(ScopeNode { entries, environment: push(core, self.environment(), variable) });
        let pointer: *const ScopeNode<E> = &*node;
        scopes.nodes.push(node);
        scopes.found.insert((self.0 as usize, entry), pointer);
        Ok((Scope(pointer), variable))
    }
}

impl<E: Copy + Eq + Hash + 'static> Reaches for Scope<E> {
    fn reach(&self) -> u32 {
        self.depth()
    }
}

// -------------------------------------------------------------- the states

/// What the engine does with a state, whatever the state is: mark it, and
/// take it back to a mark. Only the engine's containers have it, and only
/// the engine calls it.
mod container {
    use std::any::Any;
    pub trait Container: Any {
        fn mark(&self) -> usize;
        fn back(&mut self, mark: usize);
        fn as_any(&mut self) -> &mut dyn Any;
    }
}

use container::Container;

/// A state a feature keeps: one of the engine's containers, so a try that
/// fails takes it back whatever it is for.
pub trait State: Container + Default {}

/// A list that only grows.
pub struct List<T> {
    items: Vec<T>,
}

impl<T> Default for List<T> {
    fn default() -> Self {
        List { items: Vec::new() }
    }
}

impl<T> List<T> {
    pub fn push(&mut self, item: T) {
        self.items.push(item);
    }
    /// Where the list stands.
    pub fn place(&self) -> usize {
        self.items.len()
    }
    pub fn last(&self) -> Option<&T> {
        self.items.last()
    }
}

impl<T: 'static> Container for List<T> {
    fn mark(&self) -> usize {
        self.items.len()
    }
    fn back(&mut self, mark: usize) {
        self.items.truncate(mark);
    }
    fn as_any(&mut self) -> &mut dyn Any {
        self
    }
}

impl<T: 'static> State for List<T> {}

/// A table that only grows: a key is added once, with its value, and
/// never changed.
pub struct Table<K, V> {
    found: Map<K, V>,
    order: Vec<K>,
}

impl<K, V> Default for Table<K, V> {
    fn default() -> Self {
        Table { found: Map::default(), order: Vec::new() }
    }
}

impl<K: Clone + Eq + Hash, V> Table<K, V> {
    /// Adds a key, where it is not in the table. Whether it was added.
    pub fn add(&mut self, key: K, value: V) -> bool {
        if self.found.contains_key(&key) {
            return false;
        }
        self.found.insert(key.clone(), value);
        self.order.push(key);
        true
    }
    pub fn get(&self, key: &K) -> Option<&V> {
        self.found.get(key)
    }
    pub fn contains(&self, key: &K) -> bool {
        self.found.contains_key(key)
    }
    /// Where the table stands.
    pub fn place(&self) -> usize {
        self.order.len()
    }
    /// The keys added since a place.
    pub fn since(&self, place: usize) -> &[K] {
        &self.order[place..]
    }
}

impl<K: Clone + Eq + Hash + 'static, V: 'static> Container for Table<K, V> {
    fn mark(&self) -> usize {
        self.order.len()
    }
    fn back(&mut self, mark: usize) {
        for key in self.order.drain(mark..) {
            self.found.remove(&key);
        }
    }
    fn as_any(&mut self) -> &mut dyn Any {
        self
    }
}

impl<K: Clone + Eq + Hash + 'static, V: 'static> State for Table<K, V> {}

// ---------------------------------------------------------- the questions

/// What a question is asked about: one piece, or two values compared.
pub trait Subject: Copy + Eq + Hash + 'static {
    /// The kind of the piece, or of the left of two.
    #[doc(hidden)]
    fn kind(self) -> u16;
    /// The subject with every cell filled since it was made read through.
    #[doc(hidden)]
    fn forced(self, core: &Core) -> Self;
}

impl Subject for Term {
    fn kind(self) -> u16 {
        self.0.kind()
    }
    fn forced(self, _: &Core) -> Term {
        self
    }
}

impl Subject for Written {
    fn kind(self) -> u16 {
        self.0.kind()
    }
    fn forced(self, _: &Core) -> Written {
        self
    }
}

impl Subject for Value {
    fn kind(self) -> u16 {
        self.0.kind()
    }
    fn forced(self, core: &Core) -> Value {
        force(core, self)
    }
}

impl Subject for (Value, Value) {
    fn kind(self) -> u16 {
        self.0.0.kind()
    }
    fn forced(self, core: &Core) -> (Value, Value) {
        (force(core, self.0), force(core, self.1))
    }
}

/// The kind of the right of two values.
pub fn right_kind(subject: (Value, Value)) -> u16 {
    subject.1.0.kind()
}

/// A question a feature asks: a plain struct and its answer.
pub trait Question: Clone + Eq + Hash + 'static {
    /// What the question is about; a rule is chosen by its kind.
    type Subject: Subject;
    type Answer: Clone + 'static;
    /// What a rule does, as a verb: `two rules type a ...`.
    const VERB: &'static str;
    fn subject(&self) -> Self::Subject;
    /// The same question with nothing around it that does not decide the
    /// answer: what it is remembered by.
    fn alone(self) -> Self {
        self
    }
    /// Whether its answer is remembered: where nothing but the question
    /// decides it, and remembering pays.
    fn kept(&self) -> bool {
        true
    }
}

/// What a question does in a language beyond its rules: what every answer
/// passes, whichever rule gave it, and the answer where no rule names the
/// kind. The question's file says it once.
pub trait Asked<L: Language>: Question {
    fn answered(&self, answer: &Self::Answer, context: &mut Context<L>) -> Got<()> {
        let _ = (answer, context);
        Ok(())
    }
    fn otherwise(self, context: &mut Context<L>) -> Got<Self::Answer>;
}

/// A language that can answer a question: the listing writes it.
pub trait Asks<Q: Question>: Language {
    fn ask(context: &mut Context<Self>, question: Q) -> Got<Q::Answer>;
}

/// A rule: what a feature answers to a question for a piece of the kind
/// `N` names, or for any piece where `N` is the handle itself.
pub trait Answers<Q: Question, N, L: Language> {
    fn answer(question: Q, node: N, context: &mut Context<L>) -> Got<Q::Answer>;
}

/// A rule about two values chosen by the kind of the left one: it looks
/// at the right one itself, and leaves the pair to another rule where it
/// has nothing to say of it.
pub trait AnswersLeft<Q: Question, N, L: Language> {
    fn answer_left(question: Q, left: N, right: Value, context: &mut Context<L>) -> Option<Got<Q::Answer>>;
}

/// The same, chosen by the kind of the right one, asked where no rule of
/// the left one answered.
pub trait AnswersRight<Q: Question, N, L: Language> {
    fn answer_right(question: Q, left: Value, right: N, context: &mut Context<L>) -> Option<Got<Q::Answer>>;
}

/// What a feature finds of a piece of kind `N` beside the answer of the
/// language's host question about it, from what it found of the parts.
pub trait Finds<N, L: Language>: Finding {
    fn find(question: &L::Host, node: N, answer: &<L::Host as Question>::Answer, parts: &Beneath<L, Self::Found>, context: &mut Context<L>)
    -> Self::Found;
}

/// A feature that finds something of every piece beside the host's answers.
pub trait Finding {
    type Found: Copy + Default + PartialEq + 'static;
}

/// A feature's check of a whole node: it may ask anything, and says what
/// it found, or refuses.
pub trait Checks<L: Language> {
    fn check(node: Term, context: &mut Context<L>) -> Got<Option<String>>;
}

// ------------------------------------------------------------- the probes

/// A probe that calls a feature's function where the feature has one for
/// the kind, and gives nothing where it has none. Only what the listing
/// expands to uses it, with every type concrete.
///
/// Method resolution looks first at `&Probe` and only then at `Probe`.
/// The traits named `Speaks…` are for `&Probe` and hold only where the
/// feature has the function; those named `Silent…` are for `Probe` and
/// hold always, giving nothing. So a call on `&&Probe` reaches the
/// feature's function where it exists and nothing where it does not,
/// decided when the program is compiled. The two give the same types, so
/// no wrong choice compiles; and it spares the worse failure, a function
/// written and never run because someone forgot to list it.
pub struct Probe<F, Q, N, L>(PhantomData<(F, Q, N, L)>);

impl<F, Q, N, L> Probe<F, Q, N, L> {
    #[inline(always)]
    pub fn new() -> Self {
        Probe(PhantomData)
    }
}

pub trait SpeaksAnswer<Q: Question, N, L: Language> {
    fn answer(&self, question: Q, node: N, context: &mut Context<L>) -> Option<Got<Q::Answer>>;
    fn speaks(&self) -> bool;
}
impl<F: Answers<Q, N, L>, Q: Question, N, L: Language> SpeaksAnswer<Q, N, L> for &Probe<F, Q, N, L> {
    #[inline(always)]
    fn answer(&self, question: Q, node: N, context: &mut Context<L>) -> Option<Got<Q::Answer>> {
        Some(F::answer(question, node, context))
    }
    fn speaks(&self) -> bool {
        true
    }
}
pub trait SilentAnswer<Q: Question, N, L: Language> {
    fn answer(&self, question: Q, node: N, context: &mut Context<L>) -> Option<Got<Q::Answer>>;
    fn speaks(&self) -> bool;
}
impl<F, Q: Question, N, L: Language> SilentAnswer<Q, N, L> for Probe<F, Q, N, L> {
    #[inline(always)]
    fn answer(&self, _: Q, _: N, _: &mut Context<L>) -> Option<Got<Q::Answer>> {
        None
    }
    fn speaks(&self) -> bool {
        false
    }
}

pub trait SpeaksLeft<Q: Question, N, L: Language> {
    fn answer_left(&self, question: Q, left: N, right: Value, context: &mut Context<L>) -> Option<Got<Q::Answer>>;
}
impl<F: AnswersLeft<Q, N, L>, Q: Question, N, L: Language> SpeaksLeft<Q, N, L> for &Probe<F, Q, N, L> {
    #[inline(always)]
    fn answer_left(&self, question: Q, left: N, right: Value, context: &mut Context<L>) -> Option<Got<Q::Answer>> {
        F::answer_left(question, left, right, context)
    }
}
pub trait SilentLeft<Q: Question, N, L: Language> {
    fn answer_left(&self, question: Q, left: N, right: Value, context: &mut Context<L>) -> Option<Got<Q::Answer>>;
}
impl<F, Q: Question, N, L: Language> SilentLeft<Q, N, L> for Probe<F, Q, N, L> {
    #[inline(always)]
    fn answer_left(&self, _: Q, _: N, _: Value, _: &mut Context<L>) -> Option<Got<Q::Answer>> {
        None
    }
}

pub trait SpeaksRight<Q: Question, N, L: Language> {
    fn answer_right(&self, question: Q, left: Value, right: N, context: &mut Context<L>) -> Option<Got<Q::Answer>>;
}
impl<F: AnswersRight<Q, N, L>, Q: Question, N, L: Language> SpeaksRight<Q, N, L> for &Probe<F, Q, N, L> {
    #[inline(always)]
    fn answer_right(&self, question: Q, left: Value, right: N, context: &mut Context<L>) -> Option<Got<Q::Answer>> {
        F::answer_right(question, left, right, context)
    }
}
pub trait SilentRight<Q: Question, N, L: Language> {
    fn answer_right(&self, question: Q, left: Value, right: N, context: &mut Context<L>) -> Option<Got<Q::Answer>>;
}
impl<F, Q: Question, N, L: Language> SilentRight<Q, N, L> for Probe<F, Q, N, L> {
    #[inline(always)]
    fn answer_right(&self, _: Q, _: Value, _: N, _: &mut Context<L>) -> Option<Got<Q::Answer>> {
        None
    }
}

pub trait SpeaksFind<N, L: Language, Found> {
    fn find(&self, question: &L::Host, node: N, answer: &<L::Host as Question>::Answer, parts: &Beneath<L, Found>, context: &mut Context<L>)
    -> Found;
}
impl<F: Finds<N, L>, N, L: Language> SpeaksFind<N, L, F::Found> for &Probe<F, (), N, L> {
    #[inline(always)]
    fn find(&self, question: &L::Host, node: N, answer: &<L::Host as Question>::Answer, parts: &Beneath<L, F::Found>, context: &mut Context<L>)
    -> F::Found {
        F::find(question, node, answer, parts, context)
    }
}
pub trait SilentFind<N, L: Language, Found> {
    fn find(&self, question: &L::Host, node: N, answer: &<L::Host as Question>::Answer, parts: &Beneath<L, Found>, context: &mut Context<L>)
    -> Found;
}
impl<F: Finding, N, L: Language> SilentFind<N, L, F::Found> for Probe<F, (), N, L> {
    #[inline(always)]
    fn find(&self, _: &L::Host, _: N, _: &<L::Host as Question>::Answer, _: &Beneath<L, F::Found>, _: &mut Context<L>) -> F::Found {
        F::Found::default()
    }
}

pub trait SpeaksCheck<L: Language> {
    fn check(&self, node: Term, context: &mut Context<L>) -> Got<Option<String>>;
}
impl<F: Checks<L>, L: Language> SpeaksCheck<L> for &Probe<F, (), (), L> {
    #[inline(always)]
    fn check(&self, node: Term, context: &mut Context<L>) -> Got<Option<String>> {
        F::check(node, context)
    }
}
pub trait SilentCheck<L: Language> {
    fn check(&self, node: Term, context: &mut Context<L>) -> Got<Option<String>>;
}
impl<F, L: Language> SilentCheck<L> for Probe<F, (), (), L> {
    #[inline(always)]
    fn check(&self, _: Term, _: &mut Context<L>) -> Got<Option<String>> {
        Ok(None)
    }
}

// ------------------------------------------------------------ the language

/// A language, as the listing composes it from its features: the question
/// whose answers carry what the features find, what they find, and how
/// many questions it remembers answers of.
pub trait Language: Sized + 'static {
    /// The question that walks the pieces: typing.
    type Host: Question;
    /// What every finding finds of a piece, side by side.
    type Found: Copy + Default + PartialEq + 'static;
    const QUESTIONS: usize;
    /// What the features find of a piece the host answered, from what they
    /// found of its parts.
    fn find(question: &Self::Host, answer: &<Self::Host as Question>::Answer, begun: usize, context: &mut Context<Self>) -> Self::Found;
    /// Every check of every feature, of a whole node, in the order listed.
    fn checks(node: Term, context: &mut Context<Self>) -> Got<Vec<String>>;
    /// Two features that answer one question for one kind.
    fn faults() -> Vec<String>;
}

/// What the parts of a piece were found while the host answered it: the
/// question asked of each, its answer, and what one feature found.
pub struct Beneath<'b, L: Language, F> {
    entries: &'b [(L::Host, <L::Host as Question>::Answer, L::Found)],
    get: fn(&L::Found) -> F,
}

impl<'b, L: Language, F> Beneath<'b, L, F> {
    /// The parts held apart from the context, as one feature sees them.
    pub fn new(entries: &'b [(L::Host, <L::Host as Question>::Answer, L::Found)], get: fn(&L::Found) -> F) -> Self {
        Beneath { entries, get }
    }
    /// The first part asked so, its answer and what was found of it.
    pub fn of(&self, asked: impl Fn(&L::Host) -> bool) -> Option<(&<L::Host as Question>::Answer, F)> {
        self.entries.iter().find(|(question, _, _)| asked(question)).map(|(_, answer, found)| (answer, (self.get)(found)))
    }
}

// ------------------------------------------------------------ conditions

/// What answers required, kept once and shared by every answer that rests
/// on it.
struct Conditions {
    items: Vec<Rc<dyn Any>>,
    parts: Vec<Rc<Conditions>>,
}

// ------------------------------------------------------------- the context

/// The answers of one question remembered in a context.
struct Remembered<Q: Question, F> {
    answers: Table<Q, (Q::Answer, Option<Rc<Conditions>>, F)>,
}

impl<Q: Question, F: 'static> Container for Remembered<Q, F> {
    fn mark(&self) -> usize {
        self.answers.mark()
    }
    fn back(&mut self, mark: usize) {
        self.answers.back(mark);
    }
    fn as_any(&mut self) -> &mut dyn Any {
        self
    }
}

/// Where a language's questions are asked: the answers it remembers, the
/// states its features keep, what the answer being found required, and
/// what was found of the parts of the pieces being answered.
pub struct Context<L: Language> {
    remembered: Vec<Option<Box<dyn Container>>>,
    states: Vec<(TypeId, Box<dyn Container>)>,
    items: Vec<Rc<dyn Any>>,
    parts: Vec<Rc<Conditions>>,
    found: Vec<(L::Host, <L::Host as Question>::Answer, L::Found)>,
}

impl<L: Language> Default for Context<L> {
    fn default() -> Self {
        Context {
            remembered: (0..L::QUESTIONS).map(|_| None).collect(),
            states: Vec::new(),
            items: Vec::new(),
            parts: Vec::new(),
            found: Vec::new(),
        }
    }
}

impl<L: Language> Context<L> {
    pub fn new() -> Context<L> {
        Context::default()
    }

    /// Asks a question in this language.
    #[inline(always)]
    pub fn ask<Q: Question>(&mut self, question: Q) -> Got<Q::Answer>
    where
        L: Asks<Q>,
    {
        L::ask(self, question)
    }

    /// Requires a condition of the answer being found: it goes with the
    /// answer to whoever asked, and to whoever is given the answer again.
    pub fn require<C: 'static>(&mut self, condition: C) {
        self.items.push(Rc::new(condition));
    }

    /// What the answers found inside `gather` required, of one type, in
    /// the order required, each kept part once.
    pub fn gather<T, C: Clone + 'static>(&mut self, inside: impl FnOnce(&mut Context<L>) -> Got<T>) -> Got<(T, Vec<C>)> {
        let marks = (self.items.len(), self.parts.len());
        let answer = inside(self);
        let items: Vec<Rc<dyn Any>> = self.items.drain(marks.0..).collect();
        let parts: Vec<Rc<Conditions>> = self.parts.drain(marks.1..).collect();
        let answer = answer?;
        let mut found = Vec::new();
        let mut seen: Map<*const Conditions, ()> = Map::default();
        let take = |items: &[Rc<dyn Any>], found: &mut Vec<C>| found.extend(items.iter().filter_map(|item| item.downcast_ref::<C>()).cloned());
        take(&items, &mut found);
        let mut work: Vec<std::slice::Iter<Rc<Conditions>>> = vec![parts.iter()];
        while let Some(next) = work.last_mut() {
            match next.next() {
                None => {
                    work.pop();
                }
                Some(part) => {
                    if seen.insert(Rc::as_ptr(part), ()).is_none() {
                        take(&part.items, &mut found);
                        work.push(part.parts.iter());
                    }
                }
            }
        }
        Ok((answer, found))
    }

    /// What the features found beside the host's answer to a question asked
    /// last.
    pub fn found(&self, question: &L::Host) -> Option<L::Found> {
        let question = question.clone().alone();
        self.found.iter().rev().find(|(asked, _, _)| *asked == question).map(|(_, _, found)| *found)
    }

    /// The state of this type the features keep in this context.
    pub fn state<S: State>(&mut self) -> &mut S {
        let at = match self.states.iter().position(|(of, _)| *of == TypeId::of::<S>()) {
            Some(at) => at,
            None => {
                self.states.push((TypeId::of::<S>(), Box::new(S::default())));
                self.states.len() - 1
            }
        };
        self.states[at].1.as_any().downcast_mut().expect("a state of one type")
    }

    /// Runs `inside`, and where it has no answer takes back all it did:
    /// the cells it filled, the answers remembered since, every state, and
    /// what it required and found.
    pub fn attempt<T, E>(&mut self, inside: impl FnOnce(&mut Context<L>) -> Result<T, E>) -> Result<T, E> {
        let core = core();
        let tried = core.begin();
        let remembered: Vec<usize> = self.remembered.iter().map(|held| held.as_ref().map_or(0, |held| held.mark())).collect();
        let states: Vec<usize> = self.states.iter().map(|(_, state)| state.mark()).collect();
        let marks = (self.items.len(), self.parts.len(), self.found.len());
        let answer = inside(self);
        if answer.is_err() {
            for (held, mark) in self.remembered.iter_mut().zip(remembered) {
                if let Some(held) = held {
                    held.back(mark);
                }
            }
            self.states.truncate(states.len());
            for ((_, state), mark) in self.states.iter_mut().zip(states) {
                state.back(mark);
            }
            self.items.truncate(marks.0);
            self.parts.truncate(marks.1);
            self.found.truncate(marks.2);
        }
        core.end(tried, answer.is_err());
        answer
    }

    /// Checks a whole node with every check of the language, in the order
    /// the features are listed. Where one refuses, nothing of the node is
    /// left.
    pub fn check(&mut self, node: Term) -> Got<Vec<String>> {
        let marks = (self.items.len(), self.parts.len(), self.found.len());
        let checked = self.attempt(|context| L::checks(node, context));
        self.items.truncate(marks.0);
        self.parts.truncate(marks.1);
        self.found.truncate(marks.2);
        checked
    }
}

/// What the listing calls for each question: an answer remembered is given
/// again with what it required and found; otherwise `rule` answers, every
/// answer passes what the question says of all answers, what it required
/// goes up, what the features found is found, and the answer is
/// remembered where the question says so.
#[inline(always)]
pub fn answering<L: Language, Q: Asked<L>, C: Carries<L, Q>>(
    context: &mut Context<L>,
    question: Q,
    slot: usize,
    rule: impl FnOnce(&mut Context<L>, Q, Q::Subject) -> Got<Q::Answer>,
) -> Got<Q::Answer> {
    let core = core();
    let question = question.alone();
    let _open = core.deeper()?;
    let kept = question.kept();
    if kept {
        let held = context.remembered[slot].get_or_insert_with(|| Box::new(Remembered::<Q, L::Found> { answers: Table::default() }));
        let table: &mut Remembered<Q, L::Found> = held.as_any().downcast_mut().expect("the answers of one question");
        if let Some((answer, conditions, found)) = table.answers.get(&question) {
            let (answer, conditions, found) = (answer.clone(), conditions.clone(), *found);
            if let Some(conditions) = conditions {
                context.parts.push(conditions);
            }
            C::again(context, &question, &answer, found);
            return Ok(answer);
        }
    }
    let marks = (context.items.len(), context.parts.len(), context.found.len());
    let subject = question.subject().forced(core);
    let answer = rule(context, question.clone(), subject).and_then(|answer| question.answered(&answer, context).map(|()| answer));
    let items: Vec<Rc<dyn Any>> = if context.items.len() > marks.0 { context.items.drain(marks.0..).collect() } else { Vec::new() };
    let parts: Vec<Rc<Conditions>> = if context.parts.len() > marks.1 { context.parts.drain(marks.1..).collect() } else { Vec::new() };
    let answer = match answer {
        Ok(answer) => answer,
        Err(stop) => {
            context.found.truncate(marks.2);
            return Err(stop);
        }
    };
    let conditions = match (items.is_empty(), parts.len()) {
        (true, 0) => None,
        (true, 1) => parts.into_iter().next(),
        _ => Some(Rc::new(Conditions { items, parts })),
    };
    if let Some(conditions) = &conditions {
        context.parts.push(conditions.clone());
    }
    let found = C::found(context, &question, &answer, marks.2);
    if kept {
        let held = context.remembered[slot].as_mut().expect("the answers of the question");
        let table: &mut Remembered<Q, L::Found> = held.as_any().downcast_mut().expect("the answers of one question");
        table.answers.add(question, (answer.clone(), conditions, found));
    }
    Ok(answer)
}

/// How a question's answers carry what the features find: the host's do,
/// any other's do not. The listing names which.
pub trait Carries<L: Language, Q: Question> {
    fn again(context: &mut Context<L>, question: &Q, answer: &Q::Answer, found: L::Found);
    fn found(context: &mut Context<L>, question: &Q, answer: &Q::Answer, begun: usize) -> L::Found;
}

/// A question whose answers carry nothing.
pub struct Plain;

impl<L: Language, Q: Question> Carries<L, Q> for Plain {
    #[inline(always)]
    fn again(_: &mut Context<L>, _: &Q, _: &Q::Answer, _: L::Found) {}
    #[inline(always)]
    fn found(_: &mut Context<L>, _: &Q, _: &Q::Answer, _: usize) -> L::Found {
        L::Found::default()
    }
}

/// The host: what the features found of the parts is read, and what they
/// find of the piece is put where its own asker reads it.
pub struct Hosting;

impl<L: Language> Carries<L, L::Host> for Hosting {
    #[inline(always)]
    fn again(context: &mut Context<L>, question: &L::Host, answer: &<L::Host as Question>::Answer, found: L::Found) {
        context.found.push((question.clone(), answer.clone(), found));
    }
    #[inline(always)]
    fn found(context: &mut Context<L>, question: &L::Host, answer: &<L::Host as Question>::Answer, begun: usize) -> L::Found {
        let found = L::find(question, answer, begun, context);
        context.found.truncate(begun);
        context.found.push((question.clone(), answer.clone(), found));
        found
    }
}

/// The parts found, taken out of the context while a finding runs, and put
/// back after.
pub fn found_since<L: Language>(context: &mut Context<L>) -> Vec<(L::Host, <L::Host as Question>::Answer, L::Found)> {
    std::mem::take(&mut context.found)
}

pub fn found_back<L: Language>(context: &mut Context<L>, found: Vec<(L::Host, <L::Host as Question>::Answer, L::Found)>) {
    context.found = found;
}

/// Where the engine is when a try begins.
struct Tried {
    filled: usize,
    values: usize,
}

impl Core {
    fn begin(&self) -> Tried {
        self.attempts.set(self.attempts.get() + 1);
        Tried { filled: self.cells.borrow().filled.len(), values: self.values_since.borrow().len() }
    }

    /// Ends a try, and where it failed empties the cells it filled and
    /// drops the values it kept.
    fn end(&self, tried: Tried, failed: bool) {
        self.attempts.set(self.attempts.get() - 1);
        if failed {
            let mut cells = self.cells.borrow_mut();
            while cells.filled.len() > tried.filled {
                let cell = cells.filled.pop().expect("a cell filled since");
                cells.content[cell.0 as usize] = None;
            }
            let mut since = self.values_since.borrow_mut();
            let mut kept = self.values.borrow_mut();
            for key in since.drain(tried.values..) {
                kept.remove(&key);
            }
        }
        if self.attempts.get() == 0 {
            self.values_since.borrow_mut().clear();
        }
    }
}

/// The name of a kind, for what the engine says.
pub fn kind_name(kind: u16) -> &'static str {
    core().name(kind)
}


// --------------------------------------------------------------- the parts

/// The parts of a term, each with how many more variables are open at it:
/// for a question that goes down a kind it does not name.
#[allow(dead_code, reason = "offered to the features")]
pub fn parts(term: Term) -> Vec<(Term, u32)> {
    let core = core();
    let mut parts = Vec::new();
    if !matches!(term.0.kind(), VARIABLE | REFERENCE) {
        (core.term_kind(term.0.kind()).parts)(core, term.0, &mut parts);
    }
    parts
}

/// Two values no rule compares: the same kind of piece with the same
/// data, whose parts `compare` finds the same.
pub fn alike(left: Value, right: Value, mut compare: impl FnMut(Value, Value) -> Got<()>) -> Got<()> {
    let core = core();
    let (left, right) = (force(core, left), force(core, right));
    if left == right {
        return Ok(());
    }
    let kind = left.0.kind();
    let differ = |core: &Core| match blocker(core, left).or_else(|| blocker(core, right)) {
        Some(cell) => Stop::Waits(cell),
        None => Stop::Wrong("the two are different"),
    };
    if kind != right.0.kind() || kind == FREE || kind == WAITING {
        return Err(differ(core));
    }
    let of_kind = core.value_kind(kind);
    if !(of_kind.alike)(core, left.0, right.0) {
        return Err(differ(core));
    }
    let variable = fresh(left, right)?;
    let (mut lefts, mut rights) = (core.borrowed(), core.borrowed());
    (of_kind.parts)(core, left.0, variable, &mut lefts);
    (of_kind.parts)(core, right.0, variable, &mut rights);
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

// ---------------------------------------------------------------- computing

/// What a use comes to, once what it uses was made.
#[derive(Clone, Copy)]
pub struct Step<U, M> {
    pub use_of: U,
    pub made: M,
}

/// A rule of computing: it reads no state, only the pieces.
pub struct StepRule {
    kinds: fn(&Core) -> (u16, Option<u16>),
    run: StepRun,
}

impl<U: Shaped<Value> + Numbered, M: Pattern<Value>> Step<U, M> {
    pub fn rule(function: fn(Step<U, M>) -> Value) -> StepRule {
        StepRule {
            kinds: |core| {
                let use_of = core.kinds.borrow_mut().kind::<U>(U::KIND, U::NAME);
                (use_of, M::kind(core))
            },
            run: Box::new(move |core, use_of, made| {
                let use_of = *use_of.downcast_ref::<U>().expect("the use the rule is of");
                function(Step { use_of, made: M::read(core, made) })
            }),
        }
    }
}

// -------------------------------------------------------------- the engine

/// What was wrong with the rules an engine was to be built with.
#[derive(Debug)]
pub struct Faults(pub Vec<String>);

/// The pieces and how they compute. The languages are composed when the
/// program is compiled; the engine is given how each use steps.
pub struct Engine {
    core: Box<Core>,
}

impl Engine {
    /// An engine that computes by these rules. Two rules for one use of
    /// one made kind are refused, and so is one that names no made kind.
    pub fn new(steps: Vec<StepRule>) -> Result<Engine, Faults> {
        let mut core = Box::new(Core::new());
        let mut faults = Vec::new();
        for step in steps {
            match (step.kinds)(&core) {
                (use_of, Some(made)) => {
                    while core.steps.len() <= use_of as usize {
                        core.steps.push(Vec::new());
                    }
                    let row = &mut core.steps[use_of as usize];
                    while row.len() <= made as usize {
                        row.push(None);
                    }
                    if row[made as usize].replace(step.run).is_some() {
                        faults.push(format!("two rules step a `{}` of a `{}`", core.name(use_of), core.name(made)));
                    }
                }
                (use_of, None) => faults.push(format!("a rule steps a `{}` of anything: a step names what was made", core.name(use_of))),
            }
        }
        if faults.is_empty() { Ok(Engine { core }) } else { Err(Faults(faults)) }
    }

    /// Runs with this engine: inside, pieces are made and questions asked.
    pub fn run<T>(&self, inside: impl FnOnce() -> T) -> T {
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

/// How many questions were asked in this run.
pub fn asked() -> u64 {
    core().asked.get()
}
