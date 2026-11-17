//! The engine: what every law shares.
//!
//! A piece of a program is kept once for each shape, behind a handle. A
//! kind of piece is a plain struct, and says its parts in one function
//! (`Shaped::map`): from that the engine evaluates a term, reads a value
//! back, compares two values part by part and finds what a term mentions.
//! Variables and cells are the engine's own, because binding is.
//!
//! The questions are a closed list, each a method of a context. `Step`
//! says what a use of a thing comes to once the thing was made; it has no
//! context, so computing depends on nothing but the pieces. `Equal` is
//! answered in `Comparing`, which lends only the states whose items are
//! `Comparable`. `Type` and `Find` are answered in `Context`, which lends
//! every state of the law; after a rule of `Type` answers, the engine
//! checks that the type found fits the one expected (`Fit`). A rule is a
//! plain function of the question and what it uses: nothing, the one
//! state it names, or its context where it asks again. It is given when
//! the engine is built.
//!
//! A law keeps what its rules change in states the engine owns: a list
//! that grows, a table that grows, the open variables. The law lists
//! them as one tuple of types, and a rule takes the one it names by its
//! type, which the compiler finds. Each kind of state says how it goes back to a
//! mark, what it took in since one, and how that is written again, so
//! the engine does these for every state with no code of the law's.
//!
//! An answer is kept where nothing but its question decides it: the value
//! of a term in an environment, two values found equal, and the type of a
//! term that mentions no variable against a type that mentions none,
//! which is typed with no variable open. It is kept with what it wrote in
//! every state, and writes that again where it is used again. `attempt`
//! is the one way back: where its inside fails, every state, every cell
//! and every answer goes back to where it was.
//!
//! Time: a piece is made or read in O(1) expected. A value is O(its
//! term) the first time and O(1) after. Two values are compared in O(the
//! parts they differ in or share).

use std::any::{Any, TypeId};
use std::cell::{Cell as Flag, RefCell};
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
    #[doc(hidden)]
    fn piece(self) -> Piece;
    /// Whether nothing around the piece decides what it is.
    #[doc(hidden)]
    fn closed(self) -> bool;
}

impl Handle for Term {
    fn piece(self) -> Piece {
        self.0
    }
    fn closed(self) -> bool {
        self.0.reach() == 0
    }
}

impl Handle for Value {
    fn piece(self) -> Piece {
        self.0
    }
    fn closed(self) -> bool {
        self.0.reach() == 0
    }
}

impl Handle for Written {
    fn piece(self) -> Piece {
        self.0
    }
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
    /// The empty cell the value waits for, where it waits for one.
    pub fn blocked(self) -> Option<Cell> {
        blocker(core(), self)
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
    type In<Q: Phase>: Shaped<Q>;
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

impl<C: Shaped<Term>> Pattern<Term> for C {
    fn kind(core: &Core) -> Option<u16> {
        Some(core.kinds.borrow_mut().kind::<C>(C::NAME))
    }
    fn read(core: &Core, piece: Term) -> C {
        core.read(piece.0)
    }
}

impl<C: Shaped<Value>> Pattern<Value> for C {
    fn kind(core: &Core) -> Option<u16> {
        Some(core.kinds.borrow_mut().kind::<C>(C::NAME))
    }
    fn read(core: &Core, piece: Value) -> C {
        core.read(piece.0)
    }
}

impl<C: Wrote> Pattern<Written> for C {
    fn kind(core: &Core) -> Option<u16> {
        Some(core.kinds.borrow_mut().kind::<C>(C::NAME))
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
    of: Map<TypeId, u16>,
    list: Vec<Kind>,
}

impl Kinds {
    /// The kind of a type of piece, which is given one the first time.
    fn kind<C: 'static>(&mut self, name: &'static str) -> u16 {
        if let Some(&kind) = self.of.get(&TypeId::of::<C>()) {
            return kind;
        }
        let kind = self.list.len() as u16;
        let store: Store<C> = Store { items: Vec::new(), found: Map::default() };
        self.list.push(Kind { name, store: Box::new(store), term: None, value: None });
        self.of.insert(TypeId::of::<C>(), kind);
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
    steps: Map<(u16, u16), StepRun>,
    laws: Vec<(TypeId, Box<dyn Any>)>,
    attempts: Flag<u32>,
    open: Flag<u32>,
    asked: Flag<u64>,
}

impl Core {
    fn new() -> Core {
        let mut kinds = Kinds::default();
        kinds.kind::<Variable>("variable");
        kinds.kind::<Free>("free variable");
        kinds.kind::<Reference>("reference");
        kinds.kind::<Waiting>("empty cell");
        let nothing = Value(Piece::new(FREE, 0, 0, false));
        Core {
            kinds: RefCell::new(kinds),
            environments: RefCell::new(Environments { entries: vec![(Environment::EMPTY, nothing)], found: Map::default() }),
            cells: RefCell::default(),
            values: RefCell::default(),
            values_since: RefCell::default(),
            spare: RefCell::default(),
            steps: Map::default(),
            laws: Vec::new(),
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

    fn law<L: Law>(&self) -> &Rules<L> {
        let wanted = TypeId::of::<L>();
        let (_, law) = self.laws.iter().find(|(of, _)| *of == wanted).expect("the engine was built with the rules of the law");
        law.downcast_ref().expect("the rules of the law")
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
    fn made<C: Shaped<Self>>(core: &Core, construct: C) -> Self;
}

/// The piece of this shape. A value that is a use of what was made is
/// computed: no value is left with a step to take.
pub fn make<P: Makes, C: Shaped<P>>(construct: C) -> P {
    P::made(core(), construct)
}

/// The piece that was written so.
pub fn write<W: Wrote>(construct: W) -> Written {
    let mut kinds = core().kinds.borrow_mut();
    let kind = kinds.kind::<W>(W::NAME);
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
    fn made<C: Shaped<Term>>(core: &Core, construct: C) -> Term {
        let mut kinds = core.kinds.borrow_mut();
        let kind = kinds.kind::<C>(C::NAME);
        kinds.list[kind as usize].term.get_or_insert(TermKind { evaluate: evaluate_shaped::<C>, rewrite: rewrite_shaped::<C> });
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
    fn made<C: Shaped<Value>>(core: &Core, construct: C) -> Value {
        let kind = {
            let mut kinds = core.kinds.borrow_mut();
            let kind = kinds.kind::<C>(C::NAME);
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
            if let Some(step) = core.steps.get(&(kind, used.0.kind())) {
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

/// A type no value has: the answer of a question a law never answers.
pub enum Never {}

// -------------------------------------------------------------- the states

/// What the engine does with a state it keeps for a law, whatever the
/// state is: mark it, take it back to a mark, give what it took in since
/// a mark and write that again, and set it aside while a question about
/// a closed term is answered. Only the engine's containers have it, and
/// only the engine can call it: no law takes a state back or writes it
/// again by its own hand.
mod container {
    pub trait Container: Default + 'static {
        type Mark: Copy;
        /// What the state took in since a mark, as a kept answer holds it.
        type Written: Clone + 'static;
        type Aside;
        fn mark(&self) -> Self::Mark;
        fn back(&mut self, mark: Self::Mark);
        /// What the state took in since the mark. The state may hold it
        /// in another form after, but holds the same.
        fn written(&mut self, since: Self::Mark) -> Self::Written;
        fn again(&mut self, written: &Self::Written);
        fn aside(&mut self) -> Self::Aside;
        fn restore(&mut self, aside: Self::Aside);
        /// How many variables the state holds open.
        fn open(&self) -> u32;
    }
}

use container::Container;

/// A state a law keeps: one of the engine's containers, or a list of
/// them, `(first, second, third)`. A law has no other place to keep what
/// its rules change, so what a try takes back and what a kept answer
/// writes again hold for every state, whatever it is for.
pub trait State: Container {}

/// That comparing may reach a state of these items. Whoever declares the
/// items says it once, beside them; comparing reaches no other state,
/// and never the open variables.
#[diagnostic::on_unimplemented(
    message = "comparing may not reach a state of `{Self}`",
    note = "where comparing may reach it, say so beside the items: `impl Comparable for {Self} {{}}`"
)]
pub trait Comparable {}

impl Container for () {
    type Mark = ();
    type Written = ();
    type Aside = ();
    fn mark(&self) {}
    fn back(&mut self, (): ()) {}
    fn written(&mut self, (): ()) {}
    fn again(&mut self, (): &()) {}
    fn aside(&mut self) {}
    fn restore(&mut self, (): ()) {}
    fn open(&self) -> u32 {
        0
    }
}

impl State for () {}

/// A list of states is one state: each part does what the list does.
macro_rules! lists {
    ($($state:ident $at:tt),*) => {
        impl<$($state: Container),*> Container for ($($state,)*) {
            type Mark = ($(<$state as Container>::Mark,)*);
            type Written = ($(<$state as Container>::Written,)*);
            type Aside = ($(<$state as Container>::Aside,)*);
            fn mark(&self) -> Self::Mark {
                ($(self.$at.mark(),)*)
            }
            fn back(&mut self, mark: Self::Mark) {
                $(self.$at.back(mark.$at);)*
            }
            fn written(&mut self, since: Self::Mark) -> Self::Written {
                ($(self.$at.written(since.$at),)*)
            }
            fn again(&mut self, written: &Self::Written) {
                $(self.$at.again(&written.$at);)*
            }
            fn aside(&mut self) -> Self::Aside {
                ($(self.$at.aside(),)*)
            }
            fn restore(&mut self, aside: Self::Aside) {
                $(self.$at.restore(aside.$at);)*
            }
            fn open(&self) -> u32 {
                0 $(.max(self.$at.open()))*
            }
        }
        impl<$($state: State),*> State for ($($state,)*) {}
    };
}

lists!(A 0);
lists!(A 0, B 1);
lists!(A 0, B 1, C 2);
lists!(A 0, B 1, C 2, D 3);
lists!(A 0, B 1, C 2, D 3, E 4);
lists!(A 0, B 1, C 2, D 3, E 4, F 5);
lists!(A 0, B 1, C 2, D 3, E 4, F 5, G 6);
lists!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7);
lists!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7, I 8);
lists!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7, I 8, J 9);
lists!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7, I 8, J 9, K 10);
lists!(A 0, B 1, C 2, D 3, E 4, F 5, G 6, H 7, I 8, J 9, K 10, L 11);

/// The place of a state in a list. The compiler finds it from the type of
/// the state, so a rule names the state it reads and never where it is;
/// a list that holds one type twice is refused where the state is asked.
pub struct First;
pub struct Second;
pub struct Third;
pub struct Fourth;
pub struct Fifth;
pub struct Sixth;
pub struct Seventh;
pub struct Eighth;
pub struct Ninth;
pub struct Tenth;
pub struct Eleventh;
pub struct Twelfth;

/// A list that holds a state of type `S` at the place `I`.
pub trait Has<S, I> {
    fn get(&self) -> &S;
    fn get_mut(&mut self) -> &mut S;
}

/// Each place of a list of this many states.
macro_rules! places {
    ($all:tt; $($at:tt $state:ident $place:ident),*) => {
        $(places!(@one $all $at $state $place);)*
    };
    (@one [$($all:ident),*] $at:tt $state:ident $place:ident) => {
        impl<$($all),*> Has<$state, $place> for ($($all,)*) {
            fn get(&self) -> &$state {
                &self.$at
            }
            fn get_mut(&mut self) -> &mut $state {
                &mut self.$at
            }
        }
    };
}

places!([A]; 0 A First);
places!([A, B]; 0 A First, 1 B Second);
places!([A, B, C]; 0 A First, 1 B Second, 2 C Third);
places!([A, B, C, D]; 0 A First, 1 B Second, 2 C Third, 3 D Fourth);
places!([A, B, C, D, E]; 0 A First, 1 B Second, 2 C Third, 3 D Fourth, 4 E Fifth);
places!([A, B, C, D, E, F]; 0 A First, 1 B Second, 2 C Third, 3 D Fourth, 4 E Fifth, 5 F Sixth);
places!([A, B, C, D, E, F, G]; 0 A First, 1 B Second, 2 C Third, 3 D Fourth, 4 E Fifth, 5 F Sixth, 6 G Seventh);
places!([A, B, C, D, E, F, G, H]; 0 A First, 1 B Second, 2 C Third, 3 D Fourth, 4 E Fifth, 5 F Sixth, 6 G Seventh, 7 H Eighth);
places!(
    [A, B, C, D, E, F, G, H, I];
    0 A First, 1 B Second, 2 C Third, 3 D Fourth, 4 E Fifth, 5 F Sixth, 6 G Seventh, 7 H Eighth, 8 I Ninth
);
places!(
    [A, B, C, D, E, F, G, H, I, J];
    0 A First, 1 B Second, 2 C Third, 3 D Fourth, 4 E Fifth, 5 F Sixth, 6 G Seventh, 7 H Eighth, 8 I Ninth, 9 J Tenth
);
places!(
    [A, B, C, D, E, F, G, H, I, J, K];
    0 A First, 1 B Second, 2 C Third, 3 D Fourth, 4 E Fifth, 5 F Sixth, 6 G Seventh, 7 H Eighth, 8 I Ninth, 9 J Tenth, 10 K Eleventh
);
places!(
    [A, B, C, D, E, F, G, H, I, J, K, L];
    0 A First, 1 B Second, 2 C Third, 3 D Fourth, 4 E Fifth, 5 F Sixth, 6 G Seventh, 7 H Eighth, 8 I Ninth, 9 J Tenth, 10 K Eleventh,
    11 L Twelfth
);

/// One item of a list, or a part a kept answer wrote, held once however
/// often the answer is used.
pub enum Entry<T> {
    One(T),
    Kept(Rc<[Entry<T>]>),
}

/// A list that only grows.
pub struct List<T> {
    entries: Vec<Entry<T>>,
}

impl<T> Default for List<T> {
    fn default() -> Self {
        List { entries: Vec::new() }
    }
}

impl<T> List<T> {
    pub fn push(&mut self, item: T) {
        self.entries.push(Entry::One(item));
    }
    pub fn extend(&mut self, items: impl IntoIterator<Item = T>) {
        self.entries.extend(items.into_iter().map(Entry::One));
    }
    /// Where the list stands. What was written after a place read before
    /// a question is after it still when the question is answered.
    pub fn place(&self) -> usize {
        self.entries.len()
    }
    /// What was written since a place.
    pub fn since(&self, place: usize) -> &[Entry<T>] {
        &self.entries[place..]
    }
    /// Each item written since a place, in the order written, a part
    /// kept once however often it was written. O(the items and the parts,
    /// each once).
    pub fn each_once<'l>(&'l self, place: usize, mut each: impl FnMut(&'l T)) {
        let mut seen: Map<*const Entry<T>, ()> = Map::default();
        let mut work = vec![self.since(place).iter()];
        while let Some(entries) = work.last_mut() {
            match entries.next() {
                None => {
                    work.pop();
                }
                Some(Entry::One(item)) => each(item),
                Some(Entry::Kept(part)) => {
                    if seen.insert(part.as_ptr(), ()).is_none() {
                        work.push(part.iter());
                    }
                }
            }
        }
    }
    /// The last item written.
    pub fn last(&self) -> Option<&T> {
        fn last<T>(entries: &[Entry<T>]) -> Option<&T> {
            entries.iter().rev().find_map(|entry| match entry {
                Entry::One(item) => Some(item),
                Entry::Kept(part) => last(part),
            })
        }
        last(&self.entries)
    }
}

impl<T: 'static> Container for List<T> {
    type Mark = usize;
    type Written = Option<Rc<[Entry<T>]>>;
    type Aside = ();
    fn mark(&self) -> usize {
        self.entries.len()
    }
    fn back(&mut self, mark: usize) {
        self.entries.truncate(mark);
    }
    /// The items since the mark become one part, held by the list and by
    /// the answer.
    fn written(&mut self, since: usize) -> Self::Written {
        if self.entries.len() == since {
            return None;
        }
        let part: Rc<[Entry<T>]> = self.entries.drain(since..).collect();
        self.entries.push(Entry::Kept(part.clone()));
        Some(part)
    }
    fn again(&mut self, written: &Self::Written) {
        if let Some(part) = written {
            self.entries.push(Entry::Kept(part.clone()));
        }
    }
    fn aside(&mut self) {}
    fn restore(&mut self, (): ()) {}
    fn open(&self) -> u32 {
        0
    }
}

impl<T: 'static> State for List<T> {}
impl<T: Comparable + 'static> Comparable for List<T> {}

/// A table that only grows: a key is added once, with its value, and
/// never changed.
pub struct Table<K, V> {
    found: Map<K, V>,
    /// The keys in the order they were added.
    order: Vec<K>,
}

impl<K, V> Default for Table<K, V> {
    fn default() -> Self {
        Table { found: Map::default(), order: Vec::new() }
    }
}

impl<K: Copy + Eq + Hash, V> Table<K, V> {
    /// Adds a key, where it is not in the table. Whether it was added.
    pub fn add(&mut self, key: K, value: V) -> bool {
        if self.found.contains_key(&key) {
            return false;
        }
        self.found.insert(key, value);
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

impl<K: Copy + Eq + Hash + 'static, V: Clone + 'static> Container for Table<K, V> {
    type Mark = usize;
    type Written = Option<Rc<[(K, V)]>>;
    type Aside = ();
    fn mark(&self) -> usize {
        self.order.len()
    }
    fn back(&mut self, mark: usize) {
        for key in self.order.drain(mark..) {
            self.found.remove(&key);
        }
    }
    fn written(&mut self, since: usize) -> Self::Written {
        (self.order.len() > since).then(|| self.order[since..].iter().map(|key| (*key, self.found[key].clone())).collect())
    }
    fn again(&mut self, written: &Self::Written) {
        for (key, value) in written.iter().flat_map(|written| written.iter()) {
            self.add(*key, value.clone());
        }
    }
    fn aside(&mut self) {}
    fn restore(&mut self, (): ()) {}
    fn open(&self) -> u32 {
        0
    }
}

impl<K: Copy + Eq + Hash + 'static, V: Clone + 'static> State for Table<K, V> {}
impl<K: Copy + Eq + Hash + 'static, V: Comparable + Clone + 'static> Comparable for Table<K, V> {}

/// The open variables as a law knows them: the engine keeps the value of
/// each, and the law what it wants known of each. Only `bind` opens and
/// closes one. A question about a closed term is answered with none open.
pub struct Scope<E> {
    environment: Environment,
    entries: Vec<E>,
}

impl<E> Default for Scope<E> {
    fn default() -> Self {
        Scope { environment: Environment::EMPTY, entries: Vec::new() }
    }
}

impl<E> Scope<E> {
    /// How many variables are open.
    pub fn depth(&self) -> u32 {
        self.entries.len() as u32
    }
    /// The value of each open variable.
    pub fn environment(&self) -> Environment {
        self.environment
    }
    /// What is known of a variable, counted from the innermost.
    pub fn entry(&self, index: u32) -> Option<&E> {
        let at = self.entries.len().checked_sub(1 + index as usize)?;
        self.entries.get(at)
    }
    /// What is known of each open variable, the outermost first.
    pub fn entries(&self) -> &[E] {
        &self.entries
    }
}

impl<E: 'static> Container for Scope<E> {
    type Mark = ();
    type Written = ();
    type Aside = Scope<E>;
    fn mark(&self) {}
    /// `bind` closes what it opened, whether its inside has an answer.
    fn back(&mut self, (): ()) {}
    fn written(&mut self, (): ()) {}
    fn again(&mut self, (): &()) {}
    fn aside(&mut self) -> Scope<E> {
        std::mem::take(self)
    }
    fn restore(&mut self, aside: Scope<E>) {
        *self = aside;
    }
    fn open(&self) -> u32 {
        self.depth()
    }
}

impl<E: 'static> State for Scope<E> {}

impl<E> Reaches for &Scope<E> {
    fn reach(&self) -> u32 {
        self.depth()
    }
}

// ---------------------------------------------------------------- the law

/// A law: whoever writes the rules defines it. The engine knows of it the
/// types of its questions and the list of its states, and nothing of what
/// a state is for.
pub trait Law: Sized + 'static {
    /// What `Type` is asked of: a term, or what was written.
    type Subject: Handle;
    /// What `Type` answers.
    type Typed: Answer;
    /// What the rules read and change.
    type States: State;
}

/// An answer of `Type`: the type found, and what typing made besides,
/// which is also what `Find` makes. A law that makes nothing cannot find.
pub trait Answer: Copy + 'static {
    type Made: 'static;
    fn type_(self) -> Value;
}

impl Answer for Value {
    type Made = Never;
    fn type_(self) -> Value {
        self
    }
}

/// What `Find` answers in a law.
pub type Made<L> = <<L as Law>::Typed as Answer>::Made;

/// The context of `Type`, `Fit` and `Find` in a law: every state of the
/// law, and the answers kept.
pub struct Context<L: Law> {
    states: L::States,
    types: Table<(L::Subject, Option<Value>), (L::Typed, <L::States as Container>::Written)>,
    equals: Table<(Value, Value, Relation), <L::States as Container>::Written>,
}

/// The context of `Equal` in a law: the same, seen through what reaches
/// only the states comparing may reach.
#[repr(transparent)]
pub struct Comparing<L: Law>(Context<L>);

impl<L: Law> Default for Context<L> {
    fn default() -> Self {
        Context { states: Default::default(), types: Table::default(), equals: Table::default() }
    }
}

/// A context that lends a state of type `S`, found at the place `I`.
pub trait Lends<S, I> {
    fn lent(&self) -> &S;
    fn lent_mut(&mut self) -> &mut S;
}

impl<L: Law, S, I> Lends<S, I> for Context<L>
where
    L::States: Has<S, I>,
{
    fn lent(&self) -> &S {
        self.states.get()
    }
    fn lent_mut(&mut self) -> &mut S {
        self.states.get_mut()
    }
}

impl<L: Law, S: Comparable, I> Lends<S, I> for Comparing<L>
where
    L::States: Has<S, I>,
{
    fn lent(&self) -> &S {
        self.0.states.get()
    }
    fn lent_mut(&mut self) -> &mut S {
        self.0.states.get_mut()
    }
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

impl<L: Law> Comparing<L> {
    /// The state of the type expected, where comparing may reach it.
    pub fn read<S, I>(&self) -> &S
    where
        Self: Lends<S, I>,
    {
        self.lent()
    }

    /// Whether two values are the same.
    pub fn same(&mut self, left: Value, right: Value) -> Got<()> {
        self.equal(left, right, Relation::Same)
    }

    /// Asks `Equal`. The engine finds the rule by the kinds of the two
    /// values, and compares part by part where no rule names them. An
    /// answer is kept with what it wrote, and written again where it is
    /// used again.
    pub fn equal(&mut self, left: Value, right: Value, relation: Relation) -> Got<()> {
        let core = core();
        let (left, right) = (force(core, left), force(core, right));
        if left == right {
            return Ok(());
        }
        let rules = core.law::<L>();
        let _open = core.deeper()?;
        let key = (left, right, relation);
        let context = &mut self.0;
        if let Some(written) = context.equals.get(&key) {
            context.states.again(written);
            return Ok(());
        }
        let mark = context.states.mark();
        match rules.equal_rule(left.0.kind(), right.0.kind()) {
            Some(rule) => rule(core, left, right, relation, self)?,
            None => part_by_part(core, left, right, self)?,
        }
        let context = &mut self.0;
        let written = context.states.written(mark);
        context.equals.add(key, written);
        Ok(())
    }
}

impl<L: Law> Context<L> {
    /// The state of the type expected.
    pub fn state<S, I>(&mut self) -> &mut S
    where
        Self: Lends<S, I>,
    {
        self.lent_mut()
    }
    pub fn read<S, I>(&self) -> &S
    where
        Self: Lends<S, I>,
    {
        self.lent()
    }

    /// The same context, as comparing sees it.
    pub fn comparing(&mut self) -> &mut Comparing<L> {
        // `Comparing` is `Context` with one field, transparent.
        unsafe { &mut *(self as *mut Context<L> as *mut Comparing<L>) }
    }

    /// Whether the left is a type whose values are values of the right.
    pub fn fits(&mut self, left: Value, right: Value) -> Got<()> {
        self.comparing().equal(left, right, Relation::Fits)
    }

    /// Asks `Type`. The engine finds the rule by the kind of the subject,
    /// then checks that what the rule found fits what is expected: by the
    /// law's rule for the kind expected, or by comparing. A subject that
    /// mentions no variable, against a type that mentions none, is typed
    /// with no variable open; its answer is kept with what it wrote, and
    /// written again where it is used again.
    pub fn type_of(&mut self, of: L::Subject, expected: Option<Value>) -> Got<L::Typed> {
        let core = core();
        let rules = core.law::<L>();
        let _open = core.deeper()?;
        if !(of.closed() && expected.is_none_or(Handle::closed)) {
            let open = self.states.open();
            return self.typed_by_rule(core, rules, of, expected, open);
        }
        let key = (of, expected);
        if let Some((typed, written)) = self.types.get(&key) {
            self.states.again(written);
            return Ok(*typed);
        }
        let aside = self.states.aside();
        let mark = self.states.mark();
        let answer = self.typed_by_rule(core, rules, of, expected, 0);
        let written = answer.is_ok().then(|| self.states.written(mark));
        self.states.restore(aside);
        let typed = answer?;
        self.types.add(key, (typed, written.expect("an answer writes what it wrote")));
        Ok(typed)
    }

    fn typed_by_rule(&mut self, core: &Core, rules: &Rules<L>, of: L::Subject, expected: Option<Value>, open: u32) -> Got<L::Typed> {
        let kind = of.piece().kind();
        let rule = rules.types.get(kind as usize).and_then(Option::as_ref).or(rules.any_type.as_ref());
        let rule = rule.ok_or(Stop::NoRule { question: "type", about: core.name(kind) })?;
        let typed = rule(core, of, expected, self)?;
        let found = typed.type_();
        if found.reach() > open {
            return Err(Stop::Wrong("a rule answered with a type that mentions a variable that is not open"));
        }
        if let Some(expected) = expected
            && found != expected
        {
            let kind = force(core, expected).0.kind();
            match rules.fits.get(kind as usize).and_then(Option::as_ref) {
                Some(fit) => fit(core, of, typed, expected, self)?,
                None => self.fits(found, expected)?,
            }
        }
        Ok(typed)
    }

    /// Asks `Find`. The engine finds the rule by the kind of the type.
    pub fn find(&mut self, type_: Value) -> Got<Made<L>> {
        let core = core();
        let rules = core.law::<L>();
        let _open = core.deeper()?;
        let type_ = force(core, type_);
        let kind = type_.0.kind();
        let rule = rules.finds.get(kind as usize).and_then(Option::as_ref).or(rules.any_find.as_ref());
        let rule = rule.ok_or(Stop::NoRule { question: "find", about: core.name(kind) })?;
        rule(core, type_, self)
    }

    /// Opens a variable around `inside`, with what the law knows of it, and
    /// closes it after. Gives back what was known of the variable at the
    /// end.
    pub fn bind<E: 'static, I, T>(&mut self, entry: E, inside: impl FnOnce(&mut Self, Value) -> Got<T>) -> Got<(T, E)>
    where
        Self: Lends<Scope<E>, I>,
    {
        let scope = self.lent_mut();
        let level = scope.depth();
        if level >= DEEPEST {
            return Err(Stop::TooDeep);
        }
        let variable = Value::free(level);
        let outer = scope.environment;
        scope.environment = push(core(), outer, variable);
        scope.entries.push(entry);
        let answer = inside(self, variable);
        let scope = self.lent_mut();
        assert!(scope.depth() == level + 1, "a variable is closed where it was opened");
        let entry = scope.entries.pop().expect("the variable that was opened");
        scope.environment = outer;
        Ok((answer?, entry))
    }

    /// Runs `inside`, and where it has no answer takes back all it did:
    /// the cells it filled, the answers kept since, and every state.
    pub fn attempt<T, E>(&mut self, inside: impl FnOnce(&mut Self) -> Result<T, E>) -> Result<T, E> {
        let core = core();
        let tried = core.begin();
        let marks = (self.states.mark(), self.types.mark(), self.equals.mark());
        let answer = inside(self);
        if answer.is_err() {
            self.states.back(marks.0);
            self.types.back(marks.1);
            self.equals.back(marks.2);
        }
        core.end(tried, answer.is_err());
        answer
    }
}

// ---------------------------------------------------------- the questions

/// The type of a subject, which fits the type expected where one is.
#[derive(Clone, Copy)]
pub struct Type<S> {
    pub of: S,
    pub expected: Option<Value>,
}

/// That a subject whose type was found fits the type expected of it: the
/// engine asks it of every answer of `Type` whose type is not the one
/// expected, so no rule can leave it out. Where the law has no rule for
/// the kind expected, the two types are compared.
pub struct Fit<L: Law, E = Value> {
    pub of: L::Subject,
    pub typed: L::Typed,
    pub expected: E,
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
#[derive(Clone, Copy)]
pub struct Equal<A = Value, B = Value> {
    pub left: A,
    pub right: B,
    pub relation: Relation,
}

/// What a use comes to, once what it uses was made.
#[derive(Clone, Copy)]
pub struct Step<U, M> {
    pub use_of: U,
    pub made: M,
}

/// A term of a type, when nothing but the type is given.
#[derive(Clone, Copy)]
pub struct Find<T = Value> {
    pub type_: T,
}

/// Two values no rule compares: the same kind of piece with the same
/// data, whose parts are the same.
fn part_by_part<L: Law>(core: &Core, left: Value, right: Value, context: &mut Comparing<L>) -> Got<()> {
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
        answer = context.same(left, right);
        if answer.is_err() {
            break;
        }
    }
    core.returned(lefts);
    core.returned(rights);
    answer
}

// -------------------------------------------------------------- the rules

type TypeRun<L> = Box<dyn Fn(&Core, <L as Law>::Subject, Option<Value>, &mut Context<L>) -> Got<<L as Law>::Typed>>;
type FitRun<L> = Box<dyn Fn(&Core, <L as Law>::Subject, <L as Law>::Typed, Value, &mut Context<L>) -> Got<()>>;
type EqualRun<L> = Box<dyn Fn(&Core, Value, Value, Relation, &mut Comparing<L>) -> Got<()>>;
type FindRun<L> = Box<dyn Fn(&Core, Value, &mut Context<L>) -> Got<Made<L>>>;

/// The shapes of a rule: it takes the question alone, the question and
/// the one state it uses, or the question and its context, where it asks
/// again. The engine tells them apart by these types, which no law names.
pub struct Alone;
pub struct OneState<S, I>(std::marker::PhantomData<(S, I)>);
pub struct WholeContext;

/// A plain function that answers a question in a context, in one of the
/// three shapes.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a rule answered in `{C}`",
    note = "a rule takes the question alone, the question and one state its context lends, or the question and the context",
    note = "comparing lends a state only where its items are `Comparable`"
)]
pub trait Answers<Q, C, A, Shape> {
    fn answer(&self, question: Q, context: &mut C) -> A;
}

impl<Q, C, A, F: Fn(Q) -> A> Answers<Q, C, A, Alone> for F {
    fn answer(&self, question: Q, _: &mut C) -> A {
        self(question)
    }
}

impl<Q, C: Lends<S, I>, A, S, I, F: Fn(Q, &mut S) -> A> Answers<Q, C, A, OneState<S, I>> for F {
    fn answer(&self, question: Q, context: &mut C) -> A {
        self(question, context.lent_mut())
    }
}

impl<Q, C, A, F: Fn(Q, &mut C) -> A> Answers<Q, C, A, WholeContext> for F {
    fn answer(&self, question: Q, context: &mut C) -> A {
        self(question, context)
    }
}

/// A rule of a law: a plain function that answers one question for the
/// kinds of piece its question names.
pub struct Rule<L: Law>(Asked<L>);

enum Asked<L: Law> {
    Type { kind: fn(&Core) -> Option<u16>, run: TypeRun<L> },
    Fit { kind: fn(&Core) -> Option<u16>, run: FitRun<L> },
    Equal { kinds: fn(&Core) -> (Option<u16>, Option<u16>), run: EqualRun<L> },
    Find { kind: fn(&Core) -> Option<u16>, run: FindRun<L> },
}

/// A rule of computing: the same for every law.
pub struct StepRule {
    kinds: fn(&Core) -> (u16, Option<u16>),
    run: StepRun,
}

impl<S> Type<S> {
    pub fn rule<L: Law, Shape>(function: impl Answers<Type<S>, Context<L>, Got<L::Typed>, Shape> + 'static) -> Rule<L>
    where
        S: Pattern<L::Subject>,
    {
        Rule(Asked::Type {
            kind: S::kind,
            run: Box::new(move |core, of, expected, context| function.answer(Type { of: S::read(core, of), expected }, context)),
        })
    }
}

impl<L: Law, E: Pattern<Value>> Fit<L, E> {
    pub fn rule<Shape>(function: impl Answers<Fit<L, E>, Context<L>, Got<()>, Shape> + 'static) -> Rule<L> {
        Rule(Asked::Fit {
            kind: E::kind,
            run: Box::new(move |core, of, typed, expected, context| {
                function.answer(Fit { of, typed, expected: E::read(core, force(core, expected)) }, context)
            }),
        })
    }
}

impl<A: Pattern<Value>, B: Pattern<Value>> Equal<A, B> {
    pub fn rule<L: Law, Shape>(function: impl Answers<Equal<A, B>, Comparing<L>, Got<()>, Shape> + 'static) -> Rule<L> {
        Rule(Asked::Equal {
            kinds: |core| (A::kind(core), B::kind(core)),
            run: Box::new(move |core, left, right, relation, context| {
                function.answer(Equal { left: A::read(core, left), right: B::read(core, right), relation }, context)
            }),
        })
    }
}

impl<U: Shaped<Value>, M: Pattern<Value>> Step<U, M> {
    pub fn rule(function: fn(Step<U, M>) -> Value) -> StepRule {
        StepRule {
            kinds: |core| {
                let use_of = core.kinds.borrow_mut().kind::<U>(U::NAME);
                (use_of, M::kind(core))
            },
            run: Box::new(move |core, use_of, made| {
                let use_of = *use_of.downcast_ref::<U>().expect("the use the rule is of");
                function(Step { use_of, made: M::read(core, made) })
            }),
        }
    }
}

impl<T: Pattern<Value>> Find<T> {
    pub fn rule<L: Law, Shape>(function: impl Answers<Find<T>, Context<L>, Got<Made<L>>, Shape> + 'static) -> Rule<L> {
        Rule(Asked::Find {
            kind: T::kind,
            run: Box::new(move |core, type_, context| function.answer(Find { type_: T::read(core, type_) }, context)),
        })
    }
}

/// The rules of one law.
struct Rules<L: Law> {
    types: Vec<Option<TypeRun<L>>>,
    any_type: Option<TypeRun<L>>,
    fits: Vec<Option<FitRun<L>>>,
    equals: Map<(u16, u16), EqualRun<L>>,
    on_left: Vec<bool>,
    on_right: Vec<bool>,
    finds: Vec<Option<FindRun<L>>>,
    any_find: Option<FindRun<L>>,
}

impl<L: Law> Rules<L> {
    fn equal_rule(&self, left: u16, right: u16) -> Option<&EqualRun<L>> {
        let on_left = self.on_left.get(left as usize) == Some(&true);
        let on_right = self.on_right.get(right as usize) == Some(&true);
        if on_left && on_right {
            if let Some(rule) = self.equals.get(&(left, right)) {
                return Some(rule);
            }
        }
        if on_left {
            if let Some(rule) = self.equals.get(&(left, ANY)) {
                return Some(rule);
            }
        }
        if on_right { self.equals.get(&(ANY, right)) } else { None }
    }
}

// -------------------------------------------------------------- the engine

/// What was wrong with the rules an engine was to be built with.
#[derive(Debug)]
pub struct Faults(pub Vec<String>);

/// The pieces and the rules of a run. The rules are given when it is
/// built, and none is added after.
pub struct Engine {
    core: Box<Core>,
}

impl Engine {
    /// An engine that computes by these rules.
    pub fn new(steps: Vec<StepRule>) -> Result<Engine, Faults> {
        let mut core = Box::new(Core::new());
        let mut faults = Vec::new();
        let mut table: Map<(u16, u16), StepRun> = Map::default();
        for rule in steps {
            match (rule.kinds)(&core) {
                (use_of, Some(made)) => {
                    if table.insert((use_of, made), rule.run).is_some() {
                        faults.push(format!("two rules step a `{}` of a `{}`", core.name(use_of), core.name(made)));
                    }
                }
                (use_of, None) => faults.push(format!("a rule steps a `{}` of anything: a step names what was made", core.name(use_of))),
            }
        }
        core.steps = table;
        if faults.is_empty() { Ok(Engine { core }) } else { Err(Faults(faults)) }
    }

    /// The engine with the rules of a law. Two rules for the same kinds
    /// are refused, and so are two that could both answer for a pair.
    pub fn law<L: Law>(mut self, rules: Vec<Rule<L>>) -> Result<Engine, Faults> {
        let core = &self.core;
        let mut faults = Vec::new();
        let mut built: Rules<L> = Rules {
            types: Vec::new(),
            any_type: None,
            fits: Vec::new(),
            equals: Map::default(),
            on_left: Vec::new(),
            on_right: Vec::new(),
            finds: Vec::new(),
            any_find: None,
        };
        fn place<R>(list: &mut Vec<Option<R>>, any: &mut Option<R>, kind: Option<u16>, run: R) -> bool {
            let slot = match kind {
                Some(kind) => {
                    if list.len() <= kind as usize {
                        list.resize_with(kind as usize + 1, || None);
                    }
                    &mut list[kind as usize]
                }
                None => any,
            };
            slot.replace(run).is_none()
        }
        fn mark(list: &mut Vec<bool>, kind: u16) {
            if list.len() <= kind as usize {
                list.resize(kind as usize + 1, false);
            }
            list[kind as usize] = true;
        }
        for Rule(rule) in rules {
            match rule {
                Asked::Type { kind, run } => {
                    let kind = kind(core);
                    if !place(&mut built.types, &mut built.any_type, kind, run) {
                        faults.push(format!("two rules type a `{}`", core.name(kind.unwrap_or(ANY))));
                    }
                }
                Asked::Fit { kind, run } => match kind(core) {
                    Some(kind) => {
                        if !place(&mut built.fits, &mut None, Some(kind), run) {
                            faults.push(format!("two rules fit a `{}`", core.name(kind)));
                        }
                    }
                    None => faults.push("a rule fits anything: what fits anything is what compares".to_string()),
                },
                Asked::Find { kind, run } => {
                    let kind = kind(core);
                    if !place(&mut built.finds, &mut built.any_find, kind, run) {
                        faults.push(format!("two rules find a `{}`", core.name(kind.unwrap_or(ANY))));
                    }
                }
                Asked::Equal { kinds, run } => {
                    let (left, right) = kinds(core);
                    if left.is_none() && right.is_none() {
                        faults.push("a rule compares anything with anything: a comparison names a kind".to_string());
                        continue;
                    }
                    let (left, right) = (left.unwrap_or(ANY), right.unwrap_or(ANY));
                    if left != ANY {
                        mark(&mut built.on_left, left);
                    }
                    if right != ANY {
                        mark(&mut built.on_right, right);
                    }
                    if built.equals.insert((left, right), run).is_some() {
                        faults.push(format!("two rules compare a `{}` with a `{}`", core.name(left), core.name(right)));
                    }
                }
            }
        }
        for &(left, any) in built.equals.keys() {
            if any != ANY {
                continue;
            }
            for &(other, right) in built.equals.keys() {
                if other == ANY && !built.equals.contains_key(&(left, right)) {
                    faults.push(format!(
                        "two rules could compare a `{}` with a `{}`, and none names both",
                        core.name(left),
                        core.name(right)
                    ));
                }
            }
        }
        if self.core.laws.iter().any(|(of, _)| *of == TypeId::of::<L>()) {
            faults.push("the rules of a law are given once".to_string());
        }
        if !faults.is_empty() {
            return Err(Faults(faults));
        }
        self.core.laws.push((TypeId::of::<L>(), Box::new(built)));
        Ok(self)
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
