//! The engine: what every feature shares.
//!
//! A term, and what is written, is kept once for each shape, behind a
//! handle. A value is made where it is computed and not kept by shape:
//! two values are compared part by part. The value of a term is
//! remembered where nothing but the term decides it: closed, or under the
//! identity of a scope, where each variable is its own free variable. A
//! kind of piece is a plain struct, and says its parts in one function
//! (`Shaped::map`): from that the engine evaluates a term, reads a value
//! back, compares two values part by part and finds what a term mentions.
//! Each kind has a number, a constant its file gives. Variables and cells
//! are the engine's own, because binding is.
//!
//! A feature is a file of plain functions. It brings the questions it
//! asks, each a plain struct (`Question`, and `Asked` for what every
//! answer passes and the answer where no rule names the kind), and a
//! plugin: a plain function that gives a language its rules, as a Bevy
//! plugin gives an app its systems (`App::answer`, `find`, `check`,
//! `steps`). A rule is a plain function of a question and of the piece its
//! second parameter names. A language is a type the listing names, whose
//! `build` adds plugins; the rules are a list in the type `build` returns,
//! so a question asked compiles to a direct call of the rule for the kind:
//! a rule of another question or kind is a comparison of two constants,
//! gone when compiled. The rule that names the kinds most precisely
//! answers; two that name the same are refused at start (`faults`).
//!
//! An answer is remembered by its question where the question says that
//! pays, with what it required of whoever is given it (`require`,
//! `gather`); any other question is a call of its rule. The open
//! variables are a `Scope` kept once for each list of entries.
//! Beside the answers of the language's host question (typing), each
//! finding finds something of every piece from what it found of the parts
//! (`App::find`), with no walk of its own. A rule about a term is given
//! the piece with parts that know where they stand (`Part`); the host's
//! question about a part keeps its answer and what was found at that
//! place, and a rule that finds is given the same piece with those in
//! place of the parts (`Below`). No rule says how another asked. A feature
//! that keeps what changes keeps it in a state of the engine's (`List`,
//! `Table`), which a failed try takes back.
//!
//! Computing is not a question: a `Step` says what a use comes to once
//! what it uses was made, reads no state and is run when a value is made.
//!
//! Time: a piece is made or read in O(1) expected. A value is O(its
//! term) the first time and O(1) after where it is remembered. Two values
//! are compared in O(the parts read until they differ).

use std::any::{Any, TypeId};
use std::cell::{Cell as Flag, RefCell, UnsafeCell};
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hash, Hasher};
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
/// waits for a cell (a value) or reads one (a term).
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

/// The value of each open variable, the innermost first: a list, or the
/// identity of a scope of some depth, where each variable is its own free
/// variable and nothing is listed.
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
pub trait Handle: Copy + Eq + Hash + 'static {}

impl Handle for Term {}

impl Handle for Value {}

impl Handle for Written {}

impl Term {
    pub fn variable(index: u32) -> Term {
        Term(Piece::new(VARIABLE, index, index + 1, false))
    }
    pub fn reference(cell: Cell) -> Term {
        Term(Piece::new(REFERENCE, cell.0, 0, true))
    }
    /// The term as a piece of a kind, where it is one.
    pub fn is<C: Pattern<Term>>(self) -> Option<C> {
        (C::KIND == Some(self.0.kind())).then(|| C::read(core(), self))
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
        (C::KIND == Some(value.0.kind())).then(|| C::read(core, value))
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
    pub const EMPTY: Environment = Environment(0);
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
    /// Which of a kind's numbers is for this phase: a kind of term and of
    /// value has three, one for each phase.
    const PHASE: u16;
}

impl Phase for Term {
    type Under = Body;
    const PHASE: u16 = 0;
}

impl Phase for Value {
    type Under = Closure;
    const PHASE: u16 = 1;
}

impl Phase for Outline {
    type Under = Outline;
    const PHASE: u16 = 2;
}

/// A part of a term, as a rule about the term is given it: the part, the
/// term it is a part of, and where it stands among the parts of that term,
/// counted in the order the kind names them (`Shaped::map`). A question
/// asked with it (`Part::asked`) keeps its answer and what was found where
/// the part stands, so a rule that finds reads them by the part's name.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Part {
    term: Term,
    of: Term,
    at: u16,
}

impl Part {
    /// The part as a term. A part under a binder is the term under it.
    pub fn term(self) -> Term {
        self.term
    }
    /// A question about this part.
    pub fn asked<Q: Question<Subject = Term>>(self, question: Q) -> At<Q> {
        At { question, part: self }
    }
}

/// A question about a part of the piece being answered.
pub struct At<Q> {
    question: Q,
    part: Part,
}

impl Phase for Part {
    type Under = Part;
    /// A piece seen so is the term: it has the term's number.
    const PHASE: u16 = 0;
}

/// Gives each part of a term its place, in the order the kind names them.
struct Standing {
    of: Term,
    next: u16,
}

impl Standing {
    fn part(&mut self, term: Term) -> Part {
        let at = self.next;
        self.next += 1;
        Part { term, of: self.of, at }
    }
}

impl Parts<Term, Part> for Standing {
    fn piece(&mut self, piece: Term) -> Part {
        self.part(piece)
    }
    fn under(&mut self, body: Body) -> Part {
        self.part(body.0)
    }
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

/// The number of a kind of piece, a constant the file of the kind gives
/// from a first number of its own: the engine's own kinds come first
/// (`FIRST_KIND`). Two kinds given one number are refused when the
/// second is made.
pub trait Numbered {
    const KIND: u16;
}

/// The first number the listing gives.
pub const FIRST_KIND: u16 = 4;

/// What a rule may ask to be given in place of a handle: a piece of one
/// kind, or the handle itself for a piece of any kind.
pub trait Pattern<H: Handle>: Copy + 'static {
    /// The kind it names, or none for a piece of any kind.
    #[doc(hidden)]
    const KIND: Option<u16>;
    /// The name of the kind, for what the engine says.
    #[doc(hidden)]
    const NAME: &'static str;
    #[doc(hidden)]
    fn read(core: &Core, piece: H) -> Self;
}

impl Pattern<Term> for Term {
    const KIND: Option<u16> = None;
    const NAME: &'static str = "anything";
    fn read(_: &Core, piece: Term) -> Term {
        piece
    }
}

impl Pattern<Value> for Value {
    const KIND: Option<u16> = None;
    const NAME: &'static str = "anything";
    fn read(_: &Core, piece: Value) -> Value {
        piece
    }
}

impl Pattern<Written> for Written {
    const KIND: Option<u16> = None;
    const NAME: &'static str = "anything";
    fn read(_: &Core, piece: Written) -> Written {
        piece
    }
}

impl Pattern<Term> for Variable {
    const KIND: Option<u16> = Some(VARIABLE);
    const NAME: &'static str = "variable";
    fn read(_: &Core, piece: Term) -> Variable {
        Variable { index: piece.0.index() }
    }
}

impl Pattern<Value> for Free {
    const KIND: Option<u16> = Some(FREE);
    const NAME: &'static str = "free variable";
    fn read(_: &Core, piece: Value) -> Free {
        Free { level: piece.0.index() }
    }
}

impl Pattern<Term> for Reference {
    const KIND: Option<u16> = Some(REFERENCE);
    const NAME: &'static str = "reference";
    fn read(_: &Core, piece: Term) -> Reference {
        Reference { cell: Cell(piece.0.index()) }
    }
}

impl Pattern<Value> for Waiting {
    const KIND: Option<u16> = Some(WAITING);
    const NAME: &'static str = "empty cell";
    fn read(_: &Core, piece: Value) -> Waiting {
        Waiting { cell: Cell(piece.0.index()) }
    }
}

impl<C: Shaped<Term> + Numbered> Pattern<Term> for C {
    const KIND: Option<u16> = Some(C::KIND);
    const NAME: &'static str = C::NAME;
    fn read(core: &Core, piece: Term) -> C {
        core.read(piece.0)
    }
}

impl<C: Shaped<Value> + Numbered> Pattern<Value> for C {
    const KIND: Option<u16> = Some(C::KIND);
    const NAME: &'static str = C::NAME;
    fn read(core: &Core, piece: Value) -> C {
        core.read(piece.0)
    }
}

impl<C: Wrote + Numbered> Pattern<Written> for C {
    const KIND: Option<u16> = Some(C::KIND);
    const NAME: &'static str = C::NAME;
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
    /// The type of the pieces its store keeps.
    of: TypeId,
    store: Box<dyn Any>,
    /// For each term of the kind, its value where it was evaluated closed
    /// or under the identity of a scope, and that environment.
    values: Vec<Option<(Environment, Value)>>,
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
    #[inline]
    fn kind<C: 'static>(&mut self, kind: u16, name: &'static str) -> u16 {
        if let Some(slot) = self.list.get(kind as usize)
            && slot.of == TypeId::of::<C>()
        {
            return kind;
        }
        while self.list.len() <= kind as usize {
            self.list.push(Kind { name: "", of: TypeId::of::<()>(), store: Box::new(()), values: Vec::new(), term: None, value: None });
        }
        let slot = &mut self.list[kind as usize];
        assert!(slot.of == TypeId::of::<()>(), "two kinds of piece share the number {kind}: `{}` and `{name}`", slot.name);
        let store = Box::new(Store::<C> { items: Vec::new(), found: Map::default() });
        *slot = Kind { name, of: TypeId::of::<C>(), store, values: Vec::new(), term: None, value: None };
        kind
    }
    #[inline]
    fn store<C: 'static>(&mut self, kind: u16) -> &mut Store<C> {
        let slot = &mut self.list[kind as usize];
        debug_assert!(slot.of == TypeId::of::<C>(), "a kind keeps the pieces of one type");
        // The kind's number was given its type when its store was made
        // (`kind`), and two types are refused one number.
        unsafe { &mut *(slot.store.as_mut() as *mut dyn Any as *mut Store<C>) }
    }
}

struct Environments {
    entries: Vec<(Environment, Value)>,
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

/// What a run shares: the pieces, the cells, the values kept and the
/// rules.
pub struct Core {
    kinds: Shared<Kinds>,
    environments: Shared<Environments>,
    cells: Shared<Cells>,
    /// The terms whose values were kept since the first try began, each
    /// with what it kept before.
    values_since: Shared<Vec<(Term, Option<(Environment, Value)>)>>,
    spare: Shared<Vec<Vec<Value>>>,
    /// How a use of a kind steps, by the kind of what it uses.
    steps: Vec<Vec<Option<StepRun>>>,
    scopes: Shared<Map<TypeId, Box<dyn Any>>>,
    /// What features kept for the run, by type.
    #[allow(dead_code, reason = "offered to the features that keep")]
    region: Shared<Vec<(TypeId, Box<dyn Any>)>>,
    attempts: Flag<u32>,
    /// How many times a state or a cell was written: an answer found
    /// while one was is not remembered.
    writes: Flag<u64>,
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
            kinds: Shared::new(kinds),
            environments: Shared::new(Environments { entries: vec![(Environment::EMPTY, nothing)] }),
            cells: Shared::default(),
            values_since: Shared::default(),
            spare: Shared::default(),
            steps: Vec::new(),
            scopes: Shared::default(),
            region: Shared::default(),
            attempts: Flag::new(0),
            writes: Flag::new(0),
            open: Flag::new(0),
            asked: Flag::new(0),
        }
    }

    fn read<C: Copy + 'static>(&self, piece: Piece) -> C {
        let kinds = self.kinds.borrow();
        let slot = &kinds.list[piece.kind() as usize];
        debug_assert!(slot.of == TypeId::of::<C>(), "a piece of another kind");
        // As in `Kinds::store`: the number of a piece's kind is of one type.
        let store = unsafe { &*(slot.store.as_ref() as *const dyn Any as *const Store<C>) };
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
    let kinds = core().kinds.borrow_mut();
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

/// How far a term reaches, and whether it reads a cell.
struct TermReach(u32, bool);

impl Parts<Term, Outline> for TermReach {
    fn piece(&mut self, piece: Term) -> Outline {
        self.0 = self.0.max(piece.0.reach());
        self.1 |= piece.0.waits();
        Outline
    }
    fn under(&mut self, body: Body) -> Outline {
        let reach = body.0.0.reach();
        self.0 = self.0.max(if reach == 0x7fff { reach } else { reach.saturating_sub(1) });
        self.1 |= body.0.0.waits();
        Outline
    }
}

impl Makes for Term {
    fn made<C: Shaped<Term> + Numbered>(core: &Core, construct: C) -> Term {
        let kinds = core.kinds.borrow_mut();
        let kind = kinds.kind::<C>(C::KIND, C::NAME);
        kinds.list[kind as usize].term.get_or_insert(TermKind {
            evaluate: evaluate_shaped::<C>,
            rewrite: rewrite_shaped::<C>,
            parts: term_parts_shaped::<C>,
        });
        if let Some(&piece) = kinds.store::<C>(kind).found.get(&construct) {
            return Term(piece);
        }
        let mut reach = TermReach(0, false);
        construct.map::<Outline>(&mut reach);
        let store = kinds.store::<C>(kind);
        let piece = Piece::new(kind, store.items.len() as u32, reach.0, reach.1);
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
            let kinds = core.kinds.borrow_mut();
            let kind = kinds.kind::<C>(C::KIND, C::NAME);
            kinds.list[kind as usize].value.get_or_insert(ValueKind {
                force: force_shaped::<C>,
                quote: quote_shaped::<C>,
                parts: parts_shaped::<C>,
                alike: alike_shaped::<C>,
                used: used_shaped::<C>,
            });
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
        let kinds = core.kinds.borrow_mut();
        let store = kinds.store::<C>(kind);
        let piece = Piece::new(kind, store.items.len() as u32, measure.reach, waits);
        store.items.push(construct);
        Value(piece)
    }
}

// ----------------------------------------------------------- environments

fn push(core: &Core, environment: Environment, value: Value) -> Environment {
    let all = core.environments.borrow_mut();
    let reach = environment.reach().max(value.0.reach());
    let made = Environment((reach as u64) << 32 | all.entries.len() as u64);
    all.entries.push((environment, value));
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
        let (rest, value) = all.entries[at.index()];
        if index == 0 {
            return value;
        }
        (at, index) = (rest, index - 1);
    }
}

// ------------------------------------------------------------- the cells

/// That a state or a cell is written: what is being answered depends on
/// more than its question, and is not remembered.
fn wrote() {
    let core = core();
    core.writes.set(core.writes.get() + 1);
}

/// An empty cell, made where `depth` variables are open.
pub fn cell(depth: u32) -> Cell {
    wrote();
    let cells = core().cells.borrow_mut();
    cells.content.push(None);
    cells.depth.push(depth);
    cells.deepest = cells.deepest.max(depth);
    Cell(cells.content.len() as u32 - 1)
}

/// Fills a cell. A cell is filled once.
pub fn fill(cell: Cell, value: Value) -> Got<()> {
    wrote();
    let cells = core().cells.borrow_mut();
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
        kind if piece.reach() == 0 || environment.is_identity() => {
            let environment = if piece.reach() == 0 { Environment::EMPTY } else { environment };
            let index = piece.index() as usize;
            let kept = core.kinds.borrow().list[kind as usize].values.get(index).copied().flatten();
            if let Some((at, value)) = kept
                && at == environment
            {
                return value;
            }
            let value = (core.term_kind(kind).evaluate)(core, piece, environment);
            let values = &mut core.kinds.borrow_mut().list[kind as usize].values;
            if values.len() <= index {
                values.resize(index + 1, None);
            }
            values[index] = Some((environment, value));
            if core.attempts.get() > 0 {
                core.values_since.borrow_mut().push((term, kept));
            }
            value
        }
        kind => (core.term_kind(kind).evaluate)(core, piece, environment),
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
/// part that reads no cell is not visited; a part drawn once is written
/// again once for each depth it stands at.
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

// ---------------------------------------------------------------- the region

/// A thing a feature keeps for the run, read by its handle: what a
/// finding holds where it is too large to copy. A handle is plain data;
/// what it names is never changed and lives as long as the run.
#[allow(dead_code, reason = "offered to the features that keep")]
pub struct Kept<T: 'static>(&'static T);

impl<T> Clone for Kept<T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Copy for Kept<T> {}
impl<T> PartialEq for Kept<T> {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self.0, other.0)
    }
}
impl<T> Eq for Kept<T> {}
impl<T> Hash for Kept<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        std::ptr::hash(self.0, state)
    }
}

impl<T> std::ops::Deref for Kept<T> {
    type Target = T;
    fn deref(&self) -> &T {
        self.0
    }
}

/// Keeps a thing for the run.
#[allow(dead_code, reason = "offered to the features that keep")]
pub fn keep<T: 'static>(thing: T) -> Kept<T> {
    let region = core().region.borrow_mut();
    let at = match region.iter().position(|(of, _)| *of == TypeId::of::<T>()) {
        Some(at) => at,
        None => {
            region.push((TypeId::of::<T>(), Box::new(Vec::<Box<T>>::new())));
            region.len() - 1
        }
    };
    // Each type's things are kept under its own type's id, and only there.
    let things = unsafe { &mut *(region[at].1.as_mut() as *mut dyn Any as *mut Vec<Box<T>>) };
    things.push(Box::new(thing));
    let kept: *const T = &**things.last().expect("the thing just kept");
    // A thing kept is boxed and never moved or dropped while the run
    // lasts, and no handle leaves the run (`Engine::run`).
    Kept(unsafe { &*kept })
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
        match self.depth() {
            0 => Environment::EMPTY,
            depth => Environment::identity(depth),
        }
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
        let all = core.scopes.borrow_mut();
        let scopes: &mut Scopes<E> = all
            .entry(TypeId::of::<E>())
            .or_insert_with(|| Box::new(Scopes::<E> { nodes: Vec::new(), found: Map::default() }))
            .downcast_mut()
            .expect("the scopes of one kind of entry");
        if let Some(&node) = scopes.found.get(&(self.0 as usize, entry)) {
            return Ok((Scope(node), variable));
        }
        let entries: Box<[E]> = self.entries().iter().copied().chain([entry]).collect();
        let node = Box::new(ScopeNode { entries });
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
        wrote();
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
        wrote();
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
}

impl<K: Clone + Eq + Hash + 'static, V: 'static> State for Table<K, V> {}

// ---------------------------------------------------------- the questions

/// What a question is asked about: one piece, or two values compared.
pub trait Subject: Copy + Eq + Hash + 'static {
    /// The kinds that choose the rule: of the piece, or of the left and
    /// the right of two.
    #[doc(hidden)]
    fn kinds(self) -> (u16, u16);
    /// The subject with every cell filled since it was made read through.
    #[doc(hidden)]
    fn forced(self, core: &Core) -> Self;
    /// Where answers about the subject are kept: the kind and the index of
    /// one piece that nothing around it decides, or nowhere.
    #[doc(hidden)]
    fn place(self) -> Option<(u16, u32)> {
        None
    }
    /// The subject as a term, where it is one.
    #[doc(hidden)]
    fn term(self) -> Option<Term> {
        None
    }
}

impl Subject for Term {
    #[inline(always)]
    fn kinds(self) -> (u16, u16) {
        (self.0.kind(), ANY)
    }
    #[inline(always)]
    fn forced(self, _: &Core) -> Term {
        self
    }
    #[inline(always)]
    fn place(self) -> Option<(u16, u32)> {
        (self.0.reach() == 0).then(|| (self.0.kind(), self.0.index()))
    }
    #[inline(always)]
    fn term(self) -> Option<Term> {
        Some(self)
    }
}

impl Subject for Written {
    #[inline(always)]
    fn kinds(self) -> (u16, u16) {
        (self.0.kind(), ANY)
    }
    #[inline(always)]
    fn forced(self, _: &Core) -> Written {
        self
    }
}

impl Subject for Value {
    #[inline(always)]
    fn kinds(self) -> (u16, u16) {
        (self.0.kind(), ANY)
    }
    #[inline(always)]
    fn forced(self, core: &Core) -> Value {
        force(core, self)
    }
    #[inline(always)]
    fn place(self) -> Option<(u16, u32)> {
        (self.0.reach() == 0 && !self.0.waits()).then(|| (self.0.kind(), self.0.index()))
    }
}

impl Subject for (Value, Value) {
    #[inline(always)]
    fn kinds(self) -> (u16, u16) {
        (self.0.0.kind(), self.1.0.kind())
    }
    #[inline(always)]
    fn forced(self, core: &Core) -> (Value, Value) {
        (force(core, self.0), force(core, self.1))
    }
}

/// What a rule names in place of its subject: a piece of one kind, the
/// handle for a piece of any kind, or two of these for two values.
pub trait Node<S: Subject>: Copy + 'static {
    /// How much it names: both kinds of two, or the one kind (3), the left
    /// only (2), the right only (1), nothing (0). A rule that names more is
    /// asked first.
    const PRECISION: u8;
    /// The kinds named, for what the engine says of a fault.
    const KINDS: (Option<u16>, Option<u16>);
    const NAMES: (&'static str, &'static str);
    #[doc(hidden)]
    fn read(core: &Core, subject: S) -> Self;
}

impl<P: Pattern<Value>> Node<Value> for P {
    const PRECISION: u8 = if P::KIND.is_some() { 3 } else { 0 };
    const KINDS: (Option<u16>, Option<u16>) = (P::KIND, None);
    const NAMES: (&'static str, &'static str) = (P::NAME, "");
    #[inline(always)]
    fn read(core: &Core, subject: Value) -> P {
        P::read(core, subject)
    }
}

impl<P: Pattern<Written>> Node<Written> for P {
    const PRECISION: u8 = if P::KIND.is_some() { 3 } else { 0 };
    const KINDS: (Option<u16>, Option<u16>) = (P::KIND, None);
    const NAMES: (&'static str, &'static str) = (P::NAME, "");
    #[inline(always)]
    fn read(core: &Core, subject: Written) -> P {
        P::read(core, subject)
    }
}

/// What a rule about a term names in place of the term: a piece of one
/// kind, each part knowing where it stands (`Part`); a variable or a
/// reference, which have no parts; or the term itself, for any kind.
pub trait Parted: Copy + 'static {
    #[doc(hidden)]
    const KIND: Option<u16>;
    #[doc(hidden)]
    const NAME: &'static str;
    #[doc(hidden)]
    fn parted(core: &Core, term: Term) -> Self;
}

impl Parted for Term {
    const KIND: Option<u16> = None;
    const NAME: &'static str = "anything";
    fn parted(_: &Core, term: Term) -> Term {
        term
    }
}

impl Parted for Variable {
    const KIND: Option<u16> = Some(VARIABLE);
    const NAME: &'static str = "variable";
    fn parted(_: &Core, term: Term) -> Variable {
        Variable { index: term.0.index() }
    }
}

impl Parted for Reference {
    const KIND: Option<u16> = Some(REFERENCE);
    const NAME: &'static str = "reference";
    fn parted(_: &Core, term: Term) -> Reference {
        Reference { cell: Cell(term.0.index()) }
    }
}

impl<V: Shaped<Part>> Parted for V
where
    V::In<Term>: Shaped<Term, In<Part> = V> + Numbered,
{
    const KIND: Option<u16> = Some(<V::In<Term> as Numbered>::KIND);
    const NAME: &'static str = <V::In<Term> as Shaped<Term>>::NAME;
    #[inline(always)]
    fn parted(core: &Core, term: Term) -> V {
        let construct: V::In<Term> = core.read(term.0);
        construct.map::<Part>(&mut Standing { of: term, next: 0 })
    }
}

impl<P: Parted> Node<Term> for P {
    const PRECISION: u8 = if P::KIND.is_some() { 3 } else { 0 };
    const KINDS: (Option<u16>, Option<u16>) = (P::KIND, None);
    const NAMES: (&'static str, &'static str) = (P::NAME, "");
    #[inline(always)]
    fn read(core: &Core, subject: Term) -> P {
        P::parted(core, subject)
    }
}

impl<A: Pattern<Value>, B: Pattern<Value>> Node<(Value, Value)> for (A, B) {
    const PRECISION: u8 = match (A::KIND, B::KIND) {
        (Some(_), Some(_)) => 3,
        (Some(_), None) => 2,
        (None, Some(_)) => 1,
        (None, None) => 0,
    };
    const KINDS: (Option<u16>, Option<u16>) = (A::KIND, B::KIND);
    const NAMES: (&'static str, &'static str) = (A::NAME, B::NAME);
    #[inline(always)]
    fn read(core: &Core, subject: (Value, Value)) -> (A, B) {
        (A::read(core, subject.0), B::read(core, subject.1))
    }
}

/// Whether a rule that names these kinds is one for the subject's kinds.
#[inline(always)]
fn named((left, right): (Option<u16>, Option<u16>), (kind, other): (u16, u16)) -> bool {
    left.is_none_or(|left| left == kind) && right.is_none_or(|right| right == other)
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
}

/// What a question does in a language beyond its rules: what every answer
/// passes, whichever rule gave it, and the answer where no rule names the
/// kind. The question's file says it once. A language that cannot satisfy
/// what this asks of it cannot ask the question: the program does not
/// compile.
pub trait Asked<L: Language>: Question {
    fn answered(&self, answer: &Self::Answer, context: &mut Context<L>) -> Got<()> {
        let _ = (answer, context);
        Ok(())
    }
    fn otherwise(self, context: &mut Context<L>) -> Got<Self::Answer>;
}

/// What is asked: a question, or a question about a part of the piece
/// being answered (`Part::asked`). What the features find beside the
/// host's answer about a part is kept where the part stands.
pub trait Asking<L: Language> {
    type Question: Asked<L>;
    #[doc(hidden)]
    fn asking(self) -> (Self::Question, Option<Part>);
}

impl<L: Language, Q: Asked<L>> Asking<L> for Q {
    type Question = Q;
    #[inline(always)]
    fn asking(self) -> (Q, Option<Part>) {
        (self, None)
    }
}

impl<L: Language, Q: Asked<L>> Asking<L> for At<Q> {
    type Question = Q;
    #[inline(always)]
    fn asking(self) -> (Q, Option<Part>) {
        (self.question, Some(self.part))
    }
}

// --------------------------------------------------------------- the rules

/// The functions a language was given, as a list in its type: each rule
/// a plain function, an item of its own type that takes no room. A rule of
/// another question or another kind is a comparison of two constants,
/// and is gone when the program is compiled.
pub trait Rules<L: Language>: Copy + 'static {
    /// The answer of the first rule of this precision that names the
    /// subject's kinds, where one does.
    #[doc(hidden)]
    fn answer<Q: Asked<L>>(self, precision: u8, question: &Q, subject: Q::Subject, context: &mut Context<L>) -> Option<Got<Q::Answer>>;
    /// What every finding finds of a piece the host answered.
    #[doc(hidden)]
    fn find(
        self,
        question: &L::Host,
        answer: &<L::Host as Question>::Answer,
        parts: Answered<'_, L>,
        context: &mut Context<L>,
        found: &mut L::Found,
    ) -> Got<()>;
    /// What every feature sends down to a part of a piece the host is
    /// answering, from what it was sent and the answers of the parts
    /// asked before. Where no rule names the piece, the part is sent what
    /// the piece was.
    #[doc(hidden)]
    fn down(
        self,
        parent: &L::Host,
        from: &L::Down,
        part: <L::Host as Question>::Subject,
        before: Answered<'_, L>,
        context: &mut Context<L>,
        down: &mut L::Down,
    ) -> Got<()>;
    /// Every check of a whole node, in the order the rules were given.
    #[doc(hidden)]
    fn check(self, node: Term, context: &mut Context<L>, found: &mut Vec<String>) -> Got<()>;
    /// How each use steps, for the engine.
    #[doc(hidden)]
    fn steps(self, steps: &mut Vec<StepRule>);
    /// Each rule by its question and the kinds it names, to refuse two
    /// that answer the same.
    #[doc(hidden)]
    fn listed(self, list: &mut Vec<(TypeId, &'static str, (Option<u16>, Option<u16>), (&'static str, &'static str))>);
}

/// No rule.
#[derive(Clone, Copy)]
pub struct Nothing;

impl<L: Language> Rules<L> for Nothing {
    #[inline(always)]
    fn answer<Q: Asked<L>>(self, _: u8, _: &Q, _: Q::Subject, _: &mut Context<L>) -> Option<Got<Q::Answer>> {
        None
    }
    #[inline(always)]
    fn find(self, _: &L::Host, _: &<L::Host as Question>::Answer, _: Answered<'_, L>, _: &mut Context<L>, _: &mut L::Found) -> Got<()> {
        Ok(())
    }
    #[inline(always)]
    fn down(
        self,
        _: &L::Host,
        _: &L::Down,
        _: <L::Host as Question>::Subject,
        _: Answered<'_, L>,
        _: &mut Context<L>,
        _: &mut L::Down,
    ) -> Got<()> {
        Ok(())
    }
    #[inline(always)]
    fn check(self, _: Term, _: &mut Context<L>, _: &mut Vec<String>) -> Got<()> {
        Ok(())
    }
    fn steps(self, _: &mut Vec<StepRule>) {}
    fn listed(self, _: &mut Vec<(TypeId, &'static str, (Option<u16>, Option<u16>), (&'static str, &'static str))>) {}
}

/// A rule that answers a question `Q` for the pieces `N` names.
pub struct Answer<Q, N, F, Rest> {
    function: F,
    rest: Rest,
    of: PhantomData<fn(Q, N)>,
}

impl<Q, N, F: Copy, Rest: Copy> Clone for Answer<Q, N, F, Rest> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<Q, N, F: Copy, Rest: Copy> Copy for Answer<Q, N, F, Rest> {}

impl<L: Language, Q: Asked<L>, N: Node<Q::Subject>, F, Rest: Rules<L>> Rules<L> for Answer<Q, N, F, Rest>
where
    F: Fn(Q, N, &mut Context<L>) -> Got<Q::Answer> + Copy + 'static,
{
    #[inline(always)]
    fn answer<Asked_: Asked<L>>(
        self,
        precision: u8,
        question: &Asked_,
        subject: Asked_::Subject,
        context: &mut Context<L>,
    ) -> Option<Got<Asked_::Answer>> {
        if TypeId::of::<Asked_>() == TypeId::of::<Q>() && N::PRECISION == precision && named(N::KINDS, subject.kinds()) {
            // The two questions are one type: their type ids are equal.
            let question: &Q = unsafe { &*(question as *const Asked_ as *const Q) };
            let subject: Q::Subject = unsafe { std::mem::transmute_copy(&subject) };
            let answer = std::mem::ManuallyDrop::new((self.function)(question.clone(), N::read(core(), subject), context));
            return Some(unsafe { std::mem::transmute_copy(&*answer) });
        }
        self.rest.answer(precision, question, subject, context)
    }
    #[inline(always)]
    fn find(
        self,
        question: &L::Host,
        answer: &<L::Host as Question>::Answer,
        parts: Answered<'_, L>,
        context: &mut Context<L>,
        found: &mut L::Found,
    ) -> Got<()> {
        self.rest.find(question, answer, parts, context, found)
    }
    #[inline(always)]
    fn down(
        self,
        parent: &L::Host,
        from: &L::Down,
        part: <L::Host as Question>::Subject,
        before: Answered<'_, L>,
        context: &mut Context<L>,
        down: &mut L::Down,
    ) -> Got<()> {
        self.rest.down(parent, from, part, before, context, down)
    }
    #[inline(always)]
    fn check(self, node: Term, context: &mut Context<L>, found: &mut Vec<String>) -> Got<()> {
        self.rest.check(node, context, found)
    }
    fn steps(self, steps: &mut Vec<StepRule>) {
        self.rest.steps(steps)
    }
    fn listed(self, list: &mut Vec<(TypeId, &'static str, (Option<u16>, Option<u16>), (&'static str, &'static str))>) {
        self.rest.listed(list);
        list.push((TypeId::of::<Q>(), Q::VERB, N::KINDS, N::NAMES));
    }
}

/// What the parts of a piece came to while the host answered it: for
/// each question the host asked, where the part it was about stands in
/// the piece (nowhere, for a question about a term that is no part of it),
/// its answer and what the features found.
pub struct Answered<'p, L: Language> {
    entries: &'p [PartFound<L>],
}

type PartFound<L> = (Option<u16>, <<L as Language>::Host as Question>::Answer, <L as Language>::Found);

impl<L: Language> Clone for Answered<'_, L> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<L: Language> Copy for Answered<'_, L> {}

/// What was found of a part of a piece: the answer the host gave of it
/// and what a feature found, where the host asked about it. A rule that
/// finds is given its piece with this in place of each part.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Below<A, T>(Option<(A, T)>);

#[allow(dead_code, reason = "offered to the features that find")]
impl<A: Copy, T: Copy> Below<A, T> {
    /// The answer and the finding together, or nothing where the host did
    /// not ask about the part: for a rule of a kind whose parts the host
    /// may leave unasked, which says what that means.
    pub fn asked(self) -> Option<(A, T)> {
        self.0
    }
    /// What the host answered of the part. A rule that reads it of a part
    /// the host did not ask about has no answer: the piece is refused.
    pub fn answer(self) -> Got<A> {
        self.0.map(|(answer, _)| answer).ok_or(UNASKED)
    }
    /// What the feature found of the part. A rule that reads it of a part
    /// the host did not ask about has no answer: the piece is refused.
    pub fn found(self) -> Got<T> {
        self.0.map(|(_, found)| found).ok_or(UNASKED)
    }
}

const UNASKED: Stop = Stop::Wrong("a rule reads what was found of a part that was not asked about");

impl<A: Copy + Eq + Hash + 'static, T: Copy + Eq + Hash + 'static> Phase for Below<A, T> {
    type Under = Below<A, T>;
    const PHASE: u16 = 2;
}

/// What a rule that finds is given in place of a piece: the piece of the
/// kind it names (`Of`), each part replaced by what was found of it. A
/// kind with no parts is given as it is.
pub trait Seen<A, T>: Sized + 'static {
    /// The kind of piece seen so.
    type Of: Pattern<Term>;
    #[doc(hidden)]
    fn seen<F>(core: &Core, piece: Term, parts: &[(Option<u16>, A, F)], get: impl Fn(&F) -> T) -> Self;
}

impl<A: Copy + Eq + Hash + 'static, T: Copy + Eq + Hash + 'static, V: Shaped<Below<A, T>>> Seen<A, T> for V
where
    V::In<Term>: Shaped<Term, In<Below<A, T>> = V> + Numbered,
{
    type Of = V::In<Term>;
    #[inline(always)]
    fn seen<F>(core: &Core, piece: Term, parts: &[(Option<u16>, A, F)], get: impl Fn(&F) -> T) -> V {
        let construct: V::In<Term> = core.read(piece.0);
        construct.map::<Below<A, T>>(&mut Filling { parts, get, next: 0 })
    }
}

impl<A: 'static, T: 'static> Seen<A, T> for Variable {
    type Of = Variable;
    #[inline(always)]
    fn seen<F>(_: &Core, piece: Term, _: &[(Option<u16>, A, F)], _: impl Fn(&F) -> T) -> Variable {
        Variable { index: piece.0.index() }
    }
}

/// Each part of a piece given what was asked of it, by where it stands:
/// the parts are counted in the order the kind names them, as `Standing`
/// counted them for the host's rule. A part asked about twice is given the
/// last.
struct Filling<'p, A, F, G> {
    parts: &'p [(Option<u16>, A, F)],
    get: G,
    next: u16,
}

impl<A: Copy, F, T, G: Fn(&F) -> T> Filling<'_, A, F, G> {
    fn part(&mut self) -> Below<A, T> {
        let at = Some(self.next);
        self.next += 1;
        Below(self.parts.iter().rev().find(|(asked, _, _)| *asked == at).map(|(_, answer, found)| (*answer, (self.get)(found))))
    }
}

impl<A: Copy + Eq + Hash + 'static, F, T: Copy + Eq + Hash + 'static, G: Fn(&F) -> T> Parts<Term, Below<A, T>> for Filling<'_, A, F, G> {
    fn piece(&mut self, _: Term) -> Below<A, T> {
        self.part()
    }
    fn under(&mut self, _: Body) -> Below<A, T> {
        self.part()
    }
}

/// A rule of a finding: what it finds of the pieces `N` names, from what
/// the host answered and what it found of the parts. Its finds are of the
/// type `T`, kept in the language's finds where `I` says.
#[allow(dead_code, reason = "offered to the features that find")]
pub struct Find<N, T, I, F, Rest> {
    function: F,
    rest: Rest,
    of: PhantomData<fn(N, T, I)>,
}

impl<N, T, I, F: Copy, Rest: Copy> Clone for Find<N, T, I, F, Rest> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<N, T, I, F: Copy, Rest: Copy> Copy for Find<N, T, I, F, Rest> {}

impl<L: Language, N: Seen<<L::Host as Question>::Answer, T>, T: Copy + 'static, I: 'static, F, Rest: Rules<L>> Rules<L>
    for Find<N, T, I, F, Rest>
where
    L::Host: Question<Subject = Term>,
    L::Found: Has<T, I>,
    F: Fn(&L::Host, N, &<L::Host as Question>::Answer, &mut Context<L>) -> Got<T> + Copy + 'static,
{
    #[inline(always)]
    fn answer<Q: Asked<L>>(self, precision: u8, question: &Q, subject: Q::Subject, context: &mut Context<L>) -> Option<Got<Q::Answer>> {
        self.rest.answer(precision, question, subject, context)
    }
    #[inline(always)]
    fn find(
        self,
        question: &L::Host,
        answer: &<L::Host as Question>::Answer,
        parts: Answered<'_, L>,
        context: &mut Context<L>,
        found: &mut L::Found,
    ) -> Got<()> {
        self.rest.find(question, answer, parts, context, found)?;
        let subject = question.subject();
        if named((N::Of::KIND, None), subject.kinds()) {
            let view = N::seen(core(), subject, parts.entries, |all: &L::Found| *all.of_finds());
            *found.of_finds_mut() = (self.function)(question, view, answer, context)?;
        }
        Ok(())
    }
    #[inline(always)]
    fn down(
        self,
        parent: &L::Host,
        from: &L::Down,
        part: <L::Host as Question>::Subject,
        before: Answered<'_, L>,
        context: &mut Context<L>,
        down: &mut L::Down,
    ) -> Got<()> {
        self.rest.down(parent, from, part, before, context, down)
    }
    #[inline(always)]
    fn check(self, node: Term, context: &mut Context<L>, found: &mut Vec<String>) -> Got<()> {
        self.rest.check(node, context, found)
    }
    fn steps(self, steps: &mut Vec<StepRule>) {
        self.rest.steps(steps)
    }
    fn listed(self, list: &mut Vec<(TypeId, &'static str, (Option<u16>, Option<u16>), (&'static str, &'static str))>) {
        self.rest.listed(list)
    }
}

/// A rule that sends down: what a feature sends to a part of the pieces
/// `N` names, of the type `T`, kept in the language's downs where `I`
/// says.
pub struct Sends<N, T, I, F, Rest> {
    function: F,
    rest: Rest,
    of: PhantomData<fn(N, T, I)>,
}

impl<N, T, I, F: Copy, Rest: Copy> Clone for Sends<N, T, I, F, Rest> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<N, T, I, F: Copy, Rest: Copy> Copy for Sends<N, T, I, F, Rest> {}

impl<L: Language, N: Seen<<L::Host as Question>::Answer, L::Found>, T: 'static, I: 'static, F, Rest: Rules<L>> Rules<L>
    for Sends<N, T, I, F, Rest>
where
    L::Host: Question<Subject = Term>,
    L::Down: Has<T, I>,
    F: Fn(&L::Host, &T, N, Term, &mut Context<L>) -> Got<T> + Copy + 'static,
{
    #[inline(always)]
    fn answer<Q: Asked<L>>(self, precision: u8, question: &Q, subject: Q::Subject, context: &mut Context<L>) -> Option<Got<Q::Answer>> {
        self.rest.answer(precision, question, subject, context)
    }
    #[inline(always)]
    fn find(
        self,
        question: &L::Host,
        answer: &<L::Host as Question>::Answer,
        parts: Answered<'_, L>,
        context: &mut Context<L>,
        found: &mut L::Found,
    ) -> Got<()> {
        self.rest.find(question, answer, parts, context, found)
    }
    #[inline(always)]
    fn down(
        self,
        parent: &L::Host,
        from: &L::Down,
        part: <L::Host as Question>::Subject,
        before: Answered<'_, L>,
        context: &mut Context<L>,
        down: &mut L::Down,
    ) -> Got<()> {
        self.rest.down(parent, from, part, before, context, down)?;
        let subject = parent.subject();
        if named((N::Of::KIND, None), subject.kinds()) {
            let view = N::seen(core(), subject, before.entries, |all: &L::Found| *all);
            *down.of_finds_mut() = (self.function)(parent, from.of_finds(), view, part, context)?;
        }
        Ok(())
    }
    #[inline(always)]
    fn check(self, node: Term, context: &mut Context<L>, found: &mut Vec<String>) -> Got<()> {
        self.rest.check(node, context, found)
    }
    fn steps(self, steps: &mut Vec<StepRule>) {
        self.rest.steps(steps)
    }
    fn listed(self, list: &mut Vec<(TypeId, &'static str, (Option<u16>, Option<u16>), (&'static str, &'static str))>) {
        self.rest.listed(list)
    }
}

/// Two lists side by side: what a language had, and what a plugin gave
/// it. Each plugin's rules are a list of their own, so no list is deeper
/// than one plugin's.
#[derive(Clone, Copy)]
pub struct Both<A, B>(A, B);

impl<L: Language, A: Rules<L>, B: Rules<L>> Rules<L> for Both<A, B> {
    #[inline(always)]
    fn answer<Q: Asked<L>>(self, precision: u8, question: &Q, subject: Q::Subject, context: &mut Context<L>) -> Option<Got<Q::Answer>> {
        match self.0.answer(precision, question, subject, context) {
            None => self.1.answer(precision, question, subject, context),
            answer => answer,
        }
    }
    #[inline(always)]
    fn find(
        self,
        question: &L::Host,
        answer: &<L::Host as Question>::Answer,
        parts: Answered<'_, L>,
        context: &mut Context<L>,
        found: &mut L::Found,
    ) -> Got<()> {
        self.0.find(question, answer, parts, context, found)?;
        self.1.find(question, answer, parts, context, found)
    }
    #[inline(always)]
    fn down(
        self,
        parent: &L::Host,
        from: &L::Down,
        part: <L::Host as Question>::Subject,
        before: Answered<'_, L>,
        context: &mut Context<L>,
        down: &mut L::Down,
    ) -> Got<()> {
        self.0.down(parent, from, part, before, context, down)?;
        self.1.down(parent, from, part, before, context, down)
    }
    fn check(self, node: Term, context: &mut Context<L>, found: &mut Vec<String>) -> Got<()> {
        self.0.check(node, context, found)?;
        self.1.check(node, context, found)
    }
    fn steps(self, steps: &mut Vec<StepRule>) {
        self.0.steps(steps);
        self.1.steps(steps)
    }
    fn listed(self, list: &mut Vec<(TypeId, &'static str, (Option<u16>, Option<u16>), (&'static str, &'static str))>) {
        self.0.listed(list);
        self.1.listed(list)
    }
}

/// A check of a whole node: it may ask anything, and says what it found,
/// or refuses.
pub struct Check<F, Rest> {
    function: F,
    rest: Rest,
}

impl<F: Copy, Rest: Copy> Clone for Check<F, Rest> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<F: Copy, Rest: Copy> Copy for Check<F, Rest> {}

impl<L: Language, F, Rest: Rules<L>> Rules<L> for Check<F, Rest>
where
    F: Fn(Term, &mut Context<L>) -> Got<Option<String>> + Copy + 'static,
{
    #[inline(always)]
    fn answer<Q: Asked<L>>(self, precision: u8, question: &Q, subject: Q::Subject, context: &mut Context<L>) -> Option<Got<Q::Answer>> {
        self.rest.answer(precision, question, subject, context)
    }
    #[inline(always)]
    fn find(
        self,
        question: &L::Host,
        answer: &<L::Host as Question>::Answer,
        parts: Answered<'_, L>,
        context: &mut Context<L>,
        found: &mut L::Found,
    ) -> Got<()> {
        self.rest.find(question, answer, parts, context, found)
    }
    #[inline(always)]
    fn down(
        self,
        parent: &L::Host,
        from: &L::Down,
        part: <L::Host as Question>::Subject,
        before: Answered<'_, L>,
        context: &mut Context<L>,
        down: &mut L::Down,
    ) -> Got<()> {
        self.rest.down(parent, from, part, before, context, down)
    }
    fn check(self, node: Term, context: &mut Context<L>, found: &mut Vec<String>) -> Got<()> {
        self.rest.check(node, context, found)?;
        found.extend((self.function)(node, context)?);
        Ok(())
    }
    fn steps(self, steps: &mut Vec<StepRule>) {
        self.rest.steps(steps)
    }
    fn listed(self, list: &mut Vec<(TypeId, &'static str, (Option<u16>, Option<u16>), (&'static str, &'static str))>) {
        self.rest.listed(list)
    }
}

/// How uses of a kind step, given to the engine.
pub struct Steps<Rest> {
    steps: fn() -> Vec<StepRule>,
    rest: Rest,
}

impl<Rest: Copy> Clone for Steps<Rest> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<Rest: Copy> Copy for Steps<Rest> {}

impl<L: Language, Rest: Rules<L>> Rules<L> for Steps<Rest> {
    #[inline(always)]
    fn answer<Q: Asked<L>>(self, precision: u8, question: &Q, subject: Q::Subject, context: &mut Context<L>) -> Option<Got<Q::Answer>> {
        self.rest.answer(precision, question, subject, context)
    }
    #[inline(always)]
    fn find(
        self,
        question: &L::Host,
        answer: &<L::Host as Question>::Answer,
        parts: Answered<'_, L>,
        context: &mut Context<L>,
        found: &mut L::Found,
    ) -> Got<()> {
        self.rest.find(question, answer, parts, context, found)
    }
    #[inline(always)]
    fn down(
        self,
        parent: &L::Host,
        from: &L::Down,
        part: <L::Host as Question>::Subject,
        before: Answered<'_, L>,
        context: &mut Context<L>,
        down: &mut L::Down,
    ) -> Got<()> {
        self.rest.down(parent, from, part, before, context, down)
    }
    #[inline(always)]
    fn check(self, node: Term, context: &mut Context<L>, found: &mut Vec<String>) -> Got<()> {
        self.rest.check(node, context, found)
    }
    fn steps(self, steps: &mut Vec<StepRule>) {
        self.rest.steps(steps);
        steps.extend((self.steps)());
    }
    fn listed(self, list: &mut Vec<(TypeId, &'static str, (Option<u16>, Option<u16>), (&'static str, &'static str))>) {
        self.rest.listed(list)
    }
}

// ------------------------------------------------------------ the language

/// A language: a type the listing names, whose `build` gives it its
/// features, as a Bevy app is given plugins. Its rules are the list `build`
/// returns, in its type.
pub trait Language: Sized + 'static {
    /// The question that walks the pieces, beside whose answers the
    /// findings find.
    type Host: Question;
    /// What every finding finds of a piece, side by side: plain data, so
    /// that handing it from a part to its piece frees nothing. What is
    /// too large to copy is kept in the run's region (`keep`).
    type Found: Copy + Default + Eq + Hash + 'static;
    /// What every feature sends down to the parts of a piece, side by
    /// side. The root of a question nobody asked inside a piece is sent
    /// the default.
    type Down: Clone + Default + Eq + Hash + 'static;
    fn build() -> impl Rules<Self>;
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
    /// pieces its second parameter names.
    pub fn answer<Q: Asked<L>, N: Node<Q::Subject>, F>(self, function: F) -> App<L, Answer<Q, N, F, R>>
    where
        F: Fn(Q, N, &mut Context<L>) -> Got<Q::Answer> + Copy + 'static,
    {
        App { rules: Answer { function, rest: self.rules, of: PhantomData }, language: PhantomData }
    }
    /// Gives the language what a finding finds of the pieces `N` names.
    #[allow(dead_code, reason = "offered to the features that find")]
    pub fn find<N: Seen<<L::Host as Question>::Answer, T>, T: Copy + 'static, I: 'static, F>(
        self,
        function: F,
    ) -> App<L, Find<N, T, I, F, R>>
    where
        L::Found: Has<T, I>,
        F: Fn(&L::Host, N, &<L::Host as Question>::Answer, &mut Context<L>) -> Got<T> + Copy + 'static,
    {
        App { rules: Find { function, rest: self.rules, of: PhantomData }, language: PhantomData }
    }
    /// Gives the language what a feature sends down to a part of the
    /// pieces `N` names.
    #[allow(dead_code, reason = "offered to the features that send down")]
    pub fn down<N: Seen<<L::Host as Question>::Answer, L::Found>, T: 'static, I: 'static, F>(
        self,
        function: F,
    ) -> App<L, Sends<N, T, I, F, R>>
    where
        L::Down: Has<T, I>,
        F: Fn(&L::Host, &T, N, Term, &mut Context<L>) -> Got<T> + Copy + 'static,
    {
        App { rules: Sends { function, rest: self.rules, of: PhantomData }, language: PhantomData }
    }
    /// Gives the language a check of a whole node.
    pub fn check<F>(self, function: F) -> App<L, Check<F, R>>
    where
        F: Fn(Term, &mut Context<L>) -> Got<Option<String>> + Copy + 'static,
    {
        App { rules: Check { function, rest: self.rules }, language: PhantomData }
    }
    /// Gives the engine how uses of the language's kinds step.
    pub fn steps(self, steps: fn() -> Vec<StepRule>) -> App<L, Steps<R>> {
        App { rules: Steps { steps, rest: self.rules }, language: PhantomData }
    }
}

impl<L, R: Copy> Clone for App<L, R> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<L, R: Copy> Copy for App<L, R> {}

impl<L: Language, R: Rules<L>> Rules<L> for App<L, R> {
    #[inline(always)]
    fn answer<Q: Asked<L>>(self, precision: u8, question: &Q, subject: Q::Subject, context: &mut Context<L>) -> Option<Got<Q::Answer>> {
        self.rules.answer(precision, question, subject, context)
    }
    #[inline(always)]
    fn find(
        self,
        question: &L::Host,
        answer: &<L::Host as Question>::Answer,
        parts: Answered<'_, L>,
        context: &mut Context<L>,
        found: &mut L::Found,
    ) -> Got<()> {
        self.rules.find(question, answer, parts, context, found)
    }
    #[inline(always)]
    fn down(
        self,
        parent: &L::Host,
        from: &L::Down,
        part: <L::Host as Question>::Subject,
        before: Answered<'_, L>,
        context: &mut Context<L>,
        down: &mut L::Down,
    ) -> Got<()> {
        self.rules.down(parent, from, part, before, context, down)
    }
    #[inline(always)]
    fn check(self, node: Term, context: &mut Context<L>, found: &mut Vec<String>) -> Got<()> {
        self.rules.check(node, context, found)
    }
    fn steps(self, steps: &mut Vec<StepRule>) {
        self.rules.steps(steps)
    }
    fn listed(self, list: &mut Vec<(TypeId, &'static str, (Option<u16>, Option<u16>), (&'static str, &'static str))>) {
        self.rules.listed(list)
    }
}

/// Two rules of a language that answer one question for the same kinds.
pub fn faults<L: Language>() -> Vec<String> {
    let mut list = Vec::new();
    L::build().listed(&mut list);
    let mut faults = Vec::new();
    for (at, (question, verb, kinds, names)) in list.iter().enumerate() {
        if list[..at].iter().any(|(other, _, named, _)| other == question && named == kinds) {
            faults.push(match names.1 {
                "" => format!("two rules {verb} a `{}`", names.0),
                _ => format!("two rules {verb} a `{}` with a `{}`", names.0, names.1),
            });
        }
    }
    faults
}

/// How uses step in a language, for the engine.
pub fn steps<L: Language>() -> Vec<StepRule> {
    let mut steps = Vec::new();
    L::build().steps(&mut steps);
    steps
}

/// A list of finds that holds one of type `T`, at the place `I`.
#[allow(dead_code, reason = "offered to the features that find")]
pub trait Has<T, I> {
    fn of_finds(&self) -> &T;
    fn of_finds_mut(&mut self) -> &mut T;
}

/// The places in a list of finds.
pub struct First;
pub struct Second;

impl<T> Has<T, First> for T {
    fn of_finds(&self) -> &T {
        self
    }
    fn of_finds_mut(&mut self) -> &mut T {
        self
    }
}

impl<T, U> Has<T, Second> for (U, T) {
    fn of_finds(&self) -> &T {
        &self.1
    }
    fn of_finds_mut(&mut self) -> &mut T {
        &mut self.1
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

/// The answers of one question remembered in a context, by the question
/// and what it was sent.
struct Remembered<Q: Question, D, F> {
    /// By the kind of the subject, then its index among the pieces of the
    /// kind: the question last answered about it, what it was sent, the
    /// answer, what it required and what was found.
    places: Vec<Vec<Option<Entry<Q, D, F>>>>,
    /// The places filled, in order, each with what it held before: what a
    /// failed try puts back.
    filled: Vec<((u16, u32), Option<Entry<Q, D, F>>)>,
}

type Entry<Q, D, F> = (Q, D, <Q as Question>::Answer, Option<Rc<Conditions>>, F);

impl<Q: Question, D: Eq, F> Remembered<Q, D, F> {
    #[inline(always)]
    fn at(&self, (kind, index): (u16, u32), question: &Q, down: &D) -> Option<&Entry<Q, D, F>> {
        let entry = self.places.get(kind as usize)?.get(index as usize)?.as_ref()?;
        (entry.0 == *question && entry.1 == *down).then_some(entry)
    }
    fn keep(&mut self, (kind, index): (u16, u32), entry: Entry<Q, D, F>) {
        let (kind, index) = (kind as usize, index as usize);
        if self.places.len() <= kind {
            self.places.resize_with(kind + 1, Vec::new);
        }
        let row = &mut self.places[kind];
        if row.len() <= index {
            row.resize_with(index + 1, || None);
        }
        let before = row[index].replace(entry);
        self.filled.push(((kind as u16, index as u32), before));
    }
}

impl<Q: Question, D: 'static, F: 'static> Container for Remembered<Q, D, F> {
    fn mark(&self) -> usize {
        self.filled.len()
    }
    fn back(&mut self, mark: usize) {
        for ((kind, index), before) in self.filled.drain(mark..).rev() {
            self.places[kind as usize][index as usize] = before;
        }
    }
}

/// Where a language's questions are asked: the answers it remembers, the
/// states its features keep, what the answer being found required, and
/// what was found of the parts of the pieces being answered.
pub struct Context<L: Language> {
    /// The answers remembered, by question.
    remembered: Vec<(TypeId, Box<dyn Container>)>,
    states: Vec<(TypeId, Box<dyn Container>)>,
    items: Vec<Rc<dyn Any>>,
    parts: Vec<Rc<Conditions>>,
    found: Vec<PartFound<L>>,
    /// The term the host is answering about, the innermost: the piece a
    /// part asked about is a part of.
    answering: Option<Term>,
    /// The host questions being answered, the innermost last: each with
    /// what it was sent and where the finds of its parts begin.
    hosts: Vec<(L::Host, L::Down, usize)>,
    /// The open variables, each with its type.
    scope: Scope<Value>,
}

impl<L: Language> Default for Context<L> {
    fn default() -> Self {
        Context {
            remembered: Vec::new(),
            states: Vec::new(),
            items: Vec::new(),
            parts: Vec::new(),
            found: Vec::new(),
            answering: None,
            hosts: Vec::new(),
            scope: Scope::empty(),
        }
    }
}

impl<L: Language> Context<L> {
    pub fn new() -> Context<L> {
        Context::default()
    }

    /// Asks a question in this language. An answer remembered is given
    /// again with what it required and found; otherwise the rule that
    /// names the subject's kinds most precisely answers, or what the
    /// question says where none does. Every answer passes what the
    /// question says of all answers; what it required goes up with it;
    /// the findings find beside the host's answers; and the answer is
    /// remembered where the question says so.
    #[inline]
    pub fn ask<A: Asking<L>>(&mut self, asking: A) -> Got<<A::Question as Question>::Answer> {
        let (question, part) = asking.asking();
        self.answer(question, part)
    }

    /// Asks the host's question and gives, with its answer, what the
    /// features found.
    #[allow(dead_code, reason = "offered to the features that find")]
    pub fn ask_with_findings(&mut self, question: L::Host) -> Got<(<L::Host as Question>::Answer, L::Found)>
    where
        L::Host: Asked<L>,
    {
        let answer = self.answer(question, None)?;
        // The host's answer leaves its entry last.
        let (_, _, found) = self.found.last().expect("the host's answer leaves what was found of it");
        Ok((answer, *found))
    }

    /// The answer to a question; `part` is the part of the piece being
    /// answered that the host's question is about, where it is about one.
    #[inline]
    fn answer<Q: Asked<L>>(&mut self, question: Q, part: Option<Part>) -> Got<Q::Answer> {
        let core = core();
        let question = question.alone();
        let place = question.subject().place();
        if place.is_none() && as_host::<L, Q>(&question).is_none() {
            let _open = core.deeper()?;
            let subject = question.subject().forced(core);
            let rules = L::build();
            let mut answer = None;
            for precision in [3, 2, 1, 0] {
                answer = rules.answer(precision, &question, subject, self);
                if answer.is_some() {
                    break;
                }
            }
            let answer = match answer {
                Some(answer) => answer?,
                None => question.clone().otherwise(self)?,
            };
            question.answered(&answer, self)?;
            return Ok(answer);
        }
        let host = as_host::<L, Q>(&question).cloned();
        let at = match part {
            None => None,
            Some(part) if question.subject().term() != Some(part.term) => {
                return Err(Stop::Wrong("a part is asked about with a question about another term"));
            }
            Some(part) if self.answering != Some(part.of) => {
                return Err(Stop::Wrong("a part is asked about where its piece is not being answered"));
            }
            Some(part) => Some(part.at),
        };
        let down = match &host {
            Some(host) if sends::<L>() => self.sent(host)?,
            _ => L::Down::default(),
        };
        let key = (question.clone(), down);
        let remembered = place.and_then(|place| {
            let (_, _, answer, conditions, found) = self.remembered::<Q>().at(place, &key.0, &key.1)?;
            Some((answer.clone(), conditions.clone(), found.clone()))
        });
        if let Some((answer, conditions, found)) = remembered {
            if let Some(conditions) = conditions {
                self.parts.push(conditions);
            }
            if host.is_some() {
                self.found.push((at, host_answer::<L, Q>(&answer).clone(), found));
            }
            return Ok(answer);
        }
        let _open = core.deeper()?;
        let marks = (self.items.len(), self.parts.len(), self.found.len());
        let writes = core.writes.get();
        let subject = question.subject().forced(core);
        let rules = L::build();
        if let Some(host) = &host
            && sends::<L>()
        {
            self.hosts.push((host.clone(), key.1.clone(), marks.2));
        }
        let around = self.answering;
        if host.is_some() {
            self.answering = subject.term();
        }
        let mut answer = None;
        for precision in [3, 2, 1, 0] {
            answer = rules.answer(precision, &question, subject, self);
            if answer.is_some() {
                break;
            }
        }
        self.answering = around;
        if host.is_some() && sends::<L>() {
            self.hosts.pop();
        }
        let answer = match answer {
            Some(answer) => answer,
            None => question.clone().otherwise(self),
        };
        let answer = answer.and_then(|answer| question.answered(&answer, self).map(|()| answer));
        let conditions = self.sealed(marks.0, marks.1);
        let answer = match answer {
            Ok(answer) => answer,
            Err(stop) => {
                self.found.truncate(marks.2);
                return Err(stop);
            }
        };
        let mut found = L::Found::default();
        if let Some(host) = as_host::<L, Q>(&question) {
            let entries = std::mem::take(&mut self.found);
            let host_answer = host_answer::<L, Q>(&answer);
            let finds = rules.find(host, host_answer, Answered { entries: &entries[marks.2..] }, self, &mut found);
            self.found = entries;
            self.found.truncate(marks.2);
            finds?;
            self.found.push((at, host_answer.clone(), found));
        }
        if let Some(conditions) = &conditions {
            self.parts.push(conditions.clone());
        }
        if let Some(place) = place
            && core.writes.get() == writes
        {
            self.remembered::<Q>().keep(place, (key.0, key.1, answer.clone(), conditions, found));
        }
        Ok(answer)
    }

    /// What a host question is sent: by the features, from the piece being
    /// answered around it; the default where none is.
    fn sent(&mut self, part: &L::Host) -> Got<L::Down> {
        let Some((parent, from, start)) = self.hosts.last().cloned() else { return Ok(L::Down::default()) };
        let mut down = from.clone();
        let entries = std::mem::take(&mut self.found);
        let sent = L::build().down(&parent, &from, part.subject(), Answered { entries: &entries[start..] }, self, &mut down);
        let added = std::mem::replace(&mut self.found, entries);
        self.found.extend(added);
        sent.map(|()| down)
    }

    /// The open variables, each with its type.
    pub fn scope(&self) -> Scope<Value> {
        self.scope
    }

    /// What a term comes to with the open variables as they are.
    pub fn value(&self, term: Term) -> Value {
        evaluate(term, self.scope.environment())
    }

    /// Runs `inside` with one more variable open, of this type, and gives
    /// it the variable. A question asked inside about a piece that
    /// mentions the variable is answered there and not remembered; one
    /// about a closed piece is the same whatever is open.
    pub fn bind<T>(&mut self, type_: Value, inside: impl FnOnce(&mut Context<L>, Value) -> Got<T>) -> Got<T> {
        let (scope, variable) = self.scope.bind(type_)?;
        self.within(scope, |context| inside(context, variable))
    }

    /// Runs `inside` with these variables open: a walk that opens several
    /// in turn makes its scopes (`Scope::bind`) and runs here once.
    pub fn within<T>(&mut self, scope: Scope<Value>, inside: impl FnOnce(&mut Context<L>) -> Got<T>) -> Got<T> {
        let outer = std::mem::replace(&mut self.scope, scope);
        let answer = inside(self);
        self.scope = outer;
        answer
    }

    /// What was required since the marks, as one part.
    fn sealed(&mut self, items: usize, parts: usize) -> Option<Rc<Conditions>> {
        if self.items.len() == items && self.parts.len() == parts {
            return None;
        }
        let items: Vec<Rc<dyn Any>> = self.items.drain(items..).collect();
        let parts: Vec<Rc<Conditions>> = self.parts.drain(parts..).collect();
        match (items.is_empty(), parts.len()) {
            (true, 1) => parts.into_iter().next(),
            _ => Some(Rc::new(Conditions { items, parts })),
        }
    }

    fn remembered<Q: Question>(&mut self) -> &mut Remembered<Q, L::Down, L::Found> {
        let at = match self.remembered.iter().position(|(of, _)| *of == TypeId::of::<Q>()) {
            Some(at) => at,
            None => {
                self.remembered
                    .push((TypeId::of::<Q>(), Box::new(Remembered::<Q, L::Down, L::Found> { places: Vec::new(), filled: Vec::new() })));
                self.remembered.len() - 1
            }
        };
        // Each question's answers are kept under its own type's id, and only
        // there.
        unsafe { &mut *(self.remembered[at].1.as_mut() as *mut dyn Container as *mut Remembered<Q, L::Down, L::Found>) }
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
        let take =
            |items: &[Rc<dyn Any>], found: &mut Vec<C>| found.extend(items.iter().filter_map(|item| item.downcast_ref::<C>()).cloned());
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

    /// The state of this type the features keep in this context.
    pub fn state<S: State>(&mut self) -> &mut S {
        let at = match self.states.iter().position(|(of, _)| *of == TypeId::of::<S>()) {
            Some(at) => at,
            None => {
                self.states.push((TypeId::of::<S>(), Box::new(S::default())));
                self.states.len() - 1
            }
        };
        // Each state is kept under its own type's id, and only there.
        unsafe { &mut *(self.states[at].1.as_mut() as *mut dyn Container as *mut S) }
    }

    /// Runs `inside`, and where it has no answer takes back all it did:
    /// the cells it filled, the answers remembered since, every state, and
    /// what it required and found.
    pub fn attempt<T, E>(&mut self, inside: impl FnOnce(&mut Context<L>) -> Result<T, E>) -> Result<T, E> {
        let core = core();
        let tried = core.begin();
        let remembered: Vec<usize> = self.remembered.iter().map(|(_, held)| held.mark()).collect();
        let states: Vec<usize> = self.states.iter().map(|(_, state)| state.mark()).collect();
        let marks = (self.items.len(), self.parts.len(), self.found.len());
        let answer = inside(self);
        if answer.is_err() {
            self.remembered.truncate(remembered.len());
            for ((_, held), mark) in self.remembered.iter_mut().zip(remembered) {
                held.back(mark);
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
        let checked = self.attempt(|context| {
            let mut found = Vec::new();
            L::build().check(node, context, &mut found)?;
            Ok(found)
        });
        self.items.truncate(marks.0);
        self.parts.truncate(marks.1);
        self.found.truncate(marks.2);
        checked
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
            let cells = self.cells.borrow_mut();
            while cells.filled.len() > tried.filled {
                let cell = cells.filled.pop().expect("a cell filled since");
                cells.content[cell.0 as usize] = None;
            }
            let since = self.values_since.borrow_mut();
            let kinds = self.kinds.borrow_mut();
            for (term, before) in since.drain(tried.values..).rev() {
                kinds.list[term.0.kind() as usize].values[term.0.index() as usize] = before;
            }
        }
        if self.attempts.get() == 0 {
            self.values_since.borrow_mut().clear();
        }
    }
}

/// Whether a language's features send anything down: a language whose
/// downs hold nothing keeps no frames.
#[inline(always)]
const fn sends<L: Language>() -> bool {
    std::mem::size_of::<L::Down>() != 0
}

/// The question as the host, where it is the host.
#[inline(always)]
fn as_host<L: Language, Q: Question>(question: &Q) -> Option<&L::Host> {
    // The host and the question are one type where their type ids are.
    (TypeId::of::<Q>() == TypeId::of::<L::Host>()).then(|| unsafe { &*(question as *const Q as *const L::Host) })
}

#[inline(always)]
fn host_answer<L: Language, Q: Question>(answer: &Q::Answer) -> &<L::Host as Question>::Answer {
    // Called only where `as_host` found the question is the host.
    unsafe { &*(answer as *const Q::Answer as *const <L::Host as Question>::Answer) }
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
                (use_of, M::KIND)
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

/// That no rule answers a question for the kind of its subject.
pub fn no_rule<Q: Question>(question: &Q) -> Stop {
    Stop::NoRule { question: Q::VERB, about: core().name(question.subject().forced(core()).kinds().0) }
}
